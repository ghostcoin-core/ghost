"""Tests for scripts/derive_genesis.py: on the node's genesis fixtures it prints
exactly the golden genesis bytes, follows the heavier branch, and refuses a
selection with too few confirmations.

The fixtures next to this file are the node's genesis test data: each
*.headers.hex file holds one 80-byte header in hex per line, each
*.genesis.hex file the golden genesis block. The two simulated branches use T_L 1800000000.
The 20 mainnet headers cover heights 971712 through 971731. The time
1792160678 tests a historical crossing and has no launch significance."""

import importlib.util
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE.parent.parent / "scripts" / "derive_genesis.py"
FIXTURE_TL = 1800000000
NORMAL_BITCOIN_BLOCK = "76bd570ac40f731cd8fbc244dcd0edffc4c8b5c1a510265cde25e8d32ebbd31a"
OUTPUT_NAMES = ["bitcoin-block", "bitcoin-height", "confirmations", "median-time-past", "genesis-hash", "genesis-block"]


def _fixture(name):
    return (HERE / name).read_text().strip()


def _headers(name):
    return _fixture(name).split()


NORMAL_HEADERS = _headers("normal.headers.hex")
# The normal main branch, then a heavier competing branch forking after block 10.
REORG_HEADERS = _headers("reorg.headers.hex")
# The normal fixture without its last header: the same block has 5 confirmations.
TOO_FEW_CONFIRMATIONS_HEADERS = _headers("too_few_confirmations.headers.hex")
TOO_FEW_CONFIRMATIONS_REFUSED = _fixture("too_few_confirmations.refused.txt")
NORMAL_GENESIS = _fixture("normal.genesis.hex")
REORG_GENESIS = _fixture("reorg.genesis.hex")


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


derive_genesis = _load("derive_genesis", SCRIPT)
TEST_CHAIN = derive_genesis.Chain(
    "2dfe3231fc64d10676536f8166c1a102ff319768d99d2676f60caba1fc7aa599",
    0, 0x207FFFFF, derive_genesis.bits_to_target(0x207FFFFF))
MAINNET_HEADERS = _headers("mainnet.headers.hex")


def _raw(headers):
    return b"".join(bytes.fromhex(header) for header in headers)


def _header_slice(block_hex):
    """The header's RLP inside a golden block `[header, [], []]`."""
    block = bytes.fromhex(block_hex)
    assert block[0] == 0xF9 and block[3] == 0xF9
    length = int.from_bytes(block[4:6], "big")
    return block[3:6 + length]


class DeriveGenesisTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def run_raw(self, name, data, t_l=FIXTURE_TL, extra=()):
        raw = Path(self.tmp.name) / (name + ".raw")
        raw.write_bytes(data)
        command = [sys.executable, str(SCRIPT), "-tl", str(t_l), "-headers", str(raw)]
        command.extend(extra)
        return subprocess.run(command, capture_output=True, text=True, check=False)

    def derived(self, headers):
        lines = derive_genesis._derive(_raw(headers), FIXTURE_TL, TEST_CHAIN)
        self.assertEqual([line.split(" ", 1)[0] for line in lines], OUTPUT_NAMES)
        fields = dict(line.split(" ", 1) for line in lines)
        self.assertEqual(fields["genesis-hash"],
                         derive_genesis.keccak256(_header_slice(fields["genesis-block"])).hex())
        return fields

    def assert_refused(self, result, *needles):
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "")
        for needle in needles:
            self.assertIn(needle, result.stderr)

    def test_fixtures(self):
        self.assertEqual(len(NORMAL_HEADERS), 26)
        self.assertEqual(REORG_HEADERS[:26], NORMAL_HEADERS)
        self.assertEqual(TOO_FEW_CONFIRMATIONS_HEADERS, NORMAL_HEADERS[:-1])
        for golden in (NORMAL_GENESIS, REORG_GENESIS):
            self.assertEqual(len(bytes.fromhex(golden)), 781)
            # timestamp = MTP(B) + GENESIS_OFFSET = 1800000000 + 6000
            self.assertIn("84" + (FIXTURE_TL + 6000).to_bytes(4, "big").hex() + "a0", golden)

    def test_keccak256_empty_vector(self):
        self.assertEqual(derive_genesis.keccak256(b"").hex(),
                         "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
        # The uncle hash of spec 06 section 7, Keccak-256 of 0xc0, and a
        # message longer than one 136-byte block.
        self.assertEqual(derive_genesis.keccak256(b"\xc0").hex(),
                         "1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347")
        self.assertEqual(len(derive_genesis.keccak256(bytes(300))), 32)
        self.assertNotEqual(derive_genesis.keccak256(b""), derive_genesis.keccak256(b"\x00"))

    def test_normal(self):
        fields = self.derived(NORMAL_HEADERS)
        self.assertEqual(fields["genesis-block"], NORMAL_GENESIS)
        self.assertEqual(fields["genesis-hash"],
                         "503473a9bd86ef54733e50bee9665d6a05fbb2fb9242fd03c0c6f671fc4d071e")
        self.assertEqual(fields["bitcoin-height"], "20")
        self.assertEqual(fields["median-time-past"], "1800000000")
        self.assertEqual(fields["bitcoin-block"], NORMAL_BITCOIN_BLOCK)
        self.assertEqual(fields["confirmations"], "6")

    def test_reorg(self):
        fields = self.derived(REORG_HEADERS)
        self.assertEqual(fields["genesis-block"], REORG_GENESIS)
        self.assertEqual(fields["genesis-hash"],
                         "3684edb6514cca28d9b36a41eefa89d2170df1c2a4d7e587f7cf96ac7cfba579")
        self.assertEqual(fields["bitcoin-height"], "25")
        self.assertNotEqual(fields["genesis-block"], NORMAL_GENESIS)
        self.assertNotEqual(fields["bitcoin-block"], NORMAL_BITCOIN_BLOCK)

    def test_genesis_header_carries_the_empty_marker_set_root(self):
        # The root of the data marker-set tree holding only the sentinel
        # (0, 0, 0) at position 0 (spec 05, section 6), computed here from the
        # definition with the script's own Keccak-256.
        def tagged(tag, *parts):
            return derive_genesis.keccak256(bytes([len(tag)]) + tag.encode("ascii") + b"".join(parts))

        root = tagged("ghost/data-marker-set-leaf/v1", bytes(32), bytes(32), bytes(5))
        empty = tagged("ghost/empty-leaf/v1")
        for level in range(40):
            root = tagged("ghost/data-marker-set-node/v1", bytes([level]), root, empty)
            empty = tagged("ghost/data-marker-set-node/v1", bytes([level]), empty, empty)
        self.assertEqual(root, derive_genesis.EMPTY_DATA_MARKER_SET_ROOT)
        spec05 = (HERE.parent.parent / "docs" / "spec" / "05-trees-and-headers.md").read_text()
        self.assertIn("| `dataMarkerRoot` | `%s`" % root.hex(), spec05)
        tail = [
            ("dataTreeRoot", derive_genesis.EMPTY_DATA_TREE_ROOT),
            ("dataMarkerRoot", root),
            ("coinLookupRoot", derive_genesis.EMPTY_COIN_LOOKUP_ROOT),
            ("dataLookupRoot", derive_genesis.EMPTY_DATA_LOOKUP_ROOT),
            ("coinMarkerRoot", derive_genesis.EMPTY_COIN_MARKER_SET_ROOT),
            ("lookupDigest", derive_genesis.EMPTY_LOOKUP_DIGEST),
        ]
        for name, value in tail:
            self.assertIn("| `%s` | `%s`" % (name, value.hex()), spec05)
        for golden in (NORMAL_GENESIS, REORG_GENESIS):
            header = _header_slice(golden)
            self.assertTrue(header.endswith(b"".join(b"\xa0" + value for _, value in tail)))
            items, at = 0, 3
            while at < len(header):
                lead = header[at]
                if lead < 0x80:
                    at += 1
                elif lead <= 0xB7:
                    at += 1 + lead - 0x80
                else:
                    size = lead - 0xB7
                    at += 1 + size + int.from_bytes(header[at + 1:at + 1 + size], "big")
                items += 1
            self.assertEqual(at, len(header))
            self.assertEqual(items, 23)

    def test_too_few_confirmations_refused(self):
        block_hash = TOO_FEW_CONFIRMATIONS_REFUSED.split("block ")[-1].split()[0]
        self.assertEqual(len(block_hash), 64)
        with self.assertRaises(derive_genesis.Refusal) as exc:
            self.derived(TOO_FEW_CONFIRMATIONS_HEADERS)
        self.assertEqual(str(exc.exception), TOO_FEW_CONFIRMATIONS_REFUSED)

    def test_t_l_one_second_later_refused(self):
        with self.assertRaisesRegex(derive_genesis.Refusal, "has 5, want 6") as exc:
            derive_genesis._derive(_raw(NORMAL_HEADERS), FIXTURE_TL + 1, TEST_CHAIN)
        self.assertNotIn(NORMAL_BITCOIN_BLOCK, str(exc.exception))

    def test_must_have_previous_median(self):
        with self.assertRaisesRegex(derive_genesis.Refusal, "start too late"):
            derive_genesis._derive(_raw(NORMAL_HEADERS), 1799994000, TEST_CHAIN)
        lines = derive_genesis._derive(_raw(NORMAL_HEADERS), 1799994001, TEST_CHAIN)
        self.assertIn("bitcoin-height 11", lines)

    def test_public_command_only_accepts_mainnet(self):
        self.assert_refused(self.run_raw("easy", _raw(NORMAL_HEADERS)), "proof-of-work limit")
        result = self.run_raw("override", _raw(NORMAL_HEADERS), extra=("-powlimit-bits", "207fffff"))
        self.assert_refused(result, "-powlimit-bits")
        self.assert_refused(self.run_raw("wrong", _raw(MAINNET_HEADERS[1:])), "checkpoint")
        self.assert_refused(self.run_raw("partial", _raw(MAINNET_HEADERS)), "no block")
        for t_l in (0, -1, 1 << 64, "0123", "1_23", "0x13"):
            self.assert_refused(self.run_raw("time", _raw(MAINNET_HEADERS), t_l), "launch time")

    def test_historical_mainnet_command(self):
        data = _raw(MAINNET_HEADERS)
        result = self.run_raw("mainnet", data, 1792160678)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, "")
        self.assertTrue(result.stdout.endswith("\n"))
        lines = result.stdout.splitlines()
        self.assertEqual(lines[:5], [
            "bitcoin-block 000000000000000000016d36071ca9aa47d17c5115d3bd4093b8d5a0c3b42b96",
            "bitcoin-height 971726", "confirmations 6", "median-time-past 1792160678",
            "genesis-hash d5f2a2f5974b3517c16a6a0a4fb2f95ecf9af0b00c996cc604b572f59969e3a0",
        ])
        self.assertEqual(lines[5:], ["genesis-block " + _fixture("mainnet.genesis.hex")])
        self.assert_refused(self.run_raw("later", data, 1792160679), "has 5, want 6")

    def test_mainnet_checkpoint_and_work(self):
        d = derive_genesis
        headers = d.parse_headers(_raw(MAINNET_HEADERS[:3]))
        checked = d.check_headers(headers, d.link_headers(headers), d.MAINNET, FIXTURE_TL)
        self.assertEqual([s.height for s in checked], [971712, 971713, 971714])
        self.assertEqual(headers[0].bits, 0x17020093)
        self.assertEqual(checked[-1].work, 3 * ((1 << 256) // (d.bits_to_target(0x17020093) + 1)))
        self.assertTrue(all(s.mtp is None for s in checked))

    def test_truncated_duplicate_and_empty_refused(self):
        self.assert_refused(self.run_raw("empty", b""), "empty")
        self.assert_refused(self.run_raw("short", _raw(NORMAL_HEADERS)[:-1]), "multiple of 80")
        self.assert_refused(self.run_raw("twice", _raw(MAINNET_HEADERS * 2)), "appears twice")

    def test_broken_link_and_bad_work_refused(self):
        self.assert_refused(self.run_raw("link", _raw(MAINNET_HEADERS[::2])), "does not link")
        broken = bytearray(_raw(MAINNET_HEADERS))
        broken[-1] ^= 1
        self.assert_refused(self.run_raw("work", broken), "does not meet")

    def test_every_tip_must_agree(self):
        # At height 25 the first branch qualifies but the other lacks confirmations.
        with self.assertRaisesRegex(derive_genesis.Refusal, "has 1, want 6"):
            self.derived(REORG_HEADERS[:41])
        # Earlier T_L gives both tips six or more confirmations of different blocks.
        with self.assertRaisesRegex(derive_genesis.Refusal, "disagree"):
            derive_genesis._derive(_raw(REORG_HEADERS[:41]), 1799998200, TEST_CHAIN)
        # Equal work after the selection is fine if both branches confirm the same B.
        d = derive_genesis
        headers = d.parse_headers(_raw(NORMAL_HEADERS))
        checked = d.check_headers(headers, d.link_headers(headers), TEST_CHAIN, FIXTURE_TL)
        self.assertEqual(d.select(headers, checked + [checked[-1]], TEST_CHAIN), (20, 6))

    def test_compact_and_retarget(self):
        d = derive_genesis
        self.assertEqual(d.MAINNET.pow_limit, (1 << 224) - 1)
        for bits in (0x17020093, 0x1D00FFFF, 0x1C3FFFC0, 0x02008000, 0x01010000):
            self.assertEqual(d.target_to_bits(d.bits_to_target(bits)), bits)
        for bits in (0, 0x01000001, 0x1D80FFFF, 0x23000001, 0x22000100, 0x21010000):
            with self.assertRaises(d.Refusal):
                d.bits_to_target(bits)
        period = 1209600
        for elapsed, expected in (
                (-1, 0x17008024), (period // 4, 0x17008024), (period // 2, 0x17010049),
                (period, 0x17020093), (2 * period, 0x17040126), (4 * period + 1, 0x1708024C)):
            self.assertEqual(d.retarget(0x17020093, elapsed, d.MAINNET.pow_limit), expected)
        self.assertEqual(d.retarget(0x1C7FFFFF, 4 * period, d.MAINNET.pow_limit), 0x1D00FFFF)

    def test_branch_boundaries_and_parent_median(self):
        # Exercise the rule over decoded fields separately from real header work above.
        d = derive_genesis
        class Fields:
            digest = bytes(32)
            hash_hex = d.MAINNET.hash_hex

            def __init__(self, time, bits=0x17020093):
                self.time = time
                self.bits = bits

        prefix = [Fields(i * 300) for i in range(2015)]
        headers = prefix + [Fields(604800), Fields(1209600), Fields(604801, 0x17010049),
                            Fields(1209601), Fields(604802, 0x17010049)]
        parents = [None] + list(range(2014)) + [2014, 2014, 2015, 2016, 2017]
        def check():
            return d.check_headers(headers, parents, d.MAINNET, FIXTURE_TL)

        states = check()
        self.assertEqual([s.period_start for s in states[-3:]], [604801, 1209601, 604801])
        self.assertGreater(states[2017].work, states[2018].work)
        for i, bad in ((2014, 0x17010049), (2017, 0x17020093), (2018, 0x17010049)):
            saved = headers[i].bits
            headers[i].bits = bad
            with self.assertRaisesRegex(d.Refusal, "wrong difficulty"):
                check()
            headers[i].bits = saved
        headers[11].time = headers[5].time
        with self.assertRaisesRegex(d.Refusal, "later than"):
            check()


if __name__ == "__main__":
    unittest.main()
