# Activation and replay

[Schedule.lean](Schedule.lean) proves when the selected node enables a
block rule, time rule or rescue sunset. It covers absent thresholds,
missing heads and the special half-open deactivation window. For ordinary
height rules, two thresholds agree at every height exactly when they are
equal. A new rule agrees with an absent one strictly before activation.

[Profile.lean](Profile.lean) checks all 81 block and time transition
getters on the public test genesis configuration. Of these, 44 report
height zero and all others are unset. No transition in this table changes
as height and time advance or rewind. All 13 transition getters excluded
by the profile remain off. A compiled comparison covers six observations
per getter and 48 additional synthetic threshold cases.

## Scope

The projection translates comparisons in the pinned Go syntax trees and
checks their surrounding guards. It trusts that mapping, the Go compiler,
reflection, the getter outputs and the stability of the selected configuration.
The height theorems require nonnegative block numbers and thresholds below
2^63 because the node converts block thresholds through int64. The time
and rescue predicates use unsigned inputs. The comparison uses getter
values after configuration, without assuming how a setter stores a value.

The table excludes independent parameters such as the separately modeled
rescue sunset. This proves no rollout, future schedule, migration, operator
agreement or execution of the feature selected by a predicate.

Run `scripts/check-protocol.sh /path/to/ghost-node` at the repository root.
The script archives the pinned node and regenerates
[ActivationRows.lean](ActivationRows.lean), then checks the proofs,
permitted axioms and negative controls.
