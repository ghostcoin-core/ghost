export function outcomeOf(err) {
  const text = String(err && (err.message || err));
  if (/out of memory|allocation (?:failed|failure)|failed to allocate|cannot allocate memory/i.test(text)) {
    return "out_of_memory";
  }
  return "failed";
}
