// Stop dependents before their node, even when a shutdown fails.
export async function cleanUp(steps) {
  const errors = [];
  for (const step of steps) {
    try {
      await step();
    } catch (err) {
      errors.push(err);
    }
  }
  if (errors.length === 1) throw errors[0];
  if (errors.length) throw new AggregateError(errors, "fixture cleanup failed");
}
