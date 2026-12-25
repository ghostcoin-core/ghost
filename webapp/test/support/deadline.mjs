// Bound a single call, including the time it spends in flight.
export const EXPIRED = Symbol("expired");

export async function until(deadline, call, now = Date.now) {
  const remaining = deadline - now();
  if (remaining <= 0) throw EXPIRED;
  let timer;
  const expiry = new Promise((_, reject) => {
    timer = setTimeout(reject, remaining, EXPIRED);
  });
  try {
    const result = await Promise.race([call(), expiry]);
    if (now() >= deadline) throw EXPIRED;
    return result;
  } finally {
    clearTimeout(timer);
  }
}
