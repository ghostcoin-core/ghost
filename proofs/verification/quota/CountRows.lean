-- Measured by the real history count loop.
namespace Ghost.Quota

structure CountCase where
  boundary : Nat
  probes : Nat
  found : Nat
  fetchedWhenAbsent : Nat
  fetchedWhenLater : Nat

def measured : List CountCase := [
  ⟨0,33,0,0,33⟩,
  ⟨1,33,1,1,33⟩,
  ⟨2,32,2,1,32⟩,
  ⟨10,32,10,2,32⟩,
  ⟨10240,32,10240,12,32⟩,
  ⟨11184128,32,11184128,17,32⟩,
  ⟨2147483647,32,2147483647,30,32⟩,
  ⟨2147483648,32,2147483648,31,32⟩,
  ⟨2147483649,32,2147483649,1,32⟩,
  ⟨4294967295,32,4294967295,31,32⟩,
  ⟨4294967296,32,4294967296,32,32⟩]

end Ghost.Quota
