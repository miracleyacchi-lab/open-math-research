import Std

namespace Erdos1052.GapProfiles

abbrev Blocks := List (Nat × Nat)

def primeTrial (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => d < 2 || n % d != 0)

def anchor (b : Nat × Nat) : Bool :=
  b.2 > 1 || (b.1+1)/2 == 2 || !(primeTrial ((b.1+1)/2))

def value (xs : Blocks) := (xs.map (fun b => b.1 ^ b.2)).prod

def supply (xs : Blocks) := (xs.map (fun b => b.1 ^ b.2 + 1)).prod

/-- Every listed source divides a power of the radical. The congruence is
the exact dyadic budget, and the final equation certifies d/D=2-sigma/N. -/
def check (m a d D : Nat) (odd : Blocks) : Bool := Id.run do
  let allPowers := (2,a) :: odd
  let radical := (allPowers.map Prod.fst).prod
  let n := value allPowers
  let sigma := supply allPowers
  return odd.all (fun b => primeTrial b.1 && b.2 > 0) &&
    (odd.map Prod.fst).eraseDups.length == odd.length &&
    (odd.filter anchor).length == m &&
    allPowers.all (fun b => radical ^ 16 % (b.1 ^ b.2 + 1) == 0) &&
    sigma % (2 ^ (a+2)) == 2 ^ (a+1) &&
    sigma * D + d * n == 2 * n * D

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem seven : check 7 15 4 147017
    [(3,1),(5,1),(7,2),(11,1),(13,1),(43,1),(83,1),(263,1),(331,1)] = true := by decide +kernel

theorem eight : check 8 18 4 106981877
    [(3,2),(5,1),(7,1),(11,1),(13,1),(19,1),(37,1),(71,1),(103,1),
     (109,1),(14629,1)] = true := by decide +kernel

theorem nine : check 9 22 16 70520633
    [(3,1),(5,1),(7,1),(19,1),(47,1),(151,1),(199,1),(397,1),
     (419,1),(2113,1),(3581,1)] = true := by decide +kernel

theorem ten : check 10 25 4268 11319094009
    [(3,1),(5,1),(7,2),(11,1),(13,1),(59,1),(79,1),(139,1),
     (251,1),(1013,1),(4051,1),(17471,1)] = true := by decide +kernel

#print axioms seven
#print axioms eight
#print axioms nine
#print axioms ten

end Erdos1052.GapProfiles
