import EvenDivisorNormalPrefix1442
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix
noncomputable section
/-- Keep the actual first m marked points fixed. Only the N remaining
ordinary points are allowed to vary in the generic prefix-maximality
argument. Thus the initial solution space can depend on the original
marked data. -/
def tailJoin1442 {m N:ℕ} {V:Type*} [Zero V]
    (v:Fin m→V) (w:Fin N→V) (j:ℕ) (i:Fin (m+j)) : V :=
  if hj:j≤N then Fin.addCases v (fun f:Fin j=>w (Fin.castLE hj f)) i else 0

theorem tailJoin_left1442 {m N:ℕ} {V:Type*} [Zero V]
    (v:Fin m→V) (w:Fin N→V) (j:ℕ) (hj:j≤N) (i:Fin m) :
    tailJoin1442 v w j (Fin.castAdd j i)=v i := by
  simp [tailJoin1442,hj]
theorem tailJoin_right1442 {m N:ℕ} {V:Type*} [Zero V]
    (v:Fin m→V) (w:Fin N→V) (j:ℕ) (hj:j≤N) (i:Fin j) :
    tailJoin1442 v w j (Fin.natAdd m i)=w (Fin.castLE hj i) := by
  simp [tailJoin1442,hj]

#print axioms tailJoin_left1442
#print axioms tailJoin_right1442
end
end RectangularH3.EvenDivisor
