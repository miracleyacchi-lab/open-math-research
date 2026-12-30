import Mathlib.Data.Fin.Tuple.Basic

namespace FACombo.R5

/-- Original pre-projection owner-arm coefficients in pure natural
coordinates. The first a row labels are first-factor arm equations;
remaining labels are the second-factor equations. No rank operation. -/
def originalArmNat2039 {L W:Nat} (p a:Nat)
    (X Y:Nat→Nat) (sel:Fin L→Nat) (cA cB:Fin W→Nat)
    (i:Fin L) (j:Fin W) : Nat :=
  let r:=sel i
  let u:=cA j
  let v:=cB j
  (if r<a then if u=r then Y v else 0
   else if v=r-a then X u else 0)%p

#print axioms originalArmNat2039
end FACombo.R5
