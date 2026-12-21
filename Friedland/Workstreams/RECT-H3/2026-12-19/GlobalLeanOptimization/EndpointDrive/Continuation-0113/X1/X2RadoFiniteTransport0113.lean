import X2RadoSteps0113
import Mathlib.Data.Finset.Lattice.Fold

namespace RectangularH3.X1

/-- Quotienting the actual finite family gives the union of its quotient
subspaces. This avoids replacing the actual span by a dimension count. -/
theorem finite_sup_map_mkQ0113 {𝕜 V I : Type*}
    [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [DecidableEq I]
    (A : I → Submodule 𝕜 V) (W : Submodule 𝕜 V) (s : Finset I) :
    s.sup (fun i => (A i).map W.mkQ) = (s.sup A).map W.mkQ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sup_insert,Finset.sup_insert,ih,Submodule.map_sup]

/-- Finite-family rank inequality after projecting, with the exact debit
corresponding to the chosen tight span or chosen line. -/
theorem finite_quotient_hall_step0113 {𝕜 V I : Type*}
    [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] [DecidableEq I]
    (A : I → Submodule 𝕜 V) (W : Submodule 𝕜 V) (s : Finset I)
    (h : s.card + Module.finrank 𝕜 W ≤
      Module.finrank 𝕜 ↑((s.sup A) ⊔ W : Submodule 𝕜 V)) :
    s.card ≤ Module.finrank 𝕜 ↑(s.sup (fun i => (A i).map W.mkQ)) := by
  rw [finite_sup_map_mkQ0113 A W s]
  exact quotient_hall_step0113 (s.sup A) W s.card h

end RectangularH3.X1
#print axioms RectangularH3.X1.finite_sup_map_mkQ0113
#print axioms RectangularH3.X1.finite_quotient_hall_step0113
