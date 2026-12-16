import SplitRelabel26
import SplitGlue26
import NineSplitRoute25

namespace RectangularH3.Split26
open scoped BigOperators

abbrev NatRealized (a b c r x y z : ℕ) :=
  Realized (Fin a) (Fin b) (Fin c) (Fin r) (Fin x) (Fin y) (Fin z)

private theorem single_row_surj {D H F : Type*}
    [Fintype H] [Subsingleton D] [CommSemiring F] (m : Matrix D H F)
    (d : D) (h : H) (eq : m d h = 1) : Function.Surjective m.mulVec := by
  classical
  intro v
  refine ⟨fun j => if j = h then v d else 0, ?_⟩
  funext i
  have E : i = d := Subsingleton.elim _ _
  subst i
  change (∑ j : H, m d j * (if j=h then v d else 0)) = v d
  simp [mul_ite, eq]

private theorem unit_owner : NatRealized 1 1 1 1 0 0 0 := by
  refine ⟨fun _ => 1, single_row_surj _ (0,0,0) (.inl (0,.inl 0)) ?_⟩
  simp [matrix,y,z]

private theorem unit_c : NatRealized 1 1 1 0 0 0 1 := by
  refine ⟨fun _ => 1, single_row_surj _ (0,0,0) (.inr (.inr (.inr (0,0)))) ?_⟩
  simp [matrix,x,y]

private theorem unit_bc : NatRealized 1 1 1 0 0 1 1 := by
  refine ⟨fun _ => 1, single_row_surj _ (0,0,0) (.inr (.inr (.inr (0,0)))) ?_⟩
  simp [matrix,x,y]

theorem realized_nat_split (a b c d r s x p y q z : ℕ)
    (hl : NatRealized a b c r x y (z+s))
    (hr : NatRealized a b d s p q (z+r)) :
    NatRealized a b (c+d) (r+s) (x+p) (y+q) z := by
  have hl' : Realized (Fin a) (Fin b) (Fin c) (Fin r) (Fin x) (Fin y) (Fin z ⊕ Fin s) :=
    realized_relabel (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) finSumFinEquiv hl
  have hr' : Realized (Fin a) (Fin b) (Fin d) (Fin s) (Fin p) (Fin q) (Fin z ⊕ Fin r) :=
    realized_relabel (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) finSumFinEquiv hr
  exact realized_relabel (.refl _) (.refl _) finSumFinEquiv.symm finSumFinEquiv.symm
    finSumFinEquiv.symm finSumFinEquiv.symm (.refl _) (realized_split hl' hr')

/-- Interpretation of all stored constructors into actual tangent-column spans,
with exactly one concrete nontrivial leaf to be supplied by its certificate. -/
theorem route_sound (smallLeaf : NatRealized 2 2 3 0 3 3 0)
    {a b c r x y z : ℕ} (m : SplitRoute25.Route a b c r x y z) :
    NatRealized a b c r x y z := by
  induction m with
  | owner => exact unit_owner
  | arm => exact unit_c
  | two => exact unit_bc
  | small _ => exact smallLeaf
  | ab h ih => exact realized_ab ih
  | bc h ih => exact realized_bc ih
  | split a b c d r s x p y q z hl hr il ir =>
    exact realized_nat_split a b c d r s x p y q z il ir

#print axioms realized_nat_split
#print axioms route_sound
end RectangularH3.Split26
