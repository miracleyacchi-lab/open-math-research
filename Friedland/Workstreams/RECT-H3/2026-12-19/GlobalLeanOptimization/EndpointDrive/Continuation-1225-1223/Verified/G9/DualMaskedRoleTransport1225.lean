import FiveM18DualPlan1140
import Mathlib.Logic.Equiv.Basic

namespace RectangularH3.MaskedPeriod1140

def maskRole {r : Nat} (S T : Finset (Fin r)) (p : Fin r) : Bool × Bool :=
  (decide (p∈S),decide (p∈T))

/-- Equal sizes of the four labelled mask fibers suffice to transport a
complete physical local witness. No choice of numerical label is forced. -/
theorem dual_mask_role_transport1225 {a b c r : Nat}
    (S T S' T' : Finset (Fin r))
    (hcard : ∀ f : Bool × Bool,
      Fintype.card {p : Fin r // maskRole S' T' p = f} =
      Fintype.card {p : Fin r // maskRole S T p = f})
    (hw : ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ, ∃ z : Fin r→Fin c→ℂ,
      Function.Surjective (tangentMatrix x (liftMask T y) (liftMask S z)).mulVec) :
    ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ, ∃ z : Fin r→Fin c→ℂ,
      Function.Surjective (tangentMatrix x (liftMask T' y) (liftMask S' z)).mulVec := by
  classical
  let e (f : Bool × Bool) : {p : Fin r // maskRole S' T' p = f} ≃
      {p : Fin r // maskRole S T p = f} := Fintype.equivOfCardEq (hcard f)
  let π : Equiv.Perm (Fin r) := Equiv.ofFiberEquiv e
  have hπ (p : Fin r) : maskRole S T (π p) = maskRole S' T' p :=
    Equiv.ofFiberEquiv_map e p
  apply move_dual_masked_period1140 S T S' T' π _ _ hw
  · intro p
    have hh:=congrArg Prod.fst (hπ p)
    change decide (π p∈S) = decide (p∈S') at hh
    simpa only [decide_eq_decide] using hh.symm
  · intro p
    have hh:=congrArg Prod.snd (hπ p)
    change decide (π p∈T) = decide (p∈T') at hh
    simpa only [decide_eq_decide] using hh.symm

#print axioms dual_mask_role_transport1225
end RectangularH3.MaskedPeriod1140
