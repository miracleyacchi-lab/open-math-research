import HigherActualCrossDoubleCost0941
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
open Module LinearMap Matrix
noncomputable section

/-- Ordered, distinct marked row/column crosses. Opposite crosses are
different physical cells; each cell has its own single record value. -/
abbrev HigherCrossCell (H : Type*) := {ij : H × H // ij.1 ≠ ij.2}

local instance (H : Type*) [Fintype H] : Fintype (HigherCrossCell H) :=
  Fintype.ofFinite _

/-- HIGHER's actual normalized retained domain: marked rows with
unmarked columns, unmarked rows with marked columns, and crosses.
There is no marked diagonal and no outside/outside entry. -/
abbrev HigherRetainedRecordCells (H I J : Type*) :=
  (H × J) ⊕ ((I × H) ⊕ HigherCrossCell H)

variable {V H I J : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fintype H] [Fintype I] [Fintype J]

private def higherOneOwnerEval (A : Submodule ℂ (Dual ℂ V)) :
    V →ₗ[ℂ] Dual ℂ A :=
  A.subtype.dualMap.comp (Module.evalEquiv ℂ V).toLinearMap

private theorem higherOneOwnerEval_onto (A : Submodule ℂ (Dual ℂ V)) :
    Function.Surjective (higherOneOwnerEval A) :=
  (LinearMap.dualMap_surjective_of_injective A.injective_subtype).comp
    (Module.evalEquiv ℂ V).surjective

/-- Values on the original retained record are tested once per cell,
against one or both actual cotangent flags as indicated by the axes. -/
def higherRetainedFlagEval (A : H → Submodule ℂ (Dual ℂ V)) :
    (HigherRetainedRecordCells H I J → V) →ₗ[ℂ]
      ((q : H × J) → Dual ℂ (A q.1)) × (((q : I × H) → Dual ℂ (A q.2)) ×
        ((q : HigherCrossCell H) → Dual ℂ (A q.val.1 × A q.val.2))) :=
  (LinearMap.pi fun q => (higherOneOwnerEval (A q.1)).comp (LinearMap.proj (.inl q))).prod
    ((LinearMap.pi fun q =>
      (higherOneOwnerEval (A q.2)).comp (LinearMap.proj (.inr (.inl q)))).prod
      (LinearMap.pi fun q => (higherTwoOwnerEval (A q.val.1) (A q.val.2)).comp
        (LinearMap.proj (.inr (.inr q)))))

omit [Fintype H] [Fintype I] [Fintype J] in
theorem higher_retained_cross_eval_literal0959 (A : H → Submodule ℂ (Dual ℂ V))
    (z : HigherRetainedRecordCells H I J → V) (q : HigherCrossCell H)
    (f : A q.val.1 × A q.val.2) :
    ((higherRetainedFlagEval A z).2.2 q) f =
      f.1.val (z (.inr (.inr q))) + f.2.val (z (.inr (.inr q))) := rfl

omit [Fintype H] [Fintype I] [Fintype J] in
private theorem higher_retained_flag_onto
    (A : H → Submodule ℂ (Dual ℂ V))
    (hc : ∀ q : HigherCrossCell H,
      Function.Surjective (higherTwoOwnerEval (A q.val.1) (A q.val.2))) :
    Function.Surjective (higherRetainedFlagEval (I:=I) (J:=J) A) := by
  classical
  rintro ⟨u,v,w⟩
  choose xu hxu using fun q : H × J => higherOneOwnerEval_onto (A q.1) (u q)
  choose yv hyv using fun q : I × H => higherOneOwnerEval_onto (A q.2) (v q)
  choose zw hzw using fun q : HigherCrossCell H => hc q (w q)
  exact ⟨Sum.elim xu (Sum.elim yv zw), Prod.ext (funext hxu)
    (Prod.ext (funext hyv) (funext hzw))⟩

private def higherPhysicalBoolPair {r : ℕ} (i j : Fin r) (h : i ≠ j) : Bool ↪ Fin r where
  toFun b := if b then j else i
  inj' := by
    intro b c hz
    cases b <;> cases c <;> simp_all

/-- All physical cell costs for one genuine marked record, with every
shared cell tested against both original planes in the same Z. The
raw guard for all pairs comes from the same original x and y. -/
theorem higher_actual_retained_record_charge0959
    {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (sel : H ↪ Fin r)
    (hraw : ∀ q : Bool ↪ Fin r, Function.Injective (higherRawTwoMark x y q).mulVec)
    (Z : Submodule ℂ (Dual ℂ (Pair a b ⧸ radialSpan x y)))
    (g : ℕ) (hg : ∀ i : H,
      finrank ℂ ↥(Z ⊓ (higherPhysicalPairTangent x y (sel i)).dualAnnihilator) = g) :
    let A : H → Submodule ℂ (Dual ℂ (Pair a b ⧸ radialSpan x y)) :=
      fun i => Z ⊓ (higherPhysicalPairTangent x y (sel i)).dualAnnihilator
    let Eval := higherRetainedFlagEval (I:=I) (J:=J) A
    Function.Surjective Eval ∧ finrank ℂ (LinearMap.ker Eval) +
      (Fintype.card (H × J)*g + (Fintype.card (I × H)*g +
        Fintype.card (HigherCrossCell H)*(g+g))) =
      Fintype.card (HigherRetainedRecordCells H I J) * finrank ℂ (Pair a b ⧸ radialSpan x y) := by
  classical
  dsimp only
  let A : H → Submodule ℂ (Dual ℂ (Pair a b ⧸ radialSpan x y)) :=
    fun i => Z ⊓ (higherPhysicalPairTangent x y (sel i)).dualAnnihilator
  have hc (q : HigherCrossCell H) :
      Function.Surjective (higherTwoOwnerEval (A q.val.1) (A q.val.2)) := by
    let s := higherPhysicalBoolPair (sel q.val.1) (sel q.val.2)
      (fun e => q.property (sel.injective e))
    exact (higher_actual_cross_double_cost0941 x y s (hraw s) Z).1
  have hs := higher_retained_flag_onto (I:=I) (J:=J) A hc
  refine ⟨hs,?_⟩
  have h := (higherRetainedFlagEval (I:=I) (J:=J) A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_prod,Module.finrank_prod,
    Module.finrank_pi_fintype,Module.finrank_pi_fintype,Module.finrank_pi_fintype,
    Module.finrank_pi_fintype] at h
  have hdim (i : H) : finrank ℂ (A i) = g := hg i
  have hA (i : H) : finrank ℂ (Dual ℂ (A i)) = g :=
    Subspace.dual_finrank_eq.trans (hdim i)
  have hB (q : HigherCrossCell H) : finrank ℂ (Dual ℂ (A q.val.1 × A q.val.2)) = g+g := by
    rw [Subspace.dual_finrank_eq,Module.finrank_prod,hdim,hdim]
  simp only [hA,hB,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact (Nat.add_comm _ _).trans h

#print axioms higher_retained_cross_eval_literal0959
#print axioms higher_actual_retained_record_charge0959
end
end RectangularH3.LowDeficit
