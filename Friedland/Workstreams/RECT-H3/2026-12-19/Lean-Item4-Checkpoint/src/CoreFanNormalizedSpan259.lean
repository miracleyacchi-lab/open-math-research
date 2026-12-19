import CoreFanNormalizedGraph199
import CoreFanAffineSpan258
import CoreFanPrefix255

/-! Preserve the first-h spanning condition in the actual normalized
graph chart. The polynomial gate is anchored at the very same seed
whose first-h quotient columns span. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {n q R : S → ℕ} {p k h : ℕ}

theorem fan_normalized_span_gate259 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (incl : Fin h ↪ Fin p) (hsmall : ∀ i : Fin h, (incl i).val < k)
    (hSpan : Function.Surjective (fanGlobalPrefix255 D incl).mulVec)
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (E : LinearMap.range (graphProject154 (markedProject156 D L k)) ≃ₗ[ℂ] (Y → ℂ)) :
    ∃ P : MvPolynomial Y ℂ, P ≠ 0 ∧
      ∀ z : LinearMap.range (graphProject154 (markedProject156 D L k)),
        eval (E z) P ≠ 0 → ∀ (M : Matrix (Out149 q) (PairIndex156 n p) ℂ),
      (∀ i : Fin h, (L (incl i) * markedMatrix156 M (incl i)).det ≠ 0) →
      z.val = actualGraph156 D L k M →
      Function.Surjective (Matrix.of (fun d (j : Fin h × Col149 n) =>
        coreNormalizedCols199 D L M (incl j.1) d j.2)).mulVec := by
  let B := fanGlobalPrefix255 D incl
  let dF (d : Out149 q) (j : Fin h × Col149 n) : (Y → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun y => (E.symm y).val (incl j.1) j.2 d
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by intro t a; rw [map_smul]; rfl }
  obtain ⟨P,hP,hgate⟩ := core_fan_affine_span258 B dF hSpan
  refine ⟨P,hP,fun z hz M hM he => ?_⟩
  have hs := hgate (E z) hz
  have hEq : (Matrix.of (fun d (j : Fin h × Col149 n) =>
      coreNormalizedCols199 D L M (incl j.1) d j.2)) =
        (Matrix.of (fun b a => B b a + dF b a (E z))) := by
    apply Matrix.ext
    intro d j
    have hc := core_normalized_affine199 D L M _ (hsmall j.1) (hM j.1)
    have hc' := congrFun (congrFun hc d) j.2
    change _ = D.globalF (incl j.1) j.2 d + (E.symm (E z)).val (incl j.1) j.2 d
    rw [E.symm_apply_apply,he]
    exact hc'
  rw [hEq]
  exact hs

#print axioms fan_normalized_span_gate259
end
end RectangularH3.FortyEight.SmallWide
