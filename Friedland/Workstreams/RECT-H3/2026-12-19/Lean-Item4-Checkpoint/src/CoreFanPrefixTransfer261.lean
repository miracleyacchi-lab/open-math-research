import CoreFanNormalizedGraph199
import CoreFanNormalizedSpan259

/-! Spanning of the normalized columns implies spanning for the
unaltered quotient matrix. One cannot replace its selected blocks
independently and still claim that it kills the original products. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {n q R : S → ℕ} {p h k : ℕ}

def fanActualPrefix261 (M : Matrix (Out149 q) (PairIndex156 n p) ℂ) (incl : Fin h ↪ Fin p) :
    Matrix (Out149 q) (Fin h × Col149 n) ℂ :=
  Matrix.of (fun d j => M d (incl j.1,j.2))

theorem fan_actual_prefix_of_normalized261 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (M : Matrix (Out149 q) (PairIndex156 n p) ℂ) (incl : Fin h ↪ Fin p)
    (hs : Function.Surjective (Matrix.of (fun d (j : Fin h × Col149 n) =>
      coreNormalizedCols199 D L M (incl j.1) d j.2)).mulVec) :
    Function.Surjective (fanActualPrefix261 M incl).mulVec := by
  classical
  let U (i : Fin h) := (L (incl i) * markedMatrix156 M (incl i)).det⁻¹ •
    (L (incl i) * markedMatrix156 M (incl i)).adjugate
  have hM (i : Fin h) :
      coreNormalizedCols199 D L M (incl i) = markedMatrix156 M (incl i) * U i := by
    rw [coreNormalizedCols199]
    exact (Matrix.mul_smul _ _ _).symm
  intro y
  obtain ⟨v,hv⟩ := hs y
  refine ⟨fun j => (U j.1).mulVec (fun t => v (j.1,t)) j.2,?_⟩
  funext d
  have hd := congrFun hv d
  change (∑ j : Fin h × Col149 n,
    coreNormalizedCols199 D L M (incl j.1) d j.2 * v j) = y d at hd
  change (∑ j : Fin h × Col149 n,
    markedMatrix156 M (incl j.1) d j.2 * (U j.1).mulVec (fun t => v (j.1,t)) j.2) = y d
  rw [Fintype.sum_prod_type] at hd ⊢
  rw [← hd]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrFun (Matrix.mulVec_mulVec
    (fun t => v (i,t)) (markedMatrix156 M (incl i)) (U i)) d
  rw [← hM i] at he
  exact he

theorem fan_actual_graph_span261 (D : Blocks149 n q R p)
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
      Function.Surjective (fanActualPrefix261 M incl).mulVec := by
  obtain ⟨P,hP,hGate⟩ := fan_normalized_span_gate259 D L incl hsmall hSpan E
  exact ⟨P,hP,fun z hz M hM he =>
    fan_actual_prefix_of_normalized261 D L M incl (hGate z hz M hM he)⟩

#print axioms fan_actual_graph_span261
end
end RectangularH3.FortyEight.SmallWide
