import SixOneActualASharedSourceMinor
import SixOneRawOwnerPairNumerator
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

theorem actualD1_reframed_literal_cofactor_scale {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (i : Fin 3) (x x' : Fin 6 × Fin (3*k+s) × Fin (3*k+s) → ℂ)
    (hO : ∀ v, eval x (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0)
    (hO' : ∀ v, eval x' (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0)
    (hQ : ∀ v, rawOwnerProjection x' v (actualD1OwnerRow hk v) =
      rawOwnerProjection x v (actualD1OwnerRow hk v))
    (hSource : let u := actualD1EvenOwner i
      ∀ j : Fin (d1ActualM k s u),
        ((rawOwnerFrame u).map (eval x')).col (actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s)) =
          ((rawOwnerFrame u).map (eval x)).col (actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s))) :
    ∀ l, ∃ c : ℂ, c ≠ 0 ∧ ∀ j,
      eval x' (actualD1LiteralRawWeight hk hs i l j) =
        c * eval x (actualD1LiteralRawWeight hk hs i l j) := by
  classical
  let u := actualD1EvenOwner i
  let a := actualD1OwnerRow (s:=s) hk (u+1) ∘ actualD1FullRowIndex (s:=s) hk (u+1)
  let b := actualD1OwnerRow (s:=s) hk (u+2) ∘ actualD1FullRowIndex (s:=s) hk (u+2)
  let col (j : Fin (d1ActualM k s u)) := actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s)
  let e := actualD1PivotRowEquiv k s u
  intro l
  let nb j := col (actualD1SourceOmission hk hs i l (some j))
  have he (v : Fin 6) (r : Fin (d1ActualK k s v)) (j : Fin (d1ActualM k s u)) :
      ((((rawOwnerFrame v).map (eval x'))⁻¹ * (rawOwnerFrame u).map (eval x')) :
        Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (actualD1OwnerRow hk v r) (col j) =
      ((((rawOwnerFrame v).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
        Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (actualD1OwnerRow hk v r) (col j) := by
    change rawOwnerProjection x' v (actualD1OwnerRow hk v)
      (((rawOwnerFrame u).map (eval x')).col (col j)) r =
        rawOwnerProjection x v (actualD1OwnerRow hk v)
          (((rawOwnerFrame u).map (eval x)).col (col j)) r
    rw [hQ,hSource j]
  have hPivot : actualFullPivotFromFrames x' u (u+1) (u+2) a b (col l) nb =
      actualFullPivotFromFrames x u (u+1) (u+2) a b (col l) nb := by
    ext r j
    cases r with
    | inl r =>
      have h (a' : Fin ((d1ActualK k s (u+1)-1)+1)) (l' : Fin (d1ActualM k s u)) :
          ((((rawOwnerFrame (u+1)).map (eval x'))⁻¹ * (rawOwnerFrame u).map (eval x')) :
            Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (a a') (col l') =
          ((((rawOwnerFrame (u+1)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
            Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (a a') (col l') := he _ _ _
      simp only [actualFullPivotFromFrames,Matrix.of_apply,Sum.elim_inl,linePivot,nb,h]
    | inr r =>
      have h (b' : Fin ((d1ActualK k s (u+2)-1)+1)) (l' : Fin (d1ActualM k s u)) :
          ((((rawOwnerFrame (u+2)).map (eval x'))⁻¹ * (rawOwnerFrame u).map (eval x')) :
            Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (b b') (col l') =
          ((((rawOwnerFrame (u+2)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
            Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (b b') (col l') := he _ _ _
      simp only [actualFullPivotFromFrames,Matrix.of_apply,Sum.elim_inr,linePivot,nb,h]
  obtain ⟨c,hc,hcof⟩ := rawEvenWeight_specializes x u (u+1) (u+2) a b (col l) nb e
    (hO (u+1)) (hO (u+2))
  obtain ⟨c',hc',hcof'⟩ := rawEvenWeight_specializes x' u (u+1) (u+2) a b (col l) nb e
    (hO' (u+1)) (hO' (u+2))
  rw [hPivot] at hcof'
  refine ⟨c'/c,div_ne_zero hc' hc,fun j => ?_⟩
  have h1 := congrFun hcof j
  have h2 := congrFun hcof' j
  change eval x (actualD1LiteralRawWeight hk hs i l j) = _ at h1
  change eval x' (actualD1LiteralRawWeight hk hs i l j) = _ at h2
  rw [h1,h2,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ hc]
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1_reframed_literal_cofactor_scale
