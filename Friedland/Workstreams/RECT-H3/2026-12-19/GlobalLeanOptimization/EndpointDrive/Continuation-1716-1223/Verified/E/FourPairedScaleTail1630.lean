import FourPairedScale1550
import FourPairedTail1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped Matrix BigOperators
noncomputable section

/-- Original late W double roots use the adjugate row of the central
factor at the same shared root.  No limiting evaluation point is
returned.  The same finite scaling makes all central evaluations
invertible and gives the actual independent last-δ row restrictions. -/
theorem paired_scaled_tail_actual1630 {l δ n:ℕ}
    (hδ:δ≤l) (B:Matrix (Fin l) (Fin l) ℂ[X])
    (h0:B.map (evalRingHom 0)=1)
    (t:Fin n→ℂ) (D:Fin δ→Fin n) :
    ∃σ:ℂ,σ≠0 ∧ (∀i,(B.map (evalRingHom (t i*σ))).det≠0) ∧
      ∃ζ:Fin δ→Fin l→ℂ,
       (∀s i,ζ s i=((B.map (evalRingHom (t (D s)*σ))).adjugate)
         (pairedTailIndex1550 hδ s) i) ∧
       Function.Injective (Matrix.of (fun i j=>ζ i (pairedTailIndex1550 hδ j))).mulVec := by
  classical
  let K:=pairedTailIndex1550 hδ
  obtain ⟨σ,hσ,hB,hT⟩ := paired_scaled_tail1550 B h0 t D K
  let ζ : Fin δ→Fin l→ℂ := fun s i=>((B.map (evalRingHom (t (D s)*σ))).adjugate) (K s) i
  refine ⟨σ,hσ,hB,ζ,fun _ _=>rfl,?_⟩
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT))

/-- The row of the adjugate supplies exactly the same zero test as the
row of the inverse used in the actual repeated-right-factor image. -/
theorem paired_adjugate_test1630 {l:ℕ} (B:Matrix (Fin l) (Fin l) ℂ)
    (hB:B.det≠0) (j:Fin l) (f:Fin l→ℂ) :
    dotProduct (fun i=>B.adjugate j i) f=0 ↔
      dotProduct (fun i=>B⁻¹ j i) f=0 := by
  classical
  let u := (isUnit_iff_ne_zero.mpr hB : IsUnit B.det)
  have hRead : dotProduct (fun i=>B⁻¹ j i) f=
      (↑u.unit⁻¹:ℂ)*dotProduct (fun i=>B.adjugate j i) f := by
    rw [B.nonsing_inv_apply u]
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((↑u.unit⁻¹:ℂ)*B.adjugate j i)*f i=_
    ring
  have hUnit:(↑u.unit⁻¹:ℂ)≠0:=Units.ne_zero _
  rw [hRead,mul_eq_zero]
  exact (or_iff_right hUnit).symm

#print axioms paired_scaled_tail_actual1630
#print axioms paired_adjugate_test1630
end
end RectangularH3.Four.V24
