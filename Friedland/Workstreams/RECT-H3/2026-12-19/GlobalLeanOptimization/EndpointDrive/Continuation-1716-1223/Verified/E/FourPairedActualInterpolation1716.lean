import FourPairedOriginalChain1716
import FourPairedLeftData1716
import FourPairedRightData1716
import FourPairedCentral1716
import FourCyclicSchedule1338
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Classical
noncomputable section

/-- Actual complete V24 §6.18–20 paired interval interpolation, including
both regimes q=1 and q≥2. The same ordinary donor slopes and distinct
extra tests annihilate every original interval and the terminal δ
coordinates. No unconstrained repeated-root image premise remains. -/
theorem paired_actual_interpolation1716 {l q v k J δ:ℕ}
    (hl:2≤l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hδ:0<δ) (hδl:δ<l) (hEq:k*l=J*(q*l+v)+δ)
    (hRight:q=1→2*δ≤v) (hLeft:2≤q→δ≤(l/2)*(q-1)) :
    ∃ (t:Fin (q*l+v-δ)→ℂ) (sel:Fin δ↪Fin (q*l+v-δ))
      (ζ:Fin (q*l+v-δ)→Fin l→ℂ) (ξ:Fin δ→Fin l→ℂ),
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧ (∀s,ξ s≠0) ∧
      Function.Injective (Matrix.of (fun i j=>ξ i (pairedTailIndex1550 hδl.le j))).mulVec ∧
      ∀ X₀:ℕ→Fin l→ℂ,
        (∀i,i<J→∀j,dotProduct (ζ j)
          (fun x=>(intervalPoly1338 X₀ ((i*(q*l+v))/l)
            (intervalWidth1338 l (i*(q*l+v)) ((i+1)*(q*l+v))) x).eval (t j))=0) →
        (∀i,i<J→∀s,dotProduct (ξ s)
          (fun x=>(intervalPoly1338 X₀ ((i*(q*l+v))/l)
            (intervalWidth1338 l (i*(q*l+v)) ((i+1)*(q*l+v))) x).eval (t (sel s)))=0) →
        (∀s,dotProduct (ξ s) (X₀ (k-1))=0) →
        ∀r,r<k→∀x,X₀ r x=0 := by
  classical
  let π:=cyclicShiftPerm1338 hvl
  obtain ⟨β,tB,γ,ζB,hβ,hiB,htB,hγ,hDet,hBI⟩:=paired_central_actual1716 π
  let B:=cyclicPolyMatrix1338 π β (fun _=>1)
  have hB0:B.map (evalRingHom 0)=1:=by
    ext i j
    simp [B,cyclicPolyMatrix1338,Matrix.one_apply]
    split_ifs <;> simp
  have hSide:Nonempty (PairedSideData1716 (q:=q) hvl.le hδl.le B tB):=by
    by_cases h:q=1
    · rw [h]
      exact paired_right_data1716 hvl.le hδl.le (hRight h) B hB0 tB γ hγ hDet
    · have h2:2≤q:=by omega
      exact paired_left_data1716 hl h2 hvl.le hδl.le (hLeft h2) B tB
  obtain ⟨D⟩:=hSide
  have hδm:δ≤q*l+v:=by
    have hm:=Nat.mul_le_mul_right l (show 1≤q by omega)
    simp only [one_mul] at hm
    omega
  exact paired_original_interval_chain1716 (by omega) hq hv hvl hJ hδ hδl hδm hEq π
    (cyclic_shift_val1338 hvl) β hβ tB hiB htB γ hγ hDet ζB (fun i=>(hBI i).1)
      (fun i=>(hBI i).2) D

#print axioms paired_actual_interpolation1716
end
end RectangularH3.Four.V24
