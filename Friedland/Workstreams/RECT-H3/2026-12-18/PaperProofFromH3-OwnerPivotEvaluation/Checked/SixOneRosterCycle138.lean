import SixOneRootRoster137
import SixOneActualRoot137
import SixOneCycleWeights134

/-! The genuine determinant roots and image rows are constructed simultaneously
for the original weighted shift by prescribing disjoint radii on its cycles. -/
namespace RectangularH3.FirstAxes.SixOne

open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section

theorem finRotate_weight_for_radius (n : ℕ) (e : Fin (n+1) → ℕ)
    {r : ℝ} (hr : 0<r) :
    ∃ u : Fin (n+1) → ℂ, (∀ i,u i≠0) ∧
      (binH (finRotate (n+1)) u e).det =
        C (-((r:ℂ)^(∑ i,e i))⁻¹) * radiusFactor r (∑ i,e i) := by
  cases n with
  | zero =>
    let κ : ℂ := -((r:ℂ)^(e 0))⁻¹
    have hκ : κ≠0 :=
      neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hr.ne')))
    refine ⟨fun _ => κ,fun _ => hκ,?_⟩
    rw [show finRotate (0+1) = 1 by exact finRotate_one,binH_id_det]
    simpa [κ] using (radiusFactor_normalized hr (e 0))
  | succ n =>
    apply binH_weight_for_radius _ (finRotate_orbitAll _) ?_ e hr
    intro i h
    rw [finRotate_apply] at h
    have h' : (1 : Fin (n+1+1))=0 := add_left_cancel (h.trans (add_zero i).symm)
    exact Fin.zero_ne_one h'.symm

def ExactRootRows {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (P : Matrix I I (Polynomial ℂ)) (t : Fin d → ℂ) (z : Fin d → I → ℂ) :=
  ∀ i (y : I → ℂ), (∑ j,z i j*y j)=0 ↔ ∃ x,(evalMatrix (t i) P).mulVec x=y

theorem actual_cycle_roster
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (n : ℕ) (E : Fin (n+1) × J ≃ I) (τ : Equiv.Perm I)
    (hE : ∀ ij, E ((Equiv.prodCongrLeft (fun _ => finRotate (n+1))) ij)=τ (E ij))
    (e : I → ℕ) (he : ∀ i,0<e i)
    (r : J → ℝ) (hr : ∀ j,0<r j) (hi : Function.Injective r) :
    ∃ (u : I → ℂ) (t : Fin (∑ i,e i) → ℂ)
      (z : Fin (∑ i,e i) → I → ℂ) (c : ℂ),
      (∀ i,u i≠0) ∧ Function.Injective t ∧ (∀ i,t i≠0) ∧ c≠0 ∧
      (binH τ u e).det=C c * ∏ i,(X-C (t i)) ∧ ExactRootRows (binH τ u e) t z := by
  classical
  let m (j : J) := ∑ i : Fin (n+1), e (E (i,j))
  have hm (j : J) : 0<m j := Finset.sum_pos (fun i _ => he (E (i,j))) Finset.univ_nonempty
  let κ (j : J) : ℂ := -((r j : ℂ)^(m j))⁻¹
  have hκ (j : J) : κ j≠0 :=
    neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (hr j).ne')))
  have perCycle (j : J) : ∃ w : Fin (n+1) → ℂ,(∀ i,w i≠0) ∧
      (binH (finRotate (n+1)) w (fun i => e (E (i,j)))).det=
        C (κ j)*radiusFactor (r j) (m j) := finRotate_weight_for_radius n _ (hr j)
  choose w hw hdet using perCycle
  let u (i : I) := w (E.symm i).2 (E.symm i).1
  have hu' (i : Fin (n+1)) (j : J) : u (E (i,j))=w j i := by simp [u]
  have hu (i : I) : u i≠0 := hw _ _
  let P := (binH τ u e).det
  let Q := ∏ j,radiusFactor (r j) (m j)
  let Ctot := ∏ j,κ j
  have hCtot : Ctot≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hκ j)
  have hPQ : P=C Ctot * Q := by
    calc
      P = (binH (Equiv.prodCongrLeft (fun _ : J => finRotate (n+1)))
          (fun ij => u (E ij)) (fun ij => e (E ij))).det :=
        binH_det_conjugate E _ τ hE _ _
      _ = ∏ j,(binH (finRotate (n+1)) (w j) (fun i => e (E (i,j)))).det := by
          simpa only [hu'] using binH_disjoint_cycles_det
            (fun _ : J => finRotate (n+1)) (fun j i => u (E (i,j)))
            (fun j i => e (E (i,j)))
      _ = C Ctot * Q := by
          simp_rw [hdet]
          rw [Finset.prod_mul_distrib, ← map_prod]
  obtain ⟨hsep,hQ⟩ := all_radius_factors r m hr hm hi
  have hPsep : P.Separable := by
    rw [hPQ]
    exact hsep.unit_mul (isUnit_C.mpr hCtot.isUnit)
  have hdeg : P.natDegree=∑ i,e i := by
    rw [hPQ,natDegree_C_mul hCtot]
    change (∏ j,radiusFactor (r j) (m j)).natDegree=∑ i,e i
    rw [natDegree_prod _ _ (fun j _ => (radiusFactor_separable (hr j) (hm j)).ne_zero)]
    simp only [radiusFactor,natDegree_X_pow_sub_C]
    calc
      (∑ j,m j) = ∑ ij : Fin (n+1) × J,e (E ij) := by rw [Fintype.sum_prod_type_right]
      _ = _ := E.sum_comp e
  obtain ⟨t,ht,hpt,hro⟩ := complex_separable_roster P hPsep
  let T := t ∘ finCongr hdeg.symm
  have hT : Function.Injective T := ht.comp (finCongr hdeg.symm).injective
  have hPT : P=C P.leadingCoeff * ∏ i,(X-C (T i)) := by
    calc
      P = C P.leadingCoeff * ∏ i,(X-C (t i)) := hpt
      _ = _ := congrArg (fun M => C P.leadingCoeff * M)
        (Equiv.prod_comp (finCongr hdeg.symm) (fun i => X-C (t i))).symm
  have ht0 (i : Fin (∑ i,e i)) : P.eval (T i)=0 := hro _
  have hroot (i : Fin (∑ i,e i)) :
      T i≠0 ∧ ∃! j : J,(radiusFactor (r j) (m j)).eval (T i)=0 := by
    apply hQ
    have hh := ht0 i
    rw [hPQ, eval_mul, eval_C] at hh
    exact (mul_eq_zero.mp hh).resolve_left hCtot
  have hRow (i : Fin (∑ i,e i)) : ∃ z : I → ℂ, ∀ (y : I → ℂ),
      (∑ j,z j*y j)=0 ↔ ∃ x,(evalMatrix (T i) (binH τ u e)).mulVec x=y := by
    obtain ⟨hnz,j,hj,huni⟩ := hroot i
    have hbad : (binH (finRotate (n+1)) (w j) (fun i => e (E (i,j)))).det.eval (T i)=0 := by
      rw [hdet,eval_mul,hj,mul_zero]
    obtain ⟨z,_,hz⟩ := evaluated_ordered_cycle_image (finRotate (n+1))
      (finRotate_orbitAll n) (finRotate_symm_cyclicPrev n) (w j) (fun i => e (E (i,j)))
      (hw j) hnz hbad
    refine reindexed_actual_root_image (T i) E (fun _ => finRotate (n+1)) τ hE u e j z ?_ ?_
    · simp only [hu']; exact hz
    · intro j' hj'
      simp only [hu',← eval_detMatrix,hdet,eval_mul,eval_C]
      exact mul_ne_zero (hκ j') (fun heq => hj' (huni j' heq))
  choose z hz using hRow
  exact ⟨u,T,z,P.leadingCoeff,hu,hT,fun i => (hroot i).1,
    leadingCoeff_ne_zero.mpr hPsep.ne_zero,hPT,hz⟩

#print axioms finRotate_weight_for_radius
#print axioms actual_cycle_roster

end
end RectangularH3.FirstAxes.SixOne
