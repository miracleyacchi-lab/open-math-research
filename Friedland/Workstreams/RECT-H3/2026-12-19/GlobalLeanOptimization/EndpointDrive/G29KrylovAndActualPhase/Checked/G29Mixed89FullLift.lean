import G29Mixed89Arms
import G29Mixed89Support
import ProjectedLift

namespace RectangularH3.External.G29.Mixed89
open RectangularH3.Packet FullPairRoles Matrix LinearMap
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def fullA89 : Matrix Phys89 Col89 ℂ :=
  wideBlock classify (4 : Fin 38) fullRows89 xWitness yWitness

def restrict89 : (Phys89 → ℂ) →ₗ[ℂ] (Fin 1387 → ℂ) where
  toFun f := f ∘ toPhys
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projected89_read_full (u : Fin 1387 → ℂ) :
    restrict89 (fullA89.mulVec (Sum.elim u (0 : Arm89 → ℂ))) = projected89.mulVec u := by
  funext p
  change fullA89.mulVec (Sum.elim u (0 : Arm89 → ℂ)) (toPhys p) = _
  rw [Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

private theorem phys_ext89 {p q : Phys89} (hX : p.1=q.1) (hY : p.2.1=q.2.1)
    (hZ : p.2.2.val=q.2.2.val) : p=q :=
  Prod.ext hX (Prod.ext hY (Subtype.ext hZ))

private theorem coord_product89 (p q : Phys89) :
    axis p.1 q.1 * (axis p.2.1 q.2.1 * axis p.2.2.val q.2.2.val) =
      (Pi.single p (1:ℂ) : Phys89 → ℂ) q := by
  by_cases hp : q=p
  · subst q
    simp [axis]
  · by_cases hx : p.1=q.1
    · by_cases hy : p.2.1=q.2.1
      · have hz : p.2.2.val≠q.2.2.val := fun he => hp (phys_ext89 hx hy he).symm
        simp [axis,hz,hp]
      · simp [axis,hy,hp]
    · simp [axis,hx,hp]

theorem owned89_unit (p : Phys89)
    (h : ¬ownerKeep (sideOfPhys89 p) p.1.val ∨ ¬ownerKeep (sideOfPhys89 p) p.2.1.val) :
    Pi.single p (1:ℂ) ∈ range fullA89.mulVecLin := by
  classical
  rcases h with hx|hy
  · obtain ⟨i,hi,hic⟩ := ownerCoord_exists (sideOfPhys89 p) p.1.val hx
    refine ⟨Pi.single (.inr (.inr (i,p.2.1))) 1,?_⟩
    funext q
    change (fullA89 *ᵥ Pi.single (.inr (.inr (i,p.2.1))) 1) q = _
    rw [Matrix.mulVec_single_one,Matrix.col_apply]
    change xWitness (ownerLabel i) q.1 * (axis p.2.1 q.2.1 * axis (ownerAxis i) q.2.2.val) = _
    rw [ownX,show (⟨ownerCoord i,(ownerCoord_bound i).trans (by decide)⟩ : Fin 25)=p.1
      from Fin.ext hic,hi,real_sideAxis]
    exact coord_product89 p q
  · obtain ⟨i,hi,hic⟩ := ownerCoord_exists (sideOfPhys89 p) p.2.1.val hy
    refine ⟨Pi.single (.inr (.inl (i,p.1))) 1,?_⟩
    funext q
    change (fullA89 *ᵥ Pi.single (.inr (.inl (i,p.1))) 1) q = _
    rw [Matrix.mulVec_single_one,Matrix.col_apply]
    change axis p.1 q.1 * (yWitness (ownerLabel i) q.2.1 * axis (ownerAxis i) q.2.2.val) = _
    rw [ownY,show (⟨ownerCoord i,(ownerCoord_bound i).trans (by decide)⟩ : Fin 47)=p.2.1
      from Fin.ext hic,hi,real_sideAxis]
    exact coord_product89 p q

theorem kernel89_in_range : ker restrict89 ≤ range fullA89.mulVecLin := by
  classical
  intro f hf
  have hzero := LinearMap.mem_ker.mp hf
  have hexp : f = ∑ p : Phys89, f p • Pi.single p (1:ℂ) := by
    funext q
    simp [Pi.single_apply,smul_eq_mul]
  rw [hexp]
  apply (range fullA89.mulVecLin).sum_mem
  intro p _
  by_cases h : ownerKeep (sideOfPhys89 p) p.1.val ∧ ownerKeep (sideOfPhys89 p) p.2.1.val
  · obtain ⟨q,hq⟩ := toPhys_surj_keep p h.1 h.2
    have hh := congrFun hzero q
    change f (toPhys q)=0 at hh
    rw [hq] at hh
    simp [hh]
  · exact (range fullA89.mulVecLin).smul_mem (f p) (owned89_unit p (not_and_or.mp h))

theorem block89_surjective :
    Function.Surjective (wideBlock classify (4 : Fin 38) fullRows89 xWitness yWitness).mulVec := by
  apply RectangularH3.surjective_of_projected_and_kernel fullA89.mulVecLin restrict89
  · intro y
    obtain ⟨u,hu⟩ := projected89_surjective y
    exact ⟨Sum.elim u 0,(projected89_read_full u).trans hu⟩
  · exact kernel89_in_range

theorem original_mixed89_endpoint :
    (∀ j, WideBlockAllowed owner originalRoster exp01 (fullRows89 j)) ∧
    (∀ j k, classify k ≠ (4 : Fin 38) → (fullRows89 j).2 k = 0) ∧
    ∃ x y, Function.Surjective (wideBlock classify (4 : Fin 38) fullRows89 x y).mulVec :=
  ⟨fullRows89_allowed,fullRows89_support,xWitness,yWitness,block89_surjective⟩

#print axioms block89_surjective
#print axioms original_mixed89_endpoint
end
end RectangularH3.External.G29.Mixed89
