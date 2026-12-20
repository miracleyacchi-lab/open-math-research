import G29Small01Arms
import ProjectedLift

namespace RectangularH3.External.G29.Small01
open RectangularH3.Packet FullPairRoles Matrix LinearMap
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def fullA01 : Matrix Phys01 Col01 ℂ :=
  wideBlock classify (0 : Fin 38) fullRows01 xWitness yWitness

def restrict01 : (Phys01 → ℂ) →ₗ[ℂ] (Fin 2208 → ℂ) where
  toFun f := f ∘ toPhys
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projected01Int : Matrix (Fin 2208) (Fin 2208) ℤ := Matrix.of fun i j =>
  evalTape xTape (lLabel j) (toPhys i).1.val *
    (evalTape yTape (rLabel j) (toPhys i).2.1.val * (if actives j (sideOfAddr i) then 1 else 0))

def projected01 := projected01Int.map (Int.castRingHom ℂ)

theorem projected01_eq (i j : Fin 2208) :
    wideBlock classify (0 : Fin 38) pointRows xWitness yWitness (toPhys i) j = projected01 i j := by
  have hz (k : Fin 2) : zWitness j (sideAxis k) = if actives j k then 1 else 0 := by
    rcases side_cases k with h|h
    · subst k; rfl
    · subst k; rfl
  change xWitness (lLabel j) (toPhys i).1 *
    (yWitness (rLabel j) (toPhys i).2.1 * zWitness j (sideAxis (sideOfAddr i))) = _
  rw [hz]
  unfold projected01 projected01Int xWitness yWitness
  simp only [Matrix.map_apply,Matrix.of_apply,map_mul]
  split <;> simp

theorem projected01_read_full (u : Fin 2208 → ℂ) :
    restrict01 (fullA01.mulVec (Sum.elim u (0 : Arm01 → ℂ))) = projected01.mulVec u := by
  funext p
  change fullA01.mulVec (Sum.elim u (0 : Arm01 → ℂ)) (toPhys p) = _
  rw [Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [show fullA01 (toPhys p) (.inl j) = _ from projected01_eq p j]

private theorem phys_ext01 {p q : Phys01} (hX : p.1=q.1) (hY : p.2.1=q.2.1)
    (hZ : p.2.2.val=q.2.2.val) : p=q :=
  Prod.ext hX (Prod.ext hY (Subtype.ext hZ))

private theorem coord_product01 (p q : Phys01) :
    axis p.1 q.1 * (axis p.2.1 q.2.1 * axis p.2.2.val q.2.2.val) =
      (Pi.single p (1:ℂ) : Phys01 → ℂ) q := by
  by_cases hp : q=p
  · subst q
    simp [axis]
  · by_cases hx : p.1=q.1
    · by_cases hy : p.2.1=q.2.1
      · have hz : p.2.2.val≠q.2.2.val := fun he => hp (phys_ext01 hx hy he).symm
        simp [axis,hz,hp]
      · simp [axis,hy,hp]
    · simp [axis,hx,hp]

theorem owned01_unit (p : Phys01)
    (h : ¬ownerKeep (sideOfPhys01 p) p.1.val ∨ ¬ownerKeep (sideOfPhys01 p) p.2.1.val) :
    Pi.single p (1:ℂ) ∈ range fullA01.mulVecLin := by
  classical
  rcases h with hx|hy
  · obtain ⟨i,hi,hic⟩ := ownerCoord_exists (sideOfPhys01 p) p.1.val hx
    refine ⟨Pi.single (.inr (.inr (i,p.2.1))) 1,?_⟩
    funext q
    change (fullA01 *ᵥ Pi.single (.inr (.inr (i,p.2.1))) 1) q = _
    rw [Matrix.mulVec_single_one,Matrix.col_apply]
    change xWitness (ownerLabel i) q.1 * (axis p.2.1 q.2.1 * axis (ownerAxis i) q.2.2.val) = _
    rw [ownX,show (⟨ownerCoord i,(ownerCoord_bound i).trans (by decide)⟩ : Fin 25)=p.1
      from Fin.ext hic,hi,real_sideAxis]
    exact coord_product01 p q
  · obtain ⟨i,hi,hic⟩ := ownerCoord_exists (sideOfPhys01 p) p.2.1.val hy
    refine ⟨Pi.single (.inr (.inl (i,p.1))) 1,?_⟩
    funext q
    change (fullA01 *ᵥ Pi.single (.inr (.inl (i,p.1))) 1) q = _
    rw [Matrix.mulVec_single_one,Matrix.col_apply]
    change axis p.1 q.1 * (yWitness (ownerLabel i) q.2.1 * axis (ownerAxis i) q.2.2.val) = _
    rw [ownY,show (⟨ownerCoord i,(ownerCoord_bound i).trans (by decide)⟩ : Fin 47)=p.2.1
      from Fin.ext hic,hi,real_sideAxis]
    exact coord_product01 p q

theorem kernel01_in_range : ker restrict01 ≤ range fullA01.mulVecLin := by
  classical
  intro f hf
  have hzero := LinearMap.mem_ker.mp hf
  have hexp : f = ∑ p : Phys01, f p • Pi.single p (1:ℂ) := by
    funext q
    simp [Pi.single_apply,smul_eq_mul]
  rw [hexp]
  apply (range fullA01.mulVecLin).sum_mem
  intro p _
  by_cases h : ownerKeep (sideOfPhys01 p) p.1.val ∧ ownerKeep (sideOfPhys01 p) p.2.1.val
  · obtain ⟨q,hq⟩ := toPhys_surj_keep p h.1 h.2
    have hh := congrFun hzero q
    change f (toPhys q)=0 at hh
    rw [hq] at hh
    simp [hh]
  · exact (range fullA01.mulVecLin).smul_mem (f p) (owned01_unit p (not_and_or.mp h))

theorem block01_surjective (hproj : Function.Surjective projected01.mulVec) :
    Function.Surjective (wideBlock classify (0 : Fin 38) fullRows01 xWitness yWitness).mulVec := by
  apply RectangularH3.surjective_of_projected_and_kernel fullA01.mulVecLin restrict01
  · intro y
    obtain ⟨u,hu⟩ := hproj y
    exact ⟨Sum.elim u 0,(projected01_read_full u).trans hu⟩
  · exact kernel01_in_range

theorem original_small01_endpoint (hproj : Function.Surjective projected01.mulVec) :
    (∀ j, WideBlockAllowed owner originalRoster exp01 (fullRows01 j)) ∧
    (∀ j k, classify k ≠ (0 : Fin 38) → (fullRows01 j).2 k = 0) ∧
    ∃ x y, Function.Surjective (wideBlock classify (0 : Fin 38) fullRows01 x y).mulVec :=
  ⟨fullRows01_allowed,fullRows01_support,xWitness,yWitness,block01_surjective hproj⟩

#print axioms block01_surjective
#print axioms original_small01_endpoint
end
end RectangularH3.External.G29.Small01
