import G29FullPair1011PhysicalCover
import ProjectedLift

namespace RectangularH3.External.G29.FullPair1011
open RectangularH3.Packet Matrix LinearMap
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

abbrev Arm := (Fin 2 × Fin 9 × Fin 25) ⊕ (Fin 2 × Fin 9 × Fin 47)
abbrev Column := Retained ⊕ Arm

def actualRows : Column → WideRow 608 25 47 75
  | .inl j => projectedRows j
  | .inr (.inl (s,i,u)) => armXRow s i u
  | .inr (.inr (s,i,v)) => armYRow s i v

def actualA : Matrix Phys Column ℂ :=
  wideBlock classify (5 : Fin 38) actualRows witnessX witnessY

def restrictKeep : (Phys → ℂ) →ₗ[ℂ] (Retained → ℂ) where
  toFun f := f ∘ physicalOf
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projected_read (u : Retained → ℂ) :
    restrictKeep (actualA.mulVec (Sum.elim u (0 : Arm → ℂ))) = projectedA.mulVec u := by
  funext p
  change actualA.mulVec (Sum.elim u (0 : Arm → ℂ)) (physicalOf p) = _
  rw [Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

private theorem phys_ext {p q : Phys} (hX : p.1=q.1) (hY : p.2.1=q.2.1)
    (hZ : p.2.2.val=q.2.2.val) : p=q :=
  Prod.ext hX (Prod.ext hY (Subtype.ext hZ))

private theorem owner_readY (p : Phys) (h : ¬keep (sideOf p) p.2.1.val) :
    ∃ i : Fin 9, (ownerRole (sideOf p) i).val=p.2.1.val := by
  unfold keep at h
  let i : Fin 9 := ⟨p.2.1.val-9*(sideOf p).val,by omega⟩
  refine ⟨i,?_⟩
  change 9*(sideOf p).val+(p.2.1.val-9*(sideOf p).val)=p.2.1.val
  omega

private theorem owner_readX (p : Phys) (h : ¬keep (sideOf p) p.1.val) :
    ∃ i : Fin 9, (ownerRole (sideOf p) i).val=p.1.val := by
  unfold keep at h
  let i : Fin 9 := ⟨p.1.val-9*(sideOf p).val,by omega⟩
  refine ⟨i,?_⟩
  change 9*(sideOf p).val+(p.1.val-9*(sideOf p).val)=p.1.val
  omega

private theorem coord_product (p q : Phys) :
    axis p.1 q.1 * (axis p.2.1 q.2.1 * axis p.2.2.val q.2.2.val) =
      (Pi.single p (1:ℂ) : Phys → ℂ) q := by
  by_cases hp : q=p
  · subst q
    simp [axis]
  · by_cases hx : p.1=q.1
    · by_cases hy : p.2.1=q.2.1
      · have hz : p.2.2.val≠q.2.2.val := fun he => hp (phys_ext hx hy he).symm
        simp [axis,hz,hp]
      · simp [axis,hy,hp]
    · simp [axis,hx,hp]

theorem owned_unit (p : Phys) (h : ¬keep (sideOf p) p.1.val ∨ ¬keep (sideOf p) p.2.1.val) :
    Pi.single p (1:ℂ) ∈ range actualA.mulVecLin := by
  classical
  rcases h with hx|hy
  · obtain ⟨i,hi⟩ := owner_readX p hx
    refine ⟨Pi.single (.inr (.inr (sideOf p,i,p.2.1))) 1,?_⟩
    funext q
    change (actualA *ᵥ Pi.single (.inr (.inr (sideOf p,i,p.2.1))) 1) q = _
    rw [Matrix.mulVec_single_one,Matrix.col_apply]
    change witnessX (originalOwnerLabel (sideOf p) i) q.1 *
      (axis p.2.1 q.2.1 * axis (axisOfSide (sideOf p)) q.2.2.val) = _
    rw [ownerX_factor,show (⟨(ownerRole (sideOf p) i).val,by have := (ownerRole (sideOf p) i).isLt; omega⟩ : Fin 25)=p.1 from Fin.ext hi,sideOf_third]
    exact coord_product p q
  · obtain ⟨i,hi⟩ := owner_readY p hy
    refine ⟨Pi.single (.inr (.inl (sideOf p,i,p.1))) 1,?_⟩
    funext q
    change (actualA *ᵥ Pi.single (.inr (.inl (sideOf p,i,p.1))) 1) q = _
    rw [Matrix.mulVec_single_one,Matrix.col_apply]
    change axis p.1 q.1 *
      (witnessY (originalOwnerLabel (sideOf p) i) q.2.1 * axis (axisOfSide (sideOf p)) q.2.2.val) = _
    rw [ownerY_factor,show (⟨(ownerRole (sideOf p) i).val,by have := (ownerRole (sideOf p) i).isLt; omega⟩ : Fin 47)=p.2.1 from Fin.ext hi,sideOf_third]
    exact coord_product p q

theorem kernel_keep_in_range : ker restrictKeep ≤ range actualA.mulVecLin := by
  classical
  intro f hf
  have hzero := LinearMap.mem_ker.mp hf
  have hexp : f = ∑ p : Phys, f p • Pi.single p (1:ℂ) := by
    funext q
    simp [Pi.single_apply,smul_eq_mul]
  rw [hexp]
  apply (range actualA.mulVecLin).sum_mem
  intro p _
  by_cases h : keep (sideOf p) p.1.val ∧ keep (sideOf p) p.2.1.val
  · obtain ⟨q,hq⟩ := physicalOf_surj_keep p h.1 h.2
    have hh := congrFun hzero q
    change f (physicalOf q)=0 at hh
    rw [hq] at hh
    simp [hh]
  · exact (range actualA.mulVecLin).smul_mem (f p) (owned_unit p (not_and_or.mp h))

theorem block1011_surjective :
    Function.Surjective (wideBlock classify (5 : Fin 38) actualRows witnessX witnessY).mulVec := by
  apply RectangularH3.surjective_of_projected_and_kernel actualA.mulVecLin restrictKeep
  · intro y
    obtain ⟨u,hu⟩ := projected_surjective y
    exact ⟨Sum.elim u 0,(projected_read u).trans hu⟩
  · exact kernel_keep_in_range

#print axioms block1011_surjective
end
end RectangularH3.External.G29.FullPair1011
