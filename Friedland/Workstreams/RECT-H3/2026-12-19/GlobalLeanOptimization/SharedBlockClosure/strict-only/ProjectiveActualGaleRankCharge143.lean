import ProjectiveSupportMotion133
import HigherSameRealizedCharge143

/-! HIGHER §1: the kernel of the genuine support motion is the product of
the individual P∩K_i. Hence q_P + c p = ν + r w, without a fake
independence assumption on labels or on the column velocities. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K H R V : Type*} [Field K] {C : R → Type*}
  [Fintype R] [∀ i, Fintype (C i)]

private def localKernel133 (B : (i : R) → C i → V → K)
    (f : Matrix ((i : R) × C i) Unit K) (i : R) : Submodule K (C i → K) :=
  (Support131 B f).comap (pairFrame133 B i)

theorem all_labelled_in_support_implies_velocity133
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K) (g : ((i : R) × C i) → K)
    (h : ∀ i, pairFrame133 B i (fun j => g ⟨i,j⟩) ∈ Support131 B f) :
    g ∈ WordVelocity133 B Γ f := by
  change ∀ r, (fun v => (fixedPairGale B Γ).mulVecLin g (r,v)) ∈ Support131 B f
  intro r
  have he : (fun v => (fixedPairGale B Γ).mulVecLin g (r,v)) =
      ∑ i, Γ r i • pairFrame133 B i (fun j => g ⟨i,j⟩) := by
    funext v
    change (fixedPairGale B Γ * asColumn133 g) (r,v) () = _
    rw [fixedPairGale_row,Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (h i))

private def motionKernelEquiv133
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K)
    (r : Support131 B f →ₗ[K] (R → K))
    (h : ∀ g, (supportMotion133 B Γ f r g).comp (pairValues B f).mulVecLin.rangeRestrict =
      (Support131 B f).mkQ.comp (wordLinear133 B g.1)) :
    LinearMap.ker (supportMotion133 B Γ f r) ≃ₗ[K] (∀ i, localKernel133 B f i) where
  toFun g i := ⟨fun j => g.1.1 ⟨i,j⟩,
    (support_motion_ker133 B Γ f r g.1 (h g.1)).mp g.2 i⟩
  invFun w :=
    let g : ((i : R) × C i) → K := fun ij => (w ij.1).1 ij.2
    let hg := fun i => (w i).2
    let gt : WordVelocity133 B Γ f := ⟨g,all_labelled_in_support_implies_velocity133 B Γ f g hg⟩
    ⟨gt,(support_motion_ker133 B Γ f r gt (h gt)).mpr hg⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem local_frame_kernel_finrank133
    (B : (i : R) → C i → V → K)
    (f : Matrix ((i : R) × C i) Unit K) (i : R)
    (hi : Function.Injective (pairFrame133 B i)) :
    finrank K (localKernel133 B f i) =
      finrank K ↥(Support131 B f ⊓ LinearMap.range (pairFrame133 B i)) := by
  have he := (Submodule.equivMapOfInjective (pairFrame133 B i) hi (localKernel133 B f i)).finrank_eq
  rw [localKernel133,Submodule.map_comap_eq,inf_comm] at he
  exact he

variable [Fintype H] [Fintype V]

/-- The rank formula is valid for the physical word path even before
assuming the contact cut ranks are constant across labels. -/
theorem actual_support_motion_rank_sum133 [Infinite K]
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K)
    (r : Support131 B f →ₗ[K] (R → K))
    (hr : (pairValues B f).mulVecLin.rangeRestrict.comp r = LinearMap.id)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hSupport : ∀ (Λ : Matrix H R K) (f' : Matrix ((i : R) × C i) Unit K),
      Λ.rank = Fintype.card H → (fixedPairGale B Λ).rank = (fixedPairGale B Γ).rank →
      fixedPairGale B Λ * f' = 0 → (pairValues B f').rank ≤ (pairValues B f).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (hFrames : ∀ i, Function.Injective (pairFrame133 B i)) :
    finrank K (LinearMap.range (supportMotion133 B Γ f r)) +
      (∑ i, finrank K ↥(Support131 B f ⊓ LinearMap.range (pairFrame133 B i))) =
      finrank K (LinearMap.ker (fixedPairGale B Γ).mulVecLin) +
        Fintype.card H * finrank K (Support131 B f) := by
  have hker := (motionKernelEquiv133 B Γ f r
    (support_motion_readout133 B Γ f r hr hΓ hmax hSupport hf)).finrank_eq
  rw [Module.finrank_pi_fintype] at hker
  simp_rw [fun i => local_frame_kernel_finrank133 B f i (hFrames i)] at hker
  have hrank := (supportMotion133 B Γ f r).finrank_range_add_finrank_ker
  rw [hker] at hrank
  exact hrank.trans (actual_word_velocity_finrank131 B Γ f hΓ hmax hf)

/-- Paper's notation: h=r−c, p=dim P, and each cut has codimension w in P.
The checked equality is naturally stated without natural subtraction. -/
theorem actual_support_motion_rank133 [Infinite K]
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K)
    (r : Support131 B f →ₗ[K] (R → K))
    (hr : (pairValues B f).mulVecLin.rangeRestrict.comp r = LinearMap.id)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hSupport : ∀ (Λ : Matrix H R K) (f' : Matrix ((i : R) × C i) Unit K),
      Λ.rank = Fintype.card H → (fixedPairGale B Λ).rank = (fixedPairGale B Γ).rank →
      fixedPairGale B Λ * f' = 0 → (pairValues B f').rank ≤ (pairValues B f).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (hFrames : ∀ i, Function.Injective (pairFrame133 B i))
    (c w : ℕ) (hc : Fintype.card H + c = Fintype.card R)
    (hw : ∀ i, finrank K ↥(Support131 B f ⊓ LinearMap.range (pairFrame133 B i)) + w =
      finrank K (Support131 B f)) :
    finrank K (LinearMap.range (supportMotion133 B Γ f r)) + c * finrank K (Support131 B f) =
      finrank K (LinearMap.ker (fixedPairGale B Γ).mulVecLin) + Fintype.card R * w := by
  have h0 := actual_support_motion_rank_sum133 B Γ f r hr hΓ hmax hSupport hf hFrames
  have hsum : (∑ i, finrank K ↥(Support131 B f ⊓ LinearMap.range (pairFrame133 B i))) +
      Fintype.card R * w = Fintype.card R * finrank K (Support131 B f) := by
    have he := Finset.sum_congr (rfl : (Finset.univ : Finset R)=Finset.univ)
      (fun i _ => hw i)
    simpa [Finset.sum_add_distrib,nsmul_eq_mul] using he
  have hm := congrArg (fun n => n * finrank K (Support131 B f)) hc
  rw [Nat.add_mul] at hm
  omega

#print axioms actual_support_motion_rank_sum133
#print axioms actual_support_motion_rank133
end
section GaleCharge
variable {K H R V : Type*} [Field K] [Infinite K] [Fintype H] [Fintype R] [Fintype V]
  {C : R → Type*} [∀ i, Fintype (C i)]

/-- Use the actual 133 Gale velocity rank, not an externally assumed scalar
rank, in the HIGHER charge. Both flag derivatives use WordVelocity133. -/
theorem higher_charge_from_actual_gale_word133
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K)
    (a : Support131 B f →ₗ[K] (R → K))
    (ha : (pairValues B f).mulVecLin.rangeRestrict.comp a=LinearMap.id)
    (hΓ : Γ.rank=Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank=Fintype.card H →
      (fixedPairGale B Λ).rank≤(fixedPairGale B Γ).rank)
    (hSupport : ∀ (Λ : Matrix H R K) (f' : Matrix ((i : R) × C i) Unit K),
      Λ.rank=Fintype.card H → (fixedPairGale B Λ).rank=(fixedPairGale B Γ).rank →
      fixedPairGale B Λ*f'=0 → (pairValues B f').rank≤(pairValues B f).rank)
    (hf : fixedPairGale B Γ*f=0)
    (hFrames : ∀ i, Function.Injective (pairFrame133 B i))
    (c w : ℕ) (hc : Fintype.card H+c=Fintype.card R)
    (hw : ∀ i, finrank K ↥(Support131 B f ⊓ LinearMap.range (pairFrame133 B i))+w =
      finrank K (Support131 B f))
    (hν : 0<finrank K (LinearMap.ker (fixedPairGale B Γ).mulVecLin))
    (Z : Submodule K (V→K)) (hPZ : Support131 B f ≤ Z)
    (hSplit : finrank K (Support131 B f)=c ∨ finrank K (Support131 B f)=finrank K Z)
    (dZ : WordVelocity133 B Γ f →ₗ[K] (Z →ₗ[K] (V→K) ⧸ Z))
    (hCompat : ∀ u p, Submodule.factor hPZ (supportMotion133 B Γ f a u p) =
      dZ u ⟨p.val,hPZ p.property⟩) :
    1+Fintype.card R*w≤finrank K (LinearMap.range dZ)+c*finrank K Z := by
  have hRank := actual_support_motion_rank133 B Γ f a ha hΓ hmax hSupport hf hFrames c w hc hw
  exact higher_actual_motion_charge142 _ _ _ _ _ _ _ _ hν (Submodule.finrank_mono hPZ)
    hSplit hRank (higher_flag_motion_quotient_budget142 _ _ hPZ _ dZ hCompat)

#print axioms higher_charge_from_actual_gale_word133
end GaleCharge
end RectangularH3.Projective
