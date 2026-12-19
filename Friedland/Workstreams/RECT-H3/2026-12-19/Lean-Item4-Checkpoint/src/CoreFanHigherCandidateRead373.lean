import CoreFanHigherCandidateOpen371
import CoreFanHigherJointOriginal367

/-! The matrix rank gates in the raw marked chart are exactly the
direct-sum and transversality requirements of the physical construction. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
open scoped BigOperators
noncomputable section

def higherFlatDonor373 {m V : ℕ} :
    (Fin m → Fin V → ℂ) ≃ₗ[ℂ] (Fin m × Fin V → ℂ) where
  toFun x t := x t.1 t.2
  invFun x i j := x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def higherRawDonor373 {m V : ℕ} {Q : Type}
    (M : HigherMarked365 m → Matrix Q (Fin V) ℂ) :
    (Fin m → Fin V → ℂ) →ₗ[ℂ] (Q→ℂ) :=
  (higherDonorStack371 M).mulVecLin.comp higherFlatDonor373.toLinearMap

theorem higherSelect_apply373 {m V : ℕ} (i : Fin m) (x : Fin m → Fin V → ℂ) (v : Fin V→ℂ) :
    (higherSelect371 (V:=V) i).mulVec (Sum.elim (higherFlatDonor373 x) v)=x i := by
  classical
  let W : Matrix (Fin V) (Fin m × Fin V) ℂ := fun j t => if t=(i,j) then 1 else 0
  change (Matrix.fromCols W (0 : Matrix (Fin V) (Fin V) ℂ)).mulVec (Sum.elim (higherFlatDonor373 x) v) = _
  rw [Matrix.fromCols_mulVec_sumElim,Matrix.zero_mulVec,add_zero]
  funext j
  change (∑ t : Fin m × Fin V, (if t=(i,j) then (1:ℂ) else 0) * x t.1 t.2)=x i j
  rw [Finset.sum_eq_single (i,j)]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

theorem higherStack_apply373 {m V : ℕ} {Q : Type}
    (M : HigherMarked365 m → Matrix Q (Fin V) ℂ) (j : HigherMarked365 m)
    (x : Fin m → Fin V → ℂ) (v : Fin V→ℂ) :
    (higherFromCols371 M j).mulVec (Sum.elim (higherFlatDonor373 x) v) =
      higherRawDonor373 M x + (M j).mulVecLin v :=
  Matrix.fromCols_mulVec_sumElim _ _ _ _

theorem higherAugment_apply373 {m V : ℕ} {Q : Type}
    (M : HigherMarked365 m → Matrix Q (Fin V) ℂ) (i : Fin m)
    (x : Fin m → Fin V → ℂ) (v : Fin V→ℂ) :
    (higherAugmented371 M i).mulVec (Sum.elim (higherFlatDonor373 x) v) =
      Sum.elim (higherRawDonor373 M x + (M (.some none)).mulVecLin v) (x i) := by
  rw [higherAugmented371,Matrix.fromRows_mulVec,higherStack_apply373,higherSelect_apply373]

theorem higherCandidateRanks_iff373 {m V : ℕ} {Q : Type}
    (M : HigherMarked365 m → Matrix Q (Fin V) ℂ) :
    HigherCandidateRanks371 M ↔
    Function.Injective (higherRawDonor373 M) ∧
    Function.Surjective (fun z : (Fin m → Fin V→ℂ) × (Fin V→ℂ) =>
      higherRawDonor373 M z.1 + (M (.some none)).mulVecLin z.2) ∧
    Function.Surjective (fun z : (Fin m → Fin V→ℂ) × (Fin V→ℂ) =>
      higherRawDonor373 M z.1 + (M none).mulVecLin z.2) ∧
    ∀ (i : Fin m) (x : Fin m → Fin V→ℂ) (v : Fin V→ℂ),
      x i=0 → higherRawDonor373 M x + (M (.some none)).mulVecLin v=0 → v=0 := by
  have hDonor : Function.Injective (higherDonorStack371 M).mulVec ↔
      Function.Injective (higherRawDonor373 M) := by
    constructor
    · intro h
      exact h.comp higherFlatDonor373.injective
    · intro h u v eq
      have he := h (show higherRawDonor373 M (higherFlatDonor373.symm u) =
          higherRawDonor373 M (higherFlatDonor373.symm v) by
        change (higherDonorStack371 M).mulVec (higherFlatDonor373 (higherFlatDonor373.symm u)) =
          (higherDonorStack371 M).mulVec (higherFlatDonor373 (higherFlatDonor373.symm v))
        simpa only [LinearEquiv.apply_symm_apply] using eq)
      simpa only [LinearEquiv.apply_symm_apply] using congrArg higherFlatDonor373 he
  have hSurj (j : HigherMarked365 m) : Function.Surjective (higherFromCols371 M j).mulVec ↔
    Function.Surjective (fun z : (Fin m → Fin V→ℂ) × (Fin V→ℂ) =>
      higherRawDonor373 M z.1 + (M j).mulVecLin z.2) := by
    constructor
    · intro h y
      obtain ⟨u,hu⟩ := h y
      let x := higherFlatDonor373.symm (u ∘ Sum.inl)
      let v := u ∘ Sum.inr
      have he : Sum.elim (higherFlatDonor373 x) v=u := by
        funext z
        rw [show higherFlatDonor373 x=u ∘ Sum.inl from LinearEquiv.apply_symm_apply _ _]
        cases z <;> rfl
      exact ⟨(x,v),(higherStack_apply373 M j x v).symm.trans (by rw [he]; exact hu)⟩
    · intro h y
      obtain ⟨⟨x,v⟩,hh⟩ := h y
      exact ⟨Sum.elim (higherFlatDonor373 x) v,(higherStack_apply373 M j x v).trans hh⟩
  constructor
  · intro h
    refine ⟨hDonor.mp h.1,(hSurj _).mp h.2.1,(hSurj _).mp h.2.2.1,fun i x v hx hsum => ?_⟩
    have hh : (higherAugmented371 M i).mulVec (Sum.elim (higherFlatDonor373 x) v) = 0 := by
      rw [higherAugment_apply373,hsum,hx]
      exact funext fun t => by cases t <;> rfl
    have he := h.2.2.2 i (hh.trans (Matrix.mulVec_zero _).symm)
    exact funext fun j => congrFun he (.inr j)
  · rintro ⟨hA,hB,hC,ht⟩
    refine ⟨hDonor.mpr hA,(hSurj _).mpr hB,(hSurj _).mpr hC,fun i => ?_⟩
    change Function.Injective (higherAugmented371 M i).mulVecLin
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    let x := higherFlatDonor373.symm (u ∘ Sum.inl)
    let v := u ∘ Sum.inr
    have he : Sum.elim (higherFlatDonor373 x) v=u := by
      funext z
      rw [show higherFlatDonor373 x=u ∘ Sum.inl from LinearEquiv.apply_symm_apply _ _]
      cases z <;> rfl
    have hz : Sum.elim (higherRawDonor373 M x + (M (.some none)).mulVecLin v) (x i)=0 := by
      rw [←higherAugment_apply373,he]
      exact hu
    have hx : x i=0 := funext fun j => congrFun hz (.inr j)
    have hsum : higherRawDonor373 M x + (M (.some none)).mulVecLin v=0 :=
      funext fun j => congrFun hz (.inl j)
    have hv : v=0 := ht i x v hx hsum
    have hx₀ : x=0 := hA (by simpa only [hv,map_zero,add_zero] using hsum)
    rw [←he,hx₀,hv,map_zero]
    exact funext fun t => by cases t <;> rfl

theorem higherOriginalRaw_eq373 {m d : ℕ} {Q : Type} [Fintype Q]
    (M : HigherMarked365 m → Matrix Q (Fin (d+1)) ℂ) (j : HigherMarked365 m) :
    LinearMap.toMatrix' (higherOriginalCandidate367 (higherRawDonor373 M)
      (M (.some none)).mulVecLin (M none).mulVecLin j)=M j := by
  cases j with
  | none => exact Matrix.toLin'.symm_apply_apply _
  | some i =>
    cases i with
    | none => exact Matrix.toLin'.symm_apply_apply _
    | some i =>
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_toMatrix']
      apply LinearMap.ext
      intro v
      funext q
      change (∑ t : Fin m × Fin (d+1),
        M (.some (.some t.1)) q t.2 * (Pi.single i v : Fin m → Fin (d+1) → ℂ) t.1 t.2) =
        ∑ j, M (.some (.some i)) q j * v j
      rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp

#print axioms higherCandidateRanks_iff373
#print axioms higherOriginalRaw_eq373
end
end RectangularH3.FortyEight.SmallWide
