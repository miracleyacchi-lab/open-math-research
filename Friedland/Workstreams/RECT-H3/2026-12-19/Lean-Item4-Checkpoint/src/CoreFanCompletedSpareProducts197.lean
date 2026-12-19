import CoreFanSpareBasisProduct197

/-! Assemble every spare-row basis product from genuine first factors.
On a private slot use e_spare - lambda e_core; on the chosen completion
use e_spare. The complementary case uses the imposed zero value. -/
namespace RectangularH3.FortyEight.SmallWide
open Module

variable {K P S V Z Q : Type*} [Field K] [DecidableEq P] [DecidableEq S]
  [Fintype P] [Fintype S] [AddCommGroup Q] [Module K Q]
  {J : S → Type*} [∀ s, Fintype (J s)] {I : S → Type*}

noncomputable def spareFirst197 (e : (s : S) → I s ↪ J s)
    (i : (s : S) → I s → P) (lam : K) (s : S) (j : J s) : P ⊕ S → K := by
  classical
  exact if h : j ∈ Set.range (e s)
    then Pi.single (.inr s) 1-lam • Pi.single (.inl (i s (Classical.choose h))) 1
    else Pi.single (.inr s) 1

omit [Fintype P] [Fintype S] [∀ s, Fintype (J s)] in
theorem spareFirst_project197 (e : (s : S) → I s ↪ J s)
    (i : (s : S) → I s → P) (lam : K) (s : S) (j : J s) (t : S) :
    spareFirst197 e i lam s j (.inr t) = if t=s then 1 else 0 := by
  classical
  by_cases h : j ∈ Set.range (e s)
  · simp [spareFirst197,h,Pi.single_apply]
  · simp [spareFirst197,h,Pi.single_apply]

theorem coreFan_spare_completed197
    (L : ((P ⊕ S) × V → K) →ₗ[K] Q)
    (Fc : P → (Z → K) →ₗ[K] Q) (Fs : S → (Z → K) →ₗ[K] Q)
    (e : (s : S) → I s ↪ J s) (i : (s : S) → I s → P) (lam : K)
    (B : (s : S) → Basis (J s) K (Z → K))
    (hit : ∀ s q, Fs s (B s (e s q))=lam • Fc (i s q) (B s (e s q)))
    (hz : ∀ s j, j ∉ Set.range (e s) → Fs s (B s j)=0) :
    let owner : S ↪ P ⊕ S := ⟨Sum.inr,Sum.inr_injective⟩
    let v := spareProduct197 (V:=V) owner (spareFirst197 e i lam) B
    LinearIndependent K v ∧ ∀ j, v j ∈ LinearMap.ker (fullCoreMap196 L (Sum.elim Fc Fs)) := by
  classical
  dsimp only
  refine ⟨spareProduct_independent197 _ _ _ (spareFirst_project197 e i lam),?_⟩
  rintro ⟨s,j⟩
  by_cases hj : j ∈ Set.range (e s)
  · have he := Classical.choose_spec hj
    have hp := hit s (Classical.choose hj)
    rw [he] at hp
    simp only [spareProduct197,spareFirst197,dif_pos hj]
    exact fullCoreMap_spare_product196 L (Sum.elim Fc Fs) (.inl (i s (Classical.choose hj))) (.inr s) lam _ hp
  · simp only [spareProduct197,spareFirst197,dif_neg hj]
    change fullCoreMap196 L (Sum.elim Fc Fs) (scalarCoreProduct196 _ _ _) = 0
    rw [fullCoreMap_apply196]
    have h0 : productVector196 (Pi.single (.inr s : P ⊕ S) (1:K)) (0 : V → K) = 0 := by
      ext x
      simp [productVector196]
    rw [h0,map_zero,zero_add,Finset.sum_eq_single (.inr s)]
    · simpa using hz s j hj
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp

#print axioms coreFan_spare_completed197
end RectangularH3.FortyEight.SmallWide
