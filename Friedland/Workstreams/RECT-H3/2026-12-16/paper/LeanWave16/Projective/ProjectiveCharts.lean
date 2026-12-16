import ProjectiveQuota

/-! The omitted coordinates really are subsets of the same ambient
anchor and tail axes. Their complements are not independent domains. -/
namespace RectangularH3.Projective
noncomputable section

variable {α β : Type*}

/-- First the retained coordinates, then the omitted ones. -/
def Retained (g : α ↪ β) := {i : β // i ∉ Set.range g}

instance {α β : Type*} [Fintype β] (g : α ↪ β) : Fintype (Retained g) := by
  classical
  change Fintype {i : β // i ∉ Set.range g}
  infer_instance

def splitChart (g : α ↪ β) : Retained g ⊕ α ≃ β := by
  classical
  exact (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective g g.injective)).trans
    (Equiv.sumComm _ _) |>.trans (Equiv.sumCompl (· ∈ Set.range g))

@[simp] theorem split_right (g : α ↪ β) (i : α) :
    splitChart g (.inr i) = g i := by
  rfl

theorem retained_card [Fintype α] [Fintype β] (g : α ↪ β) :
    Fintype.card (Retained g) = Fintype.card β - Fintype.card α := by
  have h := Fintype.card_congr (splitChart g)
  rw [Fintype.card_sum] at h
  omega

def tagSome (α : Type*) : α ↪ Option α := ⟨some,Option.some_injective α⟩

/-- At a fixed output of dimension r≤d, the numerical (P) cut guarantees
the actual owner/frame realization.  The retained axes are inferred from
cyclic charts; callers don't have to supply arbitrary visits. -/
theorem one_output_gates (K : Type*) [Field K] [Infinite K]
    {n a k d r : ℕ} (p u q : Fin n → ℕ)
    (hk : 2 ≤ k) (hka : k < a) (hr : 1 ≤ r) (hrd : r ≤ d)
    (hp : ∀ j, p j ≤ min (q j) (k-1)) (hu : ∀ j, u j ≤ a-k)
    (hq : ∀ j, q j ≤ d)
    (hwidth : ∀ j, p j+u j+d ≤ a)
    (hcost : ∀ j, p j+u j+(k-q j)*(d-1)+1 ≤ a)
    (hsp : (k-1)^2 ≤ ∑ j,p j) (hsu : (k-1)*d*(a-k) ≤ ∑ j,u j) :
    let H := Fin (k-1)
    let L := Fin (a-k)
    let D := Fin r
    let P := fun j => Fin (p j)
    let B := fun j => Fin (u j)
    let α := fun j => (omitCodes p (by omega) (fun j => (hp j).trans (min_le_right _ _)) j).trans
      (tagSome H)
    let β := fun j => omitCodes u (by omega) hu j
    let A := fun j => Retained (α j)
    let T := fun j => Retained (β j)
    ∃ aa : ∀ j, A j ⊕ P j ≃ Option H,
    ∃ tt : ∀ j, T j ⊕ B j ≃ L,
    ∃ F : Matrix D (Option H ⊕ L) K, ∃ w : Fin n → H → K,
    ∃ x : ∀ j, Fin (a-q j-u j) ⊕ B j → Expanded (A j) (P j) (T j) (B j) → K,
      FullEval w ∧ (∀ j, Function.Surjective (Matrix.of (x j)).mulVec) ∧
      NoList (fun j => Matrix.of fun d z => F d (Equiv.sumCongr (aa j) (tt j) z)) x aa tt w := by
  dsimp only
  let H := Fin (k-1)
  let L := Fin (a-k)
  let D := Fin r
  let P j := Fin (p j)
  let B j := Fin (u j)
  let U j := Fin (a-q j-u j)
  let alpha (j : Fin n) : P j ↪ H :=
    omitCodes p (by omega) (fun j => (hp j).trans (min_le_right _ _)) j
  let beta (j : Fin n) : B j ↪ L := omitCodes u (by omega) hu j
  let A j := Retained ((alpha j).trans (tagSome H))
  let T j := Retained (beta j)
  let aa (j : Fin n) : A j ⊕ P j ≃ Option H := splitChart _
  let tt (j : Fin n) : T j ⊕ B j ≃ L := splitChart _
  have hsa : (k-1)*(k-1) ≤ ∑ j,p j := by simpa only [pow_two] using hsp
  have hst : (a-k)*(r*(k-1)) ≤ ∑ j,u j := by
    calc
      _ = (k-1)*r*(a-k) := by ac_rfl
      _ ≤ (k-1)*d*(a-k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrd)
      _ ≤ _ := hsu
  obtain ⟨ea,he⟩ := cyclic_visits p (by omega) (fun j => (hp j).trans (min_le_right _ _)) hsa
  obtain ⟨e,ht⟩ := cyclic_visits u (by omega) hu hst
  let et (l : L) : D × H ↪ Fin n := finProdFinEquiv.toEmbedding.trans (e l)
  have gha (h : H) (i : H) : ∃ p' : P (ea h i), aa (ea h i) (.inr p') = some h := by
    obtain ⟨t,h'⟩ := he h i
    refine ⟨t,?_⟩
    rw [show aa (ea h i) (.inr t) = some (alpha (ea h i) t) from rfl]
    exact congrArg some h'
  have ght (l : L) (d : D) (i : H) : ∃ b : B (et l (d,i)), tt (et l (d,i)) (.inr b) = l := by
    obtain ⟨t,h'⟩ := ht l (finProdFinEquiv (d,i))
    exact ⟨t,h'⟩
  have hA (j) : Fintype.card (A j) = k-p j := by
    dsimp [A]
    rw [retained_card]
    simp only [H,P,Fintype.card_option,Fintype.card_fin]
    omega
  have hT (j) : Fintype.card (T j) = a-k-u j := by
    dsimp [T]
    rw [retained_card]
    simp only [L,B,Fintype.card_fin]
  have hloc (j : Fin n) := local_arithmetic ((hp j).trans (by omega))
    ((hp j).trans (min_le_left _ _)) (by have := hu j; omega) (hq j)
    hr hrd (hwidth j) (hcost j)
  obtain ⟨F,w,x,hF,hrank,hn⟩ := shared_record K U aa tt ea et gha ght
    (by simpa only [D,Fintype.card_fin] using hr)
    (fun j => by simpa only [D,Fintype.card_fin,hA,hT] using (hloc j).1)
    (fun j => by simpa only [U,Fintype.card_fin,hA,hT] using (hloc j).2.1)
    (fun j => by simpa only [D,U,Fintype.card_fin,hA,hT] using (hloc j).2.2)
  exact ⟨aa,tt,F,w,x,hF,hrank,hn⟩

#print axioms one_output_gates
end
end RectangularH3.Projective
