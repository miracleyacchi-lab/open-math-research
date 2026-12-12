import ResearchVerification.Friedland.RectH2.LinearRado

/-! RECT-H2, 206ad431 §3.2 and canonical paper §5:
the support-intersection dimension argument used before linear Rado.
The rank symmetry is an explicit premise; its realization by the
generic right chart is a separate geometric proof obligation. -/
namespace ResearchVerification.Friedland.RectH2.SupportDimension

open Module
variable {I E W : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup W] [Module ℂ W]

/-- The original support subspace, on the residual kernel E itself.
Outside the specified labels all column evaluations must vanish. -/
def supported (C : I → E →ₗ[ℂ] W) (s : Finset I) : Submodule ℂ E where
  carrier := {v | ∀ i, i ∉ s → C i v=0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw i hi
    rw [map_add,hv i hi,hw i hi,add_zero]
  smul_mem' := by
    intro a v hv i hi
    rw [map_smul,hv i hi,smul_zero]

theorem supported_mono (C : I → E →ₗ[ℂ] W) {s t : Finset I}
    (h : s ⊆ t) : supported C s ≤ supported C t := by
  intro v hv i hi
  exact hv i (fun hs => hi (h hs))

theorem supported_inter [DecidableEq I] (C : I → E →ₗ[ℂ] W)
    (s t : Finset I) :
    supported C (s ∩ t) = supported C s ⊓ supported C t := by
  ext v
  change (∀ i, i ∉ s ∩ t → C i v=0) ↔
    (∀ i, i ∉ s → C i v=0) ∧ (∀ i, i ∉ t → C i v=0)
  constructor
  · intro h
    exact ⟨fun i hi => h i (fun H => hi (Finset.mem_inter.mp H).1),
      fun i hi => h i (fun H => hi (Finset.mem_inter.mp H).2)⟩
  · rintro ⟨hs,ht⟩ i hi
    by_cases h : i ∈ s
    · exact ht i (fun h' => hi (Finset.mem_inter.mpr ⟨h,h'⟩))
    · exact hs i h

theorem supported_sup_le [DecidableEq I] (C : I → E →ₗ[ℂ] W)
    (s t : Finset I) :
    supported C s ⊔ supported C t ≤ supported C (s ∪ t) := by
  apply sup_le
  · exact supported_mono C Finset.subset_union_left
  · exact supported_mono C Finset.subset_union_right

theorem supported_empty (C : I → E →ₗ[ℂ] W)
    (h : ∀ v : E, (∀ i, C i v=0) → v=0) :
    supported C ∅ = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  have hz : v=0 := h v (fun i => hv i (by simp))
  rw [hz]
  exact Submodule.zero_mem _

theorem supported_univ [Fintype I] (C : I → E →ₗ[ℂ] W) :
    supported C Finset.univ = ⊤ := by
  apply top_unique
  intro v _ i hi
  exact (hi (Finset.mem_univ i)).elim

/-- The precise supermodularity inequality for the actual support
intersections. No independence of different columns is assumed. -/
theorem supermodular [DecidableEq I] [FiniteDimensional ℂ E]
    (C : I → E →ₗ[ℂ] W) (s t : Finset I) :
    finrank ℂ (supported C s)+finrank ℂ (supported C t) ≤
      finrank ℂ (supported C (s ∪ t))+finrank ℂ (supported C (s ∩ t)) := by
  have H := Submodule.finrank_sup_add_finrank_inf_eq
    (supported C s) (supported C t)
  rw [← supported_inter] at H
  have H' := Submodule.finrank_mono (supported_sup_le C s t)
  omega

/-- The cardinality-symmetric support dimensions are discretely convex.
Pick two different labels outside a set of size k. -/
theorem convex_of_symmetry [DecidableEq I] [Fintype I]
    [FiniteDimensional ℂ E]
    (C : I → E →ₗ[ℂ] W) (f : ℕ → ℕ)
    (hsym : ∀ s : Finset I, finrank ℂ (supported C s)=f s.card)
    (k : ℕ) (hk : k+2 ≤ Fintype.card I) :
    2*f (k+1) ≤ f (k+2)+f k := by
  obtain ⟨s,_,hsc⟩ := Finset.exists_subset_card_eq
    (s:=(Finset.univ : Finset I)) (n:=k) (by simpa using (show k ≤ Fintype.card I by omega))
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s:=s) (t:=(Finset.univ : Finset I)) (by simp [hsc]; omega)
  let a := insert i s
  have ha : a.card=k+1 := by rw [show a=insert i s from rfl,Finset.card_insert_of_notMem hi,hsc]
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s:=a) (t:=(Finset.univ : Finset I)) (by simp [ha]; omega)
  have hji : j≠i := by
    intro h
    apply hj
    simp [a,h]
  have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
  let b := insert j s
  have hb : b.card=k+1 := by rw [show b=insert j s from rfl,Finset.card_insert_of_notMem hjs,hsc]
  have hI : a ∩ b=s := by
    ext v
    simp only [a,b,Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨hv₁,hv₂⟩
      rcases hv₁ with h|h
      · rcases hv₂ with h'|h'
        · exact (hji (h'.symm.trans h)).elim
        · exact h'
      · exact h
    · intro h
      exact ⟨Or.inr h,Or.inr h⟩
  have hU : a ∪ b=insert j a := by
    ext v
    simp only [a,b,Finset.mem_union,Finset.mem_insert]
    tauto
  have hUc : (a ∪ b).card=k+2 := by
    rw [hU,Finset.card_insert_of_notMem hj,ha]
  have hIc : (a ∩ b).card=k := by rw [hI,hsc]
  have H := supermodular C a b
  rw [hsym a,hsym b,hsym (a ∪ b),hsym (a ∩ b),ha,hb,hUc,hIc] at H
  omega

/-- A convex integer sequence starting at zero and ending at or below
the diagonal cannot cross above the diagonal in between. This is the
only consequence of the convex chord bound needed for the Hall step. -/
theorem convex_diagonal_bound (p : ℕ) (f : ℕ → ℕ)
    (h0 : f 0=0) (hp : f p≤p)
    (hc : ∀ k, k+2≤p → 2*f (k+1)≤f (k+2)+f k)
    (k : ℕ) (hk : k≤p) : f k≤k := by
  have jump : ∀ j, j+1 ≤ p → j+1 < f (j+1) → f j+2 ≤ f (j+1) := by
    intro j
    induction j with
    | zero =>
      intro _ hj
      omega
    | succ j ih =>
      simp only [Nat.succ_eq_add_one]
      intro hj hj'
      have H := hc j (by omega)
      change 2*f (j+1) ≤ f (j+1+1)+f j at H
      by_cases ht : j+1 < f (j+1)
      · have H' := ih (by omega) ht
        omega
      · omega
  have next : ∀ j, j+1 ≤ p → j < f j → j+1 < f (j+1) := by
    intro j
    cases j with
    | zero =>
      intro _ hj
      omega
    | succ j =>
      simp only [Nat.succ_eq_add_one]
      intro hj hj'
      have H := jump j (by omega) hj'
      have H' := hc j (by omega)
      change 2*f (j+1) ≤ f (j+1+1)+f j at H'
      omega
  by_contra! h
  have prop : ∀ d, k+d ≤ p → k+d < f (k+d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using h
    | succ d ih =>
      simp only [Nat.succ_eq_add_one,← Nat.add_assoc]
      intro hd
      exact next (k+d) hd (ih (by omega))
  have H := prop (p-k) (by omega)
  rw [show k+(p-k)=p by omega] at H
  omega

/-- The exact support bound used to form the Hall inequalities.
The genuine evaluations are jointly injective, and the residual
kernel dimension is at most the number of available labels. -/
theorem support_card_bound [DecidableEq I] [Fintype I]
    [FiniteDimensional ℂ E]
    (C : I → E →ₗ[ℂ] W) (f : ℕ → ℕ)
    (hinj : ∀ v : E, (∀ i, C i v=0) → v=0)
    (hdim : finrank ℂ E≤Fintype.card I)
    (hsym : ∀ s : Finset I, finrank ℂ (supported C s)=f s.card)
    (s : Finset I) : finrank ℂ (supported C s) ≤ s.card := by
  have h0 := hsym ∅
  rw [supported_empty C hinj,finrank_bot,Finset.card_empty] at h0
  have hp := hsym Finset.univ
  rw [supported_univ,finrank_top,Finset.card_univ] at hp
  have hc := convex_of_symmetry C f hsym
  have hp' : f (Fintype.card I) ≤ Fintype.card I := by
    rw [← hp]
    exact hdim
  rw [hsym s]
  exact convex_diagonal_bound (Fintype.card I) f h0.symm
    hp' hc s.card (Finset.card_le_univ s)

#print axioms supermodular
#print axioms convex_of_symmetry
#print axioms convex_diagonal_bound
#print axioms support_card_bound
end ResearchVerification.Friedland.RectH2.SupportDimension
