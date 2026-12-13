import Mathlib

/-! Algebraic core of a universal width-two ordered cross witness.
The cyclic permutation and its coloring are deliberately parameters here.
Candidate, not compiled or claimed accepted. -/
namespace ResearchVerification.Friedland.SquareH2.UniversalTwoHeadCross

theorem cross_kernel_zero {I K : Type*} [Field K]
    (σ : I ≃ I) (s : I → K) (hs : ∀ i, s i ≠ s (σ i))
    (F : I → Fin 2 → Fin 2 → K)
    (hY : ∀ i v, F i 0 v + s i * F i 1 v = 0)
    (hZ : ∀ i u, F i u 0 + s i * F i u 1 +
      (F (σ i) u 0 + s i * F (σ i) u 1) = 0) :
    F = 0 := by
  have h0 (i : I) (v : Fin 2) : F i 0 v = -(s i * F i 1 v) := by
    linear_combination hY i v
  let P (i : I) (t : K) := F i 1 0 + t * F i 1 1
  have hpair (i : I) : P i (s i) = 0 ∧ P (σ i) (s i) = 0 := by
    have H1 : P i (s i) + P (σ i) (s i) = 0 := hZ i 1
    have H0 := hZ i 0
    rw [h0 i 0, h0 i 1, h0 (σ i) 0, h0 (σ i) 1] at H0
    have H2 : (s (σ i) - s i) * P i (s i) = 0 := by
      dsimp [P] at H1 ⊢
      linear_combination H0 + s (σ i) * H1
    have HP := (mul_eq_zero.mp H2).resolve_left (sub_ne_zero.mpr (hs i).symm)
    have H3 := hZ i 1
    change P i (s i) + P (σ i) (s i) = 0 at H3
    rw [HP, zero_add] at H3
    exact ⟨HP,H3⟩
  have hz1 (i : I) : F i 1 1 = 0 := by
    let j := σ.symm i
    have hj : σ j = i := σ.apply_symm_apply i
    have H1 := (hpair i).1
    have H2 := (hpair j).2
    rw [hj] at H2
    have hne' := hs j
    rw [hj] at hne'
    have hne : s i - s j ≠ 0 := sub_ne_zero.mpr hne'.symm
    have hmul : (s i - s j) * F i 1 1 = 0 := by
      dsimp [P] at H1 H2
      linear_combination H1 - H2
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hz0 (i : I) : F i 1 0 = 0 := by
    have H := (hpair i).1
    dsimp [P] at H
    simpa only [hz1 i, mul_zero, add_zero] using H
  funext i u v
  fin_cases u <;> fin_cases v
  · change F i 0 0 = 0
    rw [h0 i 0, hz0 i, mul_zero, neg_zero]
  · change F i 0 1 = 0
    rw [h0 i 1, hz1 i, mul_zero, neg_zero]
  · exact hz0 i
  · exact hz1 i

#print axioms cross_kernel_zero


/-- Explicit cyclic permutation on every finite index set of size n+2. -/
def nextIndex (n : ℕ) (i : Fin (n+2)) : Fin (n+2) :=
  if h : i.val+1<n+2 then ⟨i.val+1,h⟩ else 0

def prevIndex (n : ℕ) (i : Fin (n+2)) : Fin (n+2) :=
  if i.val=0 then ⟨n+1,by omega⟩ else ⟨i.val-1,by omega⟩

def cycle (n : ℕ) : Fin (n+2) ≃ Fin (n+2) where
  toFun := nextIndex n
  invFun := prevIndex n
  left_inv := by
    intro i
    apply Fin.ext
    unfold nextIndex prevIndex
    split <;> rename_i hi
    · change (if i.val+1=0 then n+1 else i.val+1-1)=i.val
      rw [if_neg (by omega : i.val+1≠0)]
      simp
    · simp only [Fin.val_zero,if_true,Fin.val_mk]
      omega
  right_inv := by
    intro i
    apply Fin.ext
    unfold prevIndex nextIndex
    split <;> rename_i hi
    · change (if h : n+1+1<n+2 then (⟨n+1+1,h⟩ : Fin (n+2)) else 0).val = i.val
      rw [dif_neg (by omega : ¬n+1+1<n+2)]
      simp [hi]
    · change (if h : i.val-1+1<n+2 then (⟨i.val-1+1,h⟩ : Fin (n+2)) else 0).val = i.val
      rw [dif_pos (by omega : i.val-1+1<n+2)]
      change i.val-1+1=i.val
      omega

theorem cycle_ne (n : ℕ) (i : Fin (n+2)) : i≠cycle n i := by
  intro h
  have H := congrArg Fin.val h
  change i.val=(nextIndex n i).val at H
  unfold nextIndex at H
  split at H
  · change i.val=i.val+1 at H
    omega
  · change i.val=0 at H
    omega

/-- The scalar coloring needed for all complex two-head blocks,
with no finite check or size-dependent certificate. -/
theorem complex_cycle_kernel (n : ℕ) (F : Fin (n+2) → Fin 2 → Fin 2 → ℂ)
    (hY : ∀ i v, F i 0 v + (i.val:ℂ) * F i 1 v = 0)
    (hZ : ∀ i u, F i u 0 + (i.val:ℂ) * F i u 1 +
      (F (cycle n i) u 0 + (i.val:ℂ) * F (cycle n i) u 1) = 0) :
    F = 0 := by
  apply cross_kernel_zero (cycle n) (fun i => (i.val:ℂ)) _ F hY hZ
  intro i h
  apply cycle_ne n i
  apply Fin.ext
  exact Nat.cast_injective h

#print axioms complex_cycle_kernel

end ResearchVerification.Friedland.SquareH2.UniversalTwoHeadCross
