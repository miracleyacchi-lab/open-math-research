import CenteredLiteralTokenExpand
import CenteredStrideTwoTokens

open scoped BigOperators
namespace RectangularH3.Centered

/-- The same deterministic coordinates are used for the mass calculation and the run certificate. -/
def fixedTokenPick {k n T : ℕ} (hkn : k ≤ n) (hT : T ≤ k*(n-k))
    (i : Fin k) : Fin n :=
  ⟨i.val+T/k+(if k-T%k ≤ i.val then 1 else 0), by
  let q := T/k
  let r := T%k
  by_cases hz : k = 0
  · subst k
    exact Fin.elim0 i
  have hk : 0 < k := Nat.pos_of_ne_zero hz
  have hr : r<k := Nat.mod_lt _ hk
  have hqr : k*q+r=T := Nat.div_add_mod T k
  have hq : q≤n-k := by
    apply Nat.le_of_mul_le_mul_left _ hk
    omega
  have hstrong (h : 0<r) : q<n-k := by
    by_contra! hg
    have hm := Nat.mul_le_mul_left k hg
    omega
  let ε (i : Fin k) : ℕ := if k-r≤i.val then 1 else 0
  change i.val+q+ε i < n
  unfold ε
  split
  · have hh : 0<r := by have := i.isLt; omega
    have h := hstrong hh
    have := i.isLt
    omega
  · have := i.isLt
    omega⟩

@[simp] theorem fixedTokenPick_val {k n T : ℕ} (hkn : k ≤ n) (hT : T ≤ k*(n-k))
    (i : Fin k) :
    (fixedTokenPick hkn hT i).val = i.val+T/k+(if k-T%k ≤ i.val then 1 else 0) := rfl

theorem fixedTokenPick_spec {k n T : ℕ} (hkn : k≤n) (hT : T≤k*(n-k)) :
    StrictMono (fixedTokenPick hkn hT) ∧
      (∑ i, (fixedTokenPick hkn hT i).val) = (∑ i : Fin k, i.val) + T := by
  by_cases hz : k=0
  · subst k
    have hd : T=0 := by simpa using hT
    simp only [hd, Nat.add_zero]
    constructor
    · intro i; exact Fin.elim0 i
    · simp
  have hk : 0<k := Nat.pos_of_ne_zero hz
  let q := T/k
  let r := T%k
  have hr : r<k := Nat.mod_lt _ hk
  have hqr : k*q+r=T := Nat.div_add_mod T k
  let ε (i : Fin k) : ℕ := if k-r≤i.val then 1 else 0
  have hm : Monotone ε := by
    intro i j hi
    have hij : i.val≤j.val := hi
    unfold ε
    split_ifs <;> omega
  have hstrict : StrictMono (fixedTokenPick hkn hT) := by
    intro i j h
    have hij : i.val<j.val := h
    have hmij := hm h.le
    change (fixedTokenPick hkn hT i).val < (fixedTokenPick hkn hT j).val
    simp only [fixedTokenPick_val]
    change i.val+q+ε i < j.val+q+ε j
    omega
  have hflag : ∑ i : Fin k, ε i = r := by
    by_cases hz : r=0
    · have hh (i : Fin k) : ε i = 0 := by simp [ε,hz,Nat.not_le.mpr i.isLt]
      simp [hh,hz]
    · let m : Fin k := ⟨k-r,by omega⟩
      have hF : Finset.univ.filter (fun i : Fin k => k-r ≤ i.val) = Finset.Ici m := by
        ext i
        simp [m,Fin.le_def]
      change (∑ i : Fin k, if k-r ≤ i.val then 1 else 0) = r
      rw [Finset.sum_ite, hF]
      simp [Fin.card_Ici,m,Nat.sub_sub_self hr.le]
  refine ⟨hstrict,?_⟩
  simp only [fixedTokenPick_val]
  change (∑ i : Fin k, (i.val+q+ε i)) = _
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hflag]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Nat.add_assoc]
  change (∑ i : Fin k, i.val) + (k*q+r) = _
  rw [hqr]


theorem fixedTokenBlocks_read {N f k n T j : ℕ} (hkn : k ≤ n)
    (hT : T ≤ k*(n-k)) (forcedBit : Bool) :
    (expandBits (literalTokenBlocks N f (T/k) k (T%k) forcedBit))[j]? = some true ↔
      (forcedBit = true ∧ j < f) ∨
      ∃ i : Fin k, j = f+(fixedTokenPick hkn hT i).val := by
  have hr : T%k ≤ k := by
    by_cases hz : k = 0
    · subst k
      have hd : T = 0 := by simpa using hT
      simp [hd]
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)).le
  rw [literalTokenBlocks_read hr]
  simp only [fixedTokenPick_val, Nat.add_assoc]

#print axioms fixedTokenPick_spec
#print axioms fixedTokenBlocks_read
end RectangularH3.Centered

namespace RectangularH3.Centered
theorem fixedTokenPick_weight {k n T : ℕ} (hkn : k ≤ n) (hT : T ≤ k*(n-k))
    (b : ℤ) :
    (∑ i, (b-2*((fixedTokenPick hkn hT i).val : ℤ))) =
      (k : ℤ)*b - 2*(((∑ i : Fin k, i.val)+T : ℕ) : ℤ) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h := (fixedTokenPick_spec hkn hT).2
  have hh : (∑ i, ((fixedTokenPick hkn hT i).val : ℤ)) =
      (((∑ i : Fin k, i.val)+T : ℕ) : ℤ) := by exact_mod_cast h
  rw [hh]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem fixedTokenPick_pair_weight {k₁ k₂ n₁ n₂ D : ℕ}
    (h₁ : k₁ ≤ n₁) (h₂ : k₂ ≤ n₂)
    (hD : D ≤ k₁*(n₁-k₁)+k₂*(n₂-k₂)) (b₁ b₂ : ℤ) :
    let DL := min D (k₁*(n₁-k₁))
    let DR := D-DL
    let p := fixedTokenPick h₁ (min_le_right D (k₁*(n₁-k₁)))
    let q := fixedTokenPick h₂ (show DR ≤ k₂*(n₂-k₂) by dsimp [DR, DL]; omega)
    (∑ i, (b₁-2*((p i).val : ℤ))) + (∑ j, (b₂-2*((q j).val : ℤ))) =
      (k₁ : ℤ)*b₁ + (k₂ : ℤ)*b₂ -
        2*(((∑ i : Fin k₁, i.val)+(∑ j : Fin k₂, j.val)+D : ℕ) : ℤ) := by
  dsimp only
  rw [fixedTokenPick_weight, fixedTokenPick_weight]
  have hd : min D (k₁*(n₁-k₁))+(D-min D (k₁*(n₁-k₁)))=D :=
    Nat.add_sub_of_le (min_le_left _ _)
  -- Reassociate without unfolding any coordinates.
  simp only [Nat.cast_add]
  have hCast := congrArg (fun x : ℕ => (x : ℤ)) hd
  push_cast at hCast
  omega

#print axioms fixedTokenPick_pair_weight
end RectangularH3.Centered
