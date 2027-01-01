import DuetU2.Local72

/-!
# 連立系 (72) の一般形

区間を `j = 0, …, S` とし、各区間の未知ベクトル `Z_j ∈ ℂ^ι` に対して
* `A_0 Z_0 = 0`（初期の入力は零）
* `A_i Z_j = 0`（`1 ≤ i ≤ b_j`）
* `A_0 Z_{j+1} = Out_j Z_j`（つなぎ）
* `Out_S Z_S = 0`（末端）
を課す。論文の (72) は `A_i = N D₀^i`、`Out_j = N T D₀^{b_j}`。係数行の集合 `rows72` を内積で
消す空間として解空間 `Sol72` を定める（`Annihilator`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

variable {ι : Type*} [Fintype ι] {S : ℕ}

/-- 区間 `j` に置いた行。 -/
def blk (j : Fin (S + 1)) (r : ι → ℂ) : Fin (S + 1) × ι → ℂ :=
  fun x => if x.1 = j then r x.2 else 0


theorem dot_blk (Z : Fin (S + 1) × ι → ℂ) (j : Fin (S + 1)) (r : ι → ℂ) :
    Z ⬝ᵥ blk j r = ∑ a, Z (j, a) * r a := by
  rw [dotProduct, Fintype.sum_prod_type, sum_eq_single j]
  · simp [blk]
  · intro j' _ hj; simp [blk, hj]
  · simp

variable (S)

/-- 連立系 (72) の係数行。 -/
noncomputable def rows72 {v : ℕ} (A : ℕ → Fin v → ι → ℂ) (Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ) :
    Set (Fin (S + 1) × ι → ℂ) :=
  {r | ∃ c, r = blk 0 (A 0 c)} ∪
  {r | ∃ (j : Fin (S + 1)) (i : ℕ) (c : Fin v), 1 ≤ i ∧ i ≤ b j ∧ r = blk j (A i c)} ∪
  {r | ∃ (j : Fin S) (c : Fin v),
    r = blk j.succ (A 0 c) - blk (Fin.castSucc j) (Out j c)} ∪
  {r | ∃ c, r = blk (Fin.last S) (Out S c)}

/-- 解空間。 -/
noncomputable def Sol72 {v : ℕ} (A : ℕ → Fin v → ι → ℂ) (Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ) :
    Submodule ℂ (Fin (S + 1) × ι → ℂ) := ann (rows72 S A Out b)

variable {S}

section Mem

variable {v : ℕ} {A : ℕ → Fin v → ι → ℂ} {Out : ℕ → Fin v → ι → ℂ} {b : ℕ → ℕ}
  {Z : Fin (S + 1) × ι → ℂ}

theorem sol72_init (hZ : Z ∈ Sol72 S A Out b) (c : Fin v) : ∑ a, Z (0, a) * A 0 c a = 0 := by
  rw [← dot_blk]; exact hZ _ (Or.inl (Or.inl (Or.inl ⟨c, rfl⟩)))

theorem sol72_mid (hZ : Z ∈ Sol72 S A Out b) (j : Fin (S + 1)) (i : ℕ) (hi1 : 1 ≤ i)
    (hib : i ≤ b j) (c : Fin v) : ∑ a, Z (j, a) * A i c a = 0 := by
  rw [← dot_blk]; exact hZ _ (Or.inl (Or.inl (Or.inr ⟨j, i, c, hi1, hib, rfl⟩)))

theorem sol72_link (hZ : Z ∈ Sol72 S A Out b) (j : Fin S) (c : Fin v) :
    ∑ a, Z (j.succ, a) * A 0 c a = ∑ a, Z (Fin.castSucc j, a) * Out j c a := by
  have := hZ _ (Or.inl (Or.inr ⟨j, c, rfl⟩))
  rw [dotProduct_sub, dot_blk, dot_blk, sub_eq_zero] at this
  exact this

theorem sol72_last (hZ : Z ∈ Sol72 S A Out b) (c : Fin v) :
    ∑ a, Z (Fin.last S, a) * Out S c a = 0 := by
  rw [← dot_blk]; exact hZ _ (Or.inr ⟨c, rfl⟩)

end Mem

end RectangularH3.DuetU2
