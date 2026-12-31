import DuetU2.Sys72
import DuetU2.SpanLimit

/-!
# 連立系 (72)：倍率の変換と η の半連続性（第8.41節）

* `mem_sol72_iff`：解の条件の書き下し。
* `finrank_sol72_smul`：出力を `ε ≠ 0` 倍しても解空間の次元は同じ（`Z_j ↦ ε^j Z_j`、論文の `Z_j = η^{1-j} Z̃_j`）。
* `finrank_sol72_semicont`：出力の行が `η` の多項式なら、有限個を除く `η` で解空間の次元は `η = 0` 以下。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix Polynomial

variable {ι : Type*} [Fintype ι] {S v : ℕ}

theorem mem_sol72_iff (A : ℕ → Fin v → ι → ℂ) (Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ)
    (Z : Fin (S + 1) × ι → ℂ) :
    Z ∈ Sol72 S A Out b ↔
      (∀ c, ∑ a, Z (0, a) * A 0 c a = 0) ∧
      (∀ (j : Fin (S + 1)) (i : ℕ) c, 1 ≤ i → i ≤ b j → ∑ a, Z (j, a) * A i c a = 0) ∧
      (∀ (j : Fin S) c, ∑ a, Z (j.succ, a) * A 0 c a = ∑ a, Z (Fin.castSucc j, a) * Out j c a) ∧
      (∀ c, ∑ a, Z (Fin.last S, a) * Out S c a = 0) := by
  constructor
  · intro hZ
    exact ⟨sol72_init hZ, fun j i c h1 h2 => sol72_mid hZ j i h1 h2 c, sol72_link hZ, sol72_last hZ⟩
  · rintro ⟨h0, h1, h2, h3⟩ r hr
    rcases hr with ((⟨c, rfl⟩ | ⟨j, i, c, hi1, hi2, rfl⟩) | ⟨j, c, rfl⟩) | ⟨c, rfl⟩
    · rw [dot_blk]; exact h0 c
    · rw [dot_blk]; exact h1 j i c hi1 hi2
    · rw [dotProduct_sub, dot_blk, dot_blk, sub_eq_zero]; exact h2 j c
    · rw [dot_blk]; exact h3 c

/-- 出力を `ε` 倍した系との同型。 -/
theorem finrank_sol72_smul (A : ℕ → Fin v → ι → ℂ) (Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ)
    (ε : ℂ) (hε : ε ≠ 0) :
    finrank ℂ (Sol72 S A (fun j t a => ε * Out j t a) b) = finrank ℂ (Sol72 S A Out b) := by
  let Φ : (Fin (S + 1) × ι → ℂ) ≃ₗ[ℂ] (Fin (S + 1) × ι → ℂ) :=
    { toFun := fun Z x => ε ^ (x.1 : ℕ) * Z x
      invFun := fun Z x => (ε ^ (x.1 : ℕ))⁻¹ * Z x
      map_add' := fun _ _ => by funext x; simp [mul_add]
      map_smul' := fun _ _ => by funext x; simp; ring
      left_inv := fun Z => by funext x; simp [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hε)]
      right_inv := fun Z => by funext x; simp [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hε)] }
  have hmap : (Sol72 S A Out b).map Φ.toLinearMap = Sol72 S A (fun j t a => ε * Out j t a) b := by
    ext W
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      rw [mem_sol72_iff]
      obtain ⟨h0, h1, h2, h3⟩ := (mem_sol72_iff A Out b Z).mp hZ
      refine ⟨fun c => ?_, fun j i c hi1 hi2 => ?_, fun j c => ?_, fun c => ?_⟩
      · simp only [LinearEquiv.coe_coe]
        show ∑ a, ε ^ ((0 : Fin (S + 1)) : ℕ) * Z (0, a) * A 0 c a = 0
        simp [h0 c]
      · show ∑ a, ε ^ (j : ℕ) * Z (j, a) * A i c a = 0
        simp only [mul_assoc]; rw [← mul_sum, h1 j i c hi1 hi2, mul_zero]
      · show ∑ a, ε ^ ((j.succ : Fin (S + 1)) : ℕ) * Z (j.succ, a) * A 0 c a =
          ∑ a, ε ^ ((Fin.castSucc j : Fin (S + 1)) : ℕ) * Z (Fin.castSucc j, a) * (ε * Out j c a)
        simp only [Fin.val_succ, Fin.val_castSucc, mul_assoc]
        rw [← mul_sum, h2 j c, mul_sum]
        refine sum_congr rfl (fun a _ => by ring)
      · show ∑ a, ε ^ ((Fin.last S : Fin (S + 1)) : ℕ) * Z (Fin.last S, a) * (ε * Out S c a) = 0
        have : ∀ a, ε ^ ((Fin.last S : Fin (S + 1)) : ℕ) * Z (Fin.last S, a) * (ε * Out S c a) =
            (ε ^ (S : ℕ) * ε) * (Z (Fin.last S, a) * Out S c a) := fun a => by simp; ring
        simp only [this]; rw [← mul_sum, h3 c, mul_zero]
    · intro hW
      refine ⟨Φ.symm W, ?_, by simp⟩
      show Φ.symm W ∈ Sol72 S A Out b
      rw [mem_sol72_iff] at hW ⊢
      obtain ⟨h0, h1, h2, h3⟩ := hW
      refine ⟨fun c => ?_, fun j i c hi1 hi2 => ?_, fun j c => ?_, fun c => ?_⟩
      · show ∑ a, (ε ^ ((0 : Fin (S + 1)) : ℕ))⁻¹ * W (0, a) * A 0 c a = 0
        simp [h0 c]
      · show ∑ a, (ε ^ (j : ℕ))⁻¹ * W (j, a) * A i c a = 0
        simp only [mul_assoc]; rw [← mul_sum, h1 j i c hi1 hi2, mul_zero]
      · show ∑ a, (ε ^ ((j.succ : Fin (S + 1)) : ℕ))⁻¹ * W (j.succ, a) * A 0 c a =
          ∑ a, (ε ^ ((Fin.castSucc j : Fin (S + 1)) : ℕ))⁻¹ * W (Fin.castSucc j, a) * Out j c a
        simp only [Fin.val_succ, Fin.val_castSucc, mul_assoc]
        rw [← mul_sum, h2 j c, mul_sum]
        refine sum_congr rfl (fun a _ => ?_)
        rw [pow_succ]; field_simp
      · show ∑ a, (ε ^ ((Fin.last S : Fin (S + 1)) : ℕ))⁻¹ * W (Fin.last S, a) * Out S c a = 0
        have h3' : ∑ a, W (Fin.last S, a) * Out S c a = 0 := by
          have := h3 c
          rw [show (∑ a, W (Fin.last S, a) * (ε * Out S c a)) =
            ε * ∑ a, W (Fin.last S, a) * Out S c a by
              rw [mul_sum]; exact sum_congr rfl (fun a _ => by ring)] at this
          exact (mul_eq_zero.mp this).resolve_left hε
        simp only [mul_assoc]; rw [← mul_sum, h3', mul_zero]
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-! ### 番号付きの行と半連続性 -/

/-- 区間 `j` に置いた多項式の行。 -/
noncomputable def blkP (j : Fin (S + 1)) (r : ι → ℂ[X]) : Fin (S + 1) × ι → ℂ[X] :=
  fun x => if x.1 = j then r x.2 else 0

/-- 番号付きの係数行（範囲外の中間の行は零）。 -/
noncomputable def rowsP (B : ℕ) (A : ℕ → Fin v → ι → ℂ) (OutP : ℕ → Fin v → ι → ℂ[X])
    (b : ℕ → ℕ) :
    (Fin v ⊕ (Fin (S + 1) × Fin B × Fin v) ⊕ (Fin S × Fin v) ⊕ Fin v) → Fin (S + 1) × ι → ℂ[X]
  | Sum.inl c => blkP 0 (fun a => C (A 0 c a))
  | Sum.inr (Sum.inl (j, i, c)) =>
      if (i : ℕ) + 1 ≤ b j then blkP j (fun a => C (A ((i : ℕ) + 1) c a)) else 0
  | Sum.inr (Sum.inr (Sum.inl (j, c))) =>
      blkP j.succ (fun a => C (A 0 c a)) - blkP (Fin.castSucc j) (OutP j c)
  | Sum.inr (Sum.inr (Sum.inr c)) => blkP (Fin.last S) (OutP S c)

theorem ann_rowsP (B : ℕ) (A : ℕ → Fin v → ι → ℂ) (OutP : ℕ → Fin v → ι → ℂ[X]) (b : ℕ → ℕ)
    (hB : ∀ j : Fin (S + 1), b j ≤ B) (ε : ℂ) :
    ann (Set.range fun k x => (rowsP B A OutP b k x).eval ε) =
      Sol72 S A (fun j t a => (OutP j t a).eval ε) b := by
  ext Z
  rw [mem_ann, mem_sol72_iff]
  have hblk : ∀ (j : Fin (S + 1)) (r : ι → ℂ[X]),
      (fun x => (blkP j r x).eval ε) = blk j (fun a => (r a).eval ε) := by
    intro j r; funext x; simp only [blkP, blk]; split_ifs <;> simp
  constructor
  · intro h
    refine ⟨fun c => ?_, fun j i c hi1 hi2 => ?_, fun j c => ?_, fun c => ?_⟩
    · have := h _ ⟨Sum.inl c, rfl⟩
      simp only [rowsP, hblk, eval_C] at this
      rwa [dot_blk] at this
    · have := h _ ⟨Sum.inr (Sum.inl (j, ⟨i - 1, by have := hB j; omega⟩, c)), rfl⟩
      simp only [rowsP, show i - 1 + 1 = i by omega, if_pos hi2, hblk, eval_C] at this
      rwa [dot_blk] at this
    · have := h _ ⟨Sum.inr (Sum.inr (Sum.inl (j, c))), rfl⟩
      dsimp only at this
      have e : (fun x => (rowsP B A OutP b (Sum.inr (Sum.inr (Sum.inl (j, c)))) x).eval ε) =
          blk j.succ (fun a => A 0 c a) - blk (Fin.castSucc j) (fun a => (OutP j c a).eval ε) := by
        funext x; simp only [rowsP, Pi.sub_apply, eval_sub, blkP, blk]; split_ifs <;> simp
      rw [e, dotProduct_sub, dot_blk, dot_blk, sub_eq_zero] at this
      exact this
    · have := h _ ⟨Sum.inr (Sum.inr (Sum.inr c)), rfl⟩
      simp only [rowsP, hblk] at this
      rwa [dot_blk] at this
  · rintro ⟨h0, h1, h2, h3⟩ r ⟨k, rfl⟩
    rcases k with c | (⟨j, i, c⟩ | (⟨j, c⟩ | c))
    · simp only [rowsP, hblk, eval_C]; rw [dot_blk]; exact h0 c
    · simp only [rowsP]
      split_ifs with hi
      · simp only [hblk, eval_C]; rw [dot_blk]; exact h1 j _ c (by omega) hi
      · simp
    · have e : (fun x => (rowsP B A OutP b (Sum.inr (Sum.inr (Sum.inl (j, c)))) x).eval ε) =
          blk j.succ (fun a => A 0 c a) - blk (Fin.castSucc j) (fun a => (OutP j c a).eval ε) := by
        funext x; simp only [rowsP, Pi.sub_apply, eval_sub, blkP, blk]; split_ifs <;> simp
      dsimp only
      rw [e, dotProduct_sub, dot_blk, dot_blk, sub_eq_zero]; exact h2 j c
    · simp only [rowsP, hblk]; rw [dot_blk]; exact h3 c

/-- **η の半連続性。** -/
theorem finrank_sol72_semicont (B : ℕ) (A : ℕ → Fin v → ι → ℂ) (OutP : ℕ → Fin v → ι → ℂ[X])
    (b : ℕ → ℕ) (hB : ∀ j : Fin (S + 1), b j ≤ B) (T : Finset ℂ) :
    ∃ ε, ε ∉ T ∧ ε ≠ 0 ∧
      finrank ℂ (Sol72 S A (fun j t a => (OutP j t a).eval ε) b) ≤
        finrank ℂ (Sol72 S A (fun j t a => (OutP j t a).eval 0) b) := by
  obtain ⟨ε, h1, h2, h3⟩ := exists_finrank_span_ge_of_limit (rowsP B A OutP b) (rowsP B A OutP b)
    (fun _ => 0) (fun k i => by simp) T
  refine ⟨ε, h1, h2, ?_⟩
  have h3' : finrank ℂ (span ℂ (Set.range fun k x => (rowsP (S := S) B A OutP b k x).eval 0)) ≤
      finrank ℂ (span ℂ (Set.range fun k x => (rowsP (S := S) B A OutP b k x).eval ε)) := h3
  rw [← ann_rowsP B A OutP b hB ε, ← ann_rowsP B A OutP b hB 0]
  have e1 := finrank_span_add_finrank_ann (ι := Fin (S + 1) × ι)
    (Set.range fun k x => (rowsP (S := S) B A OutP b k x).eval ε)
  have e2 := finrank_span_add_finrank_ann (ι := Fin (S + 1) × ι)
    (Set.range fun k x => (rowsP (S := S) B A OutP b k x).eval 0)
  omega

end RectangularH3.DuetU2
