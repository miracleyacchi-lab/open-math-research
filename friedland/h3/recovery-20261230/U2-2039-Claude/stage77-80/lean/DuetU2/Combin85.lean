import DuetU2.Strip

/-!
# 第8.28節の区間と指数の組合せ（補題8.5、P ≥ 2l）

`P = qℓ + v` マスの区間を列の長さ `ℓ` で左から切ったときの開始列 `sc m`、開始行 `o m`、
幅 `w m` について、第8.28節の指数の割り当てに必要な整数の事実をまとめる。

* `next_col`：`sc (m+1) + [o (m+1) ≠ 0] = sc m + w m`（切れ目が列の途中なら同じ列を共有）。
* `ceil_eq`：`sc m + w m = ⌈(m+1)P/ℓ⌉`。
* 連なりの冪 `ddPow`：列 `col` より右から始まる「列頭で始まる差商区間」の数に 1 を足したもの。
  区間内では一定（`ddPow_in`）、区間の直前の列では、列の途中で始まる区間なら同じ
  （`ddPow_prev_ne`）、列頭で始まる区間なら 1 大きい（`ddPow_prev_eq`）。
* `card_covered`：`c ℓ + i < N` を満たすマスの数は `min (Kℓ) N`。
-/

namespace RectangularH3.DuetU2

section

variable {ℓ v q : ℕ}

local notation "sc" m => startCol ℓ (q * ℓ + v) m
local notation "ro" m => startRow ℓ (q * ℓ + v) m
local notation "wd" m => width ℓ v q (startRow ℓ (q * ℓ + v) m)

theorem startRow_lt (hℓ : 0 < ℓ) (m : ℕ) : (ro m) < ℓ := Nat.mod_lt _ hℓ

/-- 次の区間の開始列。 -/
theorem next_col (hv : v < ℓ) (m : ℕ) :
    (sc (m + 1)) + (if (ro (m + 1)) = 0 then 0 else 1) = (sc m) + (wd m) := by
  have hℓ : 0 < ℓ := by omega
  have ho := startRow_lt (v := v) (q := q) hℓ m
  obtain ⟨hA, hB⟩ := next_start (q := q) (m := m) hℓ hv
  by_cases hlt : (ro m) + v < ℓ
  · obtain ⟨hc, hr⟩ := hA hlt
    rw [hc, hr]; unfold width
    by_cases h0 : (ro m) + v = 0
    · rw [if_pos h0, if_pos h0]; omega
    · rw [if_neg h0, if_neg h0, if_pos hlt.le]; omega
  · obtain ⟨hc, hr⟩ := hB (by omega)
    rw [hc, hr]; unfold width
    by_cases heq : (ro m) + v = ℓ
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

theorem width_ge (o : ℕ) : q ≤ width ℓ v q o := by unfold width; split_ifs <;> omega

theorem width_le (o : ℕ) : width ℓ v q o ≤ q + 2 := by unfold width; split_ifs <;> omega

theorem width_pos_v (hv0 : 0 < v) (o : ℕ) : q + 1 ≤ width ℓ v q o := by
  unfold width; split_ifs <;> omega

theorem startRow_v0 (m : ℕ) : startRow ℓ (q * ℓ + 0) m = 0 := by
  unfold startRow
  rw [add_zero, show m * (q * ℓ) = ℓ * (m * q) by ring, Nat.mul_mod_right]

theorem width_v0 (m : ℕ) : width ℓ 0 q (startRow ℓ (q * ℓ + 0) m) = q := by
  rw [startRow_v0]; unfold width; simp

theorem startCol_zero : (sc 0) = 0 := by simp [startCol]

theorem startCol_succ_ge (hv : v < ℓ) (hq : 1 ≤ q) (m : ℕ) : (sc m) + 1 ≤ (sc (m + 1)) := by
  have hℓ : 0 < ℓ := by omega
  obtain ⟨hA, hB⟩ := next_start (q := q) (m := m) hℓ hv
  by_cases hlt : (ro m) + v < ℓ
  · rw [(hA hlt).1]; omega
  · rw [(hB (by omega)).1]; omega

theorem startCol_lt (hv : v < ℓ) (hq : 1 ≤ q) {m m' : ℕ} (h : m < m') : (sc m) < (sc m') := by
  induction m' with
  | zero => omega
  | succ k ih =>
    have := startCol_succ_ge hv hq k
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have := ih h'; omega
    · subst h'; omega

theorem startCol_le (hv : v < ℓ) (hq : 1 ≤ q) {m m' : ℕ} (h : m ≤ m') : (sc m) ≤ (sc m') := by
  rcases Nat.lt_or_eq_of_le h with h' | h'
  · exact (startCol_lt hv hq h').le
  · rw [h']

/-- 床と余りから天井へ。 -/
theorem div_add_ite (N ℓ : ℕ) (hℓ : 0 < ℓ) :
    N / ℓ + (if N % ℓ = 0 then 0 else 1) = (N + ℓ - 1) / ℓ := by
  have h := Nat.div_add_mod N ℓ
  have hb := Nat.mod_lt N hℓ
  have hN : N + ℓ - 1 = ℓ * (N / ℓ) + (N % ℓ + ℓ - 1) := by omega
  have key : (N % ℓ + ℓ - 1) / ℓ = if N % ℓ = 0 then 0 else 1 := by
    split_ifs with hb0
    · rw [hb0]; exact Nat.div_eq_of_lt (by omega)
    · apply Nat.div_eq_of_lt_le <;> omega
  rw [hN, Nat.mul_add_div hℓ, key]

theorem ceil_eq (hv : v < ℓ) (m : ℕ) :
    (sc m) + (wd m) = ((m + 1) * (q * ℓ + v) + ℓ - 1) / ℓ := by
  have hℓ : 0 < ℓ := by omega
  rw [← next_col hv m, ← div_add_ite _ ℓ hℓ]
  rfl

/-! ### 連なりの冪 -/

/-- 列 `col` の冪：`col` より右から始まる、列頭で始まる差商区間（番号 `< L`）の数に 1 を足す。 -/
def ddPow (ℓ v q L col : ℕ) : ℕ :=
  1 + ((Finset.range L).filter (fun m' =>
    startRow ℓ (q * ℓ + v) m' = 0 ∧ col < startCol ℓ (q * ℓ + v) m')).card

/-- 区間 `m` の冪。 -/
def ddPowI (ℓ v q L m : ℕ) : ℕ :=
  1 + ((Finset.range L).filter (fun m' => startRow ℓ (q * ℓ + v) m' = 0 ∧ m < m')).card

theorem ddPow_in (hv : v < ℓ) (hq : 1 ≤ q) (L m col : ℕ) (h1 : (sc m) ≤ col)
    (h2 : col + 1 ≤ (sc m) + (wd m)) : ddPow ℓ v q L col = ddPowI ℓ v q L m := by
  unfold ddPow ddPowI
  congr 2
  refine Finset.filter_congr (fun m' _ => ?_)
  refine and_congr_right (fun ho => ⟨fun hc => ?_, fun hm => ?_⟩)
  · by_contra hm
    have := startCol_le hv hq (show m' ≤ m by omega)
    omega
  · have hn := next_col (q := q) hv m
    rcases Nat.lt_or_ge m' (m + 2) with h' | h'
    · have : m' = m + 1 := by omega
      subst this
      rw [if_pos ho] at hn; omega
    · have := startCol_lt hv hq (show m + 1 < m' by omega)
      split_ifs at hn <;> omega

theorem ddPow_prev_aux (hv : v < ℓ) (hq : 1 ≤ q) (L m : ℕ) (hm : 1 ≤ m) :
    ddPow ℓ v q L ((sc m) - 1) =
      1 + ((Finset.range L).filter (fun m' => startRow ℓ (q * ℓ + v) m' = 0 ∧ m ≤ m')).card := by
  unfold ddPow
  have hpos : 1 ≤ (sc m) := by
    have := startCol_lt hv hq (show 0 < m by omega); rw [startCol_zero] at this; omega
  congr 2
  refine Finset.filter_congr (fun m' _ => ?_)
  refine and_congr_right (fun _ => ⟨fun hc => ?_, fun hm' => ?_⟩)
  · by_contra h
    have := startCol_le hv hq (show m' ≤ m - 1 by omega)
    have := startCol_lt hv hq (show m - 1 < m by omega)
    omega
  · have := startCol_le hv hq hm'; omega

theorem ddPow_prev_ne (hv : v < ℓ) (hq : 1 ≤ q) (L m : ℕ) (hm : 1 ≤ m) (ho : (ro m) ≠ 0) :
    ddPow ℓ v q L ((sc m) - 1) = ddPowI ℓ v q L m := by
  rw [ddPow_prev_aux hv hq L m hm, ddPowI]
  congr 2
  refine Finset.filter_congr (fun m' _ => and_congr_right (fun ho' => ?_))
  constructor
  · intro h; rcases Nat.lt_or_eq_of_le h with h | h
    · exact h
    · subst h; exact absurd ho' ho
  · intro h; exact h.le

theorem ddPow_prev_eq (hv : v < ℓ) (hq : 1 ≤ q) (L m : ℕ) (hm : 1 ≤ m) (hmL : m < L)
    (ho : (ro m) = 0) : ddPow ℓ v q L ((sc m) - 1) = ddPowI ℓ v q L m + 1 := by
  rw [ddPow_prev_aux hv hq L m hm, ddPowI]
  have hsplit : (Finset.range L).filter (fun m' => startRow ℓ (q * ℓ + v) m' = 0 ∧ m ≤ m') =
      insert m ((Finset.range L).filter (fun m' => startRow ℓ (q * ℓ + v) m' = 0 ∧ m < m')) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hox, hmx⟩
      rcases Nat.lt_or_eq_of_le hmx with h | h
      · exact Or.inr ⟨hx, hox, h⟩
      · exact Or.inl h.symm
    · rintro (h | ⟨hx, hox, h⟩)
      · subst h; exact ⟨hmL, ho, le_rfl⟩
      · exact ⟨hx, hox, h.le⟩
  rw [hsplit, Finset.card_insert_of_notMem (by simp)]
  ring

end

/-! ### 覆われたマスの数 -/

theorem card_covered (K ℓ N : ℕ) :
    ((Finset.univ : Finset (Fin K × Fin ℓ)).filter
      (fun x => (x.1 : ℕ) * ℓ + x.2 < N)).card = min (K * ℓ) N := by
  classical
  have e := (finProdFinEquiv : Fin K × Fin ℓ ≃ Fin (K * ℓ))
  have hval : ∀ x : Fin K × Fin ℓ, ((finProdFinEquiv x : Fin (K * ℓ)) : ℕ) = x.1 * ℓ + x.2 := by
    intro x; simp [finProdFinEquiv]; ring
  rw [← Finset.card_map ⟨_, (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding).injective⟩]
  have : ((Finset.univ : Finset (Fin K × Fin ℓ)).filter (fun x => (x.1 : ℕ) * ℓ + x.2 < N)).map
      ⟨_, (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding).injective⟩ =
      Finset.range (min (K * ℓ) N) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Function.Embedding.trans_apply,
      Fin.valEmbedding_apply, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hval]
      exact ⟨by rw [← hval]; exact (finProdFinEquiv x).2, hx⟩
    · rintro ⟨h1, h2⟩
      refine ⟨finProdFinEquiv.symm ⟨y, h1⟩, ?_, ?_⟩
      · rw [← hval, Equiv.apply_symm_apply]; exact h2
      · rw [Equiv.apply_symm_apply]
  rw [this, Finset.card_range]

end RectangularH3.DuetU2
