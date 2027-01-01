import DuetU2.Generic

/-!
# 補題8.5 の第一主張（下界）

第24版第8.37節の列族 (69)：`p` 個の基本点と高々一つの追加点（全部で `P` 点）、第二空間 `F^Kd`、
第三空間 `F^l`、傾き `s`、速度 `v`、第二ベクトル `Y`、第三ベクトル `z`、`d` 次元の係数空間
`W ⊆ F^p`（`n = d+1 ≤ p`）について、各位置 `h` で
  `Y_h ⊗ z_h`、`(Σ_{j<p} w_j (v_j - v_h)/(s_j - s_h) Y_j) ⊗ z_h  (w ∈ W)`
を使う（`j = h` の比は自由で `c h` と書く）。

補題8.5 の第一主張は「`P ≤ l` または `K ≤ n` なら一般の階数は `min(P,l) min(K,n)`」。
ここでは、論文の証明どおり `v_j = s_j` とし `W` を成分和零の超平面内に取った具体的な点で、
張る空間の次元が `min(P,l) min(K,n)` 以上であることを示す（`lemma85_first_lower`）。
この下界は `P, l, K, n` の大小によらず成り立ち、上の仮定は等号（上界）にだけ要る。
多項式で径数付けた列行列に対しては `genericRankGE_of_point` で一般の階数の下界になる。
-/

namespace RectangularH3.DuetU2

open Module Submodule

variable {F : Type*} [Field F]

/-- 第二因子と第三因子のテンソル積を `Fin Kd → Fin l → F` に実現したもの。 -/
def tensor {Kd l : ℕ} (y : Fin Kd → F) (z : Fin l → F) : Fin Kd → Fin l → F :=
  fun a b => y a * z b

theorem tensor_sub {Kd l : ℕ} (y y' : Fin Kd → F) (z : Fin l → F) :
    tensor (y - y') z = tensor y z - tensor y' z := by
  funext a b; simp [tensor, sub_mul]

/-- (69) の比 `(v_j - v_h)/(s_j - s_h)`。`j = h` では自由な値 `c h`。 -/
def ratio {P : ℕ} (s v c : Fin P → F) (h j : Fin P) : F :=
  if j = h then c h else (v j - v h) / (s j - s h)

/-- 第8.37節の列族 (69)。追加点（番号 `p` 以上）は係数 `w` を持たない。 -/
def family69 {p P Kd l : ℕ} (hp : p ≤ P) (s v c : Fin P → F) (Y : Fin P → Fin Kd → F)
    (z : Fin P → Fin l → F) (W : Submodule F (Fin p → F)) : Set (Fin Kd → Fin l → F) :=
  {T | ∃ h, T = tensor (Y h) (z h)} ∪
    {T | ∃ h, ∃ w ∈ W, T = tensor (∑ j : Fin p,
      (w j * ratio s v c h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h)}

/-- 単位ベクトル。 -/
def unit {k : ℕ} (i : Fin k) : Fin k → F := Pi.single i 1

/-- 証明で使う係数空間 `W = span {e_{i+1} - e_0 : i < d}`。 -/
def W0 (p d : ℕ) (hdp : d + 1 ≤ p) : Submodule F (Fin p → F) :=
  span F (Set.range fun i : Fin d =>
    (unit (⟨i + 1, by omega⟩ : Fin p) - unit (⟨0, by omega⟩ : Fin p) : Fin p → F))

theorem W0_linearIndependent (p d : ℕ) (hdp : d + 1 ≤ p) :
    LinearIndependent F (fun i : Fin d =>
      (unit (⟨i + 1, by omega⟩ : Fin p) - unit (⟨0, by omega⟩ : Fin p) : Fin p → F)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrFun hg ⟨i + 1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, unit, smul_eq_mul,
    Pi.zero_apply] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hji
    have h1 : (⟨i + 1, by omega⟩ : Fin p) ≠ ⟨j + 1, by omega⟩ := by
      intro h; apply hji; ext; simp only [Fin.mk.injEq] at h; omega
    have h2 : (⟨i + 1, by omega⟩ : Fin p) ≠ ⟨0, by omega⟩ := by
      intro h; simp only [Fin.mk.injEq] at h; omega
    simp [h1, h2]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem finrank_W0 (p d : ℕ) (hdp : d + 1 ≤ p) : finrank F (W0 (F := F) p d hdp) = d := by
  rw [W0, finrank_span_eq_card (W0_linearIndependent p d hdp), Fintype.card_fin]

theorem W0_sum_zero (p d : ℕ) (hdp : d + 1 ≤ p) :
    ∀ w ∈ W0 (F := F) p d hdp, ∑ j, w j = 0 := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp [unit, Finset.sum_sub_distrib]
  | zero => simp
  | add x y _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx => simp [← Finset.mul_sum, hx]

/-- `v = s`、`c = 1` なら比は常に 1。 -/
theorem ratio_self_one {P : ℕ} (s : Fin P → F) (hs : Function.Injective s) (h j : Fin P) :
    ratio s s (fun _ => 1) h j = 1 := by
  unfold ratio
  split_ifs with hj
  · rfl
  · exact div_self (sub_ne_zero.mpr (fun e => hj (hs e)))

/-- 論文の証明の点での列族の性質（`Kd, l` が正の場合）。 -/
theorem lemma85_first_lower_pos [CharZero F] {p P Kd l d : ℕ} (hp : p ≤ P) (hdp : d + 1 ≤ p)
    (hK : 0 < Kd) (hl : 0 < l) :
    ∃ (Y : Fin P → Fin Kd → F) (z : Fin P → Fin l → F),
      min P l * min Kd (d + 1) ≤ finrank F (span F (family69 hp (fun h => (h : F))
        (fun h => (h : F)) (fun _ => 1) Y z (W0 p d hdp))) := by
  classical
  set m := min Kd (d + 1) with hm
  set q := min P l with hq
  have hmK : m ≤ Kd := min_le_left _ _
  have hmd : m ≤ d + 1 := min_le_right _ _
  have hm0 : 0 < m := lt_min hK (Nat.succ_pos d)
  let Y : Fin P → Fin Kd → F := fun h =>
    if hh : (h : ℕ) < m then unit (⟨h, by omega⟩ : Fin Kd) else unit (⟨0, hK⟩ : Fin Kd)
  let z : Fin P → Fin l → F := fun h =>
    if hh : (h : ℕ) < l then unit (⟨h, hh⟩ : Fin l) else unit (⟨0, hl⟩ : Fin l)
  refine ⟨Y, z, ?_⟩
  set s : Fin P → F := fun h => (h : F) with hsdef
  have hs : Function.Injective s := by
    intro a b hab
    simp only [hsdef] at hab
    exact Fin.ext (by exact_mod_cast hab)
  set S := span F (family69 hp s s (fun _ => 1) Y z (W0 p d hdp)) with hSdef
  -- (L1) 各位置の通常列
  have L1 : ∀ h, tensor (Y h) (z h) ∈ S := fun h =>
    subset_span (Or.inl ⟨h, rfl⟩)
  -- (L2) 係数 e_{i+1} - e_0 による列
  have L2 : ∀ (i : Fin d) (h : Fin P),
      tensor (Y ⟨i + 1, by omega⟩ - Y ⟨0, by omega⟩) (z h) ∈ S := by
    intro i h
    refine subset_span (Or.inr ⟨h, _, subset_span ⟨i, rfl⟩, ?_⟩)
    congr 1
    simp only [ratio_self_one s hs, mul_one, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
      unit]
    rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin p),
      Finset.sum_eq_single (⟨0, by omega⟩ : Fin p)]
    · simp [Fin.castLE]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro j _ hj; simp [Ne.symm hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have Y0 : Y ⟨0, by omega⟩ = unit (⟨0, hK⟩ : Fin Kd) := by
    simp [Y, hm0]
  -- (L3) 第二因子 e_0
  have L3 : ∀ h, tensor (unit (⟨0, hK⟩ : Fin Kd)) (z h) ∈ S := by
    intro h
    by_cases hh : (h : ℕ) < m
    · by_cases h0 : (h : ℕ) = 0
      · have : Y h = unit (⟨0, hK⟩ : Fin Kd) := by
          simp only [Y, dif_pos hh]; congr 1; ext; exact h0
        rw [← this]; exact L1 h
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, (h : ℕ) = i + 1 := ⟨(h : ℕ) - 1, by omega⟩
        have hid : i < d := by omega
        have hY : Y ⟨i + 1, by omega⟩ = Y h := by congr 1; ext; exact hi.symm
        have := sub_mem (L1 h) (L2 ⟨i, hid⟩ h)
        rwa [← tensor_sub, hY, Y0, sub_sub_cancel] at this
    · have : Y h = unit (⟨0, hK⟩ : Fin Kd) := by simp only [Y, dif_neg hh]
      rw [← this]; exact L1 h
  -- (L4) 第二因子 e_a（a < m）
  have L4 : ∀ (a : ℕ) (ha : a < m) (h : Fin P),
      tensor (unit (⟨a, by omega⟩ : Fin Kd)) (z h) ∈ S := by
    intro a ha h
    by_cases h0 : a = 0
    · subst h0; exact L3 h
    · obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
      have hid : i < d := by omega
      have hY : Y ⟨i + 1, by omega⟩ = unit (⟨i + 1, by omega⟩ : Fin Kd) := by
        simp only [Y, dif_pos ha]
      have := add_mem (L2 ⟨i, hid⟩ h) (L3 h)
      rwa [tensor_sub, hY, Y0, sub_add_cancel] at this
  -- 一次独立な族
  let b : Fin m × Fin q → (Fin Kd → Fin l → F) := fun x =>
    tensor (unit (⟨x.1, by omega⟩ : Fin Kd)) (unit (⟨x.2, by omega⟩ : Fin l))
  have hbS : ∀ x, b x ∈ S := by
    intro x
    have hxP : (x.2 : ℕ) < P := lt_of_lt_of_le x.2.2 (min_le_left _ _)
    have hxl : (x.2 : ℕ) < l := lt_of_lt_of_le x.2.2 (min_le_right _ _)
    have hz : z ⟨x.2, hxP⟩ = unit (⟨x.2, hxl⟩ : Fin l) := by simp only [z, dif_pos hxl]
    have := L4 x.1 x.1.2 ⟨x.2, hxP⟩
    rwa [hz] at this
  have hli : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have := congrFun (congrFun hg ⟨x.1, by omega⟩) ⟨x.2, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b, tensor,
      unit] at this
    rw [Finset.sum_eq_single x] at this
    · simpa using this
    · intro y _ hyx
      have : ((y.1 : ℕ) ≠ x.1) ∨ ((y.2 : ℕ) ≠ x.2) := by
        by_contra! hc; exact hyx (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2))
      rcases this with h1 | h2
      · have : (⟨x.1, by omega⟩ : Fin Kd) ≠ ⟨y.1, by omega⟩ := by
          intro e; apply h1; simp only [Fin.mk.injEq] at e; omega
        simp [Pi.single_apply, this]
      · have : (⟨x.2, by omega⟩ : Fin l) ≠ ⟨y.2, by omega⟩ := by
          intro e; apply h2; simp only [Fin.mk.injEq] at e; omega
        simp [Pi.single_apply, this]
    · intro h0; exact absurd (Finset.mem_univ x) h0
  have hle : span F (Set.range b) ≤ S := span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hbS x)
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  rw [mul_comm]; exact this

/-- **補題8.5 第一主張の下界。** `d+1 ≤ p ≤ P` のとき、相異なる傾き・速度、`d` 次元で
成分和零の `W` を選べて、(69) の張る空間の次元は `min(P,l)·min(K,n)` 以上（`n = d+1`）。 -/
theorem lemma85_first_lower [CharZero F] {p P Kd l d : ℕ} (hp : p ≤ P) (hdp : d + 1 ≤ p) :
    ∃ (s v c : Fin P → F) (Y : Fin P → Fin Kd → F) (z : Fin P → Fin l → F)
      (W : Submodule F (Fin p → F)),
      Function.Injective s ∧ Function.Injective v ∧ finrank F W = d ∧
      (∀ w ∈ W, ∑ j, w j = 0) ∧
      min P l * min Kd (d + 1) ≤ finrank F (span F (family69 hp s v c Y z W)) := by
  have hs : Function.Injective (fun h : Fin P => (h : F)) := by
    intro a b hab
    simp only at hab
    exact Fin.ext (by exact_mod_cast hab)
  by_cases hK : 0 < Kd
  · by_cases hl : 0 < l
    · obtain ⟨Y, z, hYz⟩ := lemma85_first_lower_pos (F := F) hp hdp hK hl
      exact ⟨_, _, _, Y, z, _, hs, hs, finrank_W0 p d hdp, W0_sum_zero p d hdp, hYz⟩
    · refine ⟨_, _, fun _ => 1, fun _ _ => 0, fun _ _ => 0, _, hs, hs, finrank_W0 p d hdp,
        W0_sum_zero p d hdp, ?_⟩
      simp [Nat.eq_zero_of_not_pos hl]
  · refine ⟨_, _, fun _ => 1, fun _ _ => 0, fun _ _ => 0, _, hs, hs, finrank_W0 p d hdp,
      W0_sum_zero p d hdp, ?_⟩
    simp [Nat.eq_zero_of_not_pos hK]

end RectangularH3.DuetU2
