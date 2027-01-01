import DuetU2.LeadingDegree

/-!
# 区間の帰納法（第6.13節、第8.27節）

`p = qℓ + v`（`v < ℓ`、`q ≥ 2`）。長さ `ℓ` の列 `X_0, X_1, …` を並べたマスを左から長さ `p` の
区間に切る。区間 `m` は第 `c_m = ⌊mp/ℓ⌋` 列の第 `o_m = mp mod ℓ` 行から始まる。
`J(T) = I + S diag(T^q I_{ℓ-v}, T^{q+1} I_v)`（`S` は非零倍を伴い添字を `v` だけ巡回）とし、
各区間で「理想的な検査」`F_m(T) = Σ_t T^t X_{c_m+t}` が `J(T) G(T)` と書けるとする。
このとき、区間で覆われないマスの座標が全て零なら全ての列は零（`strip_zero`）。
すなわち解は覆われないマスの座標で決まり、解の次元は `Kℓ - (区間の総マス数)` 以下である。
第8.27節（`q=2` も含む）の (一)(二)(三) の場合分けをそのまま Lean で行う。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix

variable {K : Type*} [Field K]

section Shift

/-- 添字を `v` だけ巡回させる置換。 -/
def shiftPerm (ℓ v : ℕ) (hv : v < ℓ) : Equiv.Perm (Fin ℓ) where
  toFun j := if h : (j : ℕ) + v < ℓ then ⟨j + v, h⟩ else ⟨j + v - ℓ, by omega⟩
  invFun i := if h : v ≤ (i : ℕ) then ⟨i - v, by omega⟩ else ⟨i + ℓ - v, by omega⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    split_ifs with h1 h2 h2 <;> (try simp only at h1 h2 ⊢) <;> omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    split_ifs with h1 h2 h2 <;> (try simp only at h1 h2 ⊢) <;> omega

theorem shiftPerm_symm_val (ℓ v : ℕ) (hv : v < ℓ) (i : Fin ℓ) :
    ((shiftPerm ℓ v hv).symm i : ℕ) = if v ≤ (i : ℕ) then i - v else i + ℓ - v := by
  show ((shiftPerm ℓ v hv).invFun i : ℕ) = _
  simp only [shiftPerm]
  split_ifs <;> rfl

end Shift

/-- 指数 `e_j = q`（先頭 `ℓ - v` 座標 = `U`）、`q + 1`（末尾 `v` 座標 = `W`）。 -/
def stripExp (ℓ v q : ℕ) (j : Fin ℓ) : ℕ := if (j : ℕ) < ℓ - v then q else q + 1

/-- 第6.12節・第8.26節の行列 `J(T)`。 -/
noncomputable def Jmat (ℓ v q : ℕ) (hv : v < ℓ) (β : Fin ℓ → K) : Matrix (Fin ℓ) (Fin ℓ) K[X] :=
  stripMatrix (shiftPerm ℓ v hv) β (stripExp ℓ v q)

/-- 区間の係数方程式：`(J G)_i` の `t` 次係数は `t < w` なら `Y t i`、それ以外は零。 -/
def IntervalEq (ℓ v q : ℕ) (hv : v < ℓ) (β : Fin ℓ → K) (G : Fin ℓ → K[X])
    (Y : ℕ → Fin ℓ → K) (w : ℕ) : Prop :=
  ∀ i t, ((Jmat ℓ v q hv β *ᵥ G) i).coeff t = if t < w then Y t i else 0

section Interval

variable {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K) (hβ : ∀ j, β j ≠ 0)

/-- 係数の一般式。 -/
theorem interval_coeff (G : Fin ℓ → K[X]) (i : Fin ℓ) (t : ℕ) :
    ((Jmat ℓ v q hv β *ᵥ G) i).coeff t = (G i).coeff t +
      β ((shiftPerm ℓ v hv).symm i) *
        (if stripExp ℓ v q ((shiftPerm ℓ v hv).symm i) ≤ t then
          (G ((shiftPerm ℓ v hv).symm i)).coeff (t - stripExp ℓ v q ((shiftPerm ℓ v hv).symm i))
        else 0) := by
  rw [Jmat, stripMatrix_mulVec_apply, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul']

include hv hq hβ in
/-- 次数の制約（`N = w` に対する第6.12節末の評価）。 -/
theorem interval_deg {G : Fin ℓ → K[X]} {Y : ℕ → Fin ℓ → K} {w : ℕ}
    (h : IntervalEq ℓ v q hv β G Y w) : ∀ j m, w ≤ m + stripExp ℓ v q j → (G j).coeff m = 0 := by
  refine coeff_eq_zero_of_strip (shiftPerm ℓ v hv) β hβ (stripExp ℓ v q) (fun j => ?_) G w
    (fun i m hm => ?_)
  · unfold stripExp; split_ifs <;> omega
  · have := h i m; rw [if_neg (by omega)] at this; exact this

include hv hq hβ in
/-- 場合 (一)(二)：`o + v ≤ ℓ`、幅 `q + 1`。 -/
theorem interval_A {G : Fin ℓ → K[X]} {Y : ℕ → Fin ℓ → K} {o : ℕ}
    (h : IntervalEq ℓ v q hv β G Y (q + 1)) (_hov : o + v ≤ ℓ) (hY0 : ∀ i : Fin ℓ, (i : ℕ) < o → Y 0 i = 0) :
    (∀ t, 0 < t → t < q → Y t = 0) ∧
    (∀ i : Fin ℓ, (i : ℕ) < o + v → Y q i = 0) ∧
    (Y q = 0 → Y 0 = 0) := by
  classical
  have hdeg := interval_deg hv hq β hβ h
  -- U 成分は定数、W 成分は零
  have hU : ∀ j : Fin ℓ, ∀ m, 1 ≤ m → (G j).coeff m = 0 := by
    intro j m hm; apply hdeg; unfold stripExp; split_ifs <;> omega
  have hW : ∀ j : Fin ℓ, ℓ - v ≤ (j : ℕ) → ∀ m, (G j).coeff m = 0 := by
    intro j hj m; apply hdeg; unfold stripExp; rw [if_neg (by omega)]; omega
  have eY : ∀ t i, t < q + 1 → Y t i = ((Jmat ℓ v q hv β *ᵥ G) i).coeff t := by
    intro t i ht; rw [h i t, if_pos ht]
  have hE : ∀ j, q ≤ stripExp ℓ v q j := by intro j; unfold stripExp; split_ifs <;> omega
  -- Y 0 = G.coeff 0
  have Y0 : ∀ i, Y 0 i = (G i).coeff 0 := by
    intro i; rw [eY 0 i (by omega), interval_coeff hv β, if_neg (by have := hE ((shiftPerm ℓ v hv).symm i); omega)]
    simp
  -- Y q の式
  have Yq : ∀ i, Y q i = β ((shiftPerm ℓ v hv).symm i) *
      (if ((shiftPerm ℓ v hv).symm i : ℕ) < ℓ - v then (G ((shiftPerm ℓ v hv).symm i)).coeff 0 else 0) := by
    intro i
    rw [eY q i (by omega), interval_coeff hv β, hU i q (by omega), zero_add]
    congr 1
    unfold stripExp
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  refine ⟨fun t ht0 htq => ?_, fun i hi => ?_, fun hq0 => ?_⟩
  · funext i
    rw [eY t i (by omega), interval_coeff hv β, hU i t ht0,
      if_neg (by have := hE ((shiftPerm ℓ v hv).symm i); omega)]
    simp
  · rw [Yq]
    split_ifs with hU'
    · rw [← Y0, hY0 _ ?_, mul_zero]
      rw [shiftPerm_symm_val ℓ v hv] at hU' ⊢
      split_ifs at hU' ⊢ with hvi <;> omega
    · simp
  · funext j
    by_cases hj : (j : ℕ) < ℓ - v
    · have := congrFun hq0 ((shiftPerm ℓ v hv) j)
      rw [Yq, Equiv.symm_apply_apply, if_pos hj] at this
      rw [Y0]
      exact (mul_eq_zero.mp this).resolve_left (hβ j)
    · rw [Y0, hW j (by omega)]; rfl

include hv hq hβ in
/-- 場合 (三)：`o + v > ℓ`、幅 `q + 2`。 -/
theorem interval_B {G : Fin ℓ → K[X]} {Y : ℕ → Fin ℓ → K} {o : ℕ}
    (h : IntervalEq ℓ v q hv β G Y (q + 2)) (hov : ℓ < o + v) (ho : o ≤ ℓ)
    (hY0 : ∀ i : Fin ℓ, (i : ℕ) < o → Y 0 i = 0) :
    (∀ t, 2 ≤ t → t ≤ q → Y t = 0) ∧
    (∀ i : Fin ℓ, (i : ℕ) < o + v - ℓ → Y (q + 1) i = 0) ∧
    (Y (q + 1) = 0 → Y 0 = 0 ∧ Y 1 = 0) := by
  classical
  have hdeg := interval_deg hv hq β hβ h
  have hU2 : ∀ j : Fin ℓ, ∀ m, 2 ≤ m → (G j).coeff m = 0 := by
    intro j m hm; apply hdeg; unfold stripExp; split_ifs <;> omega
  have hW1 : ∀ j : Fin ℓ, ℓ - v ≤ (j : ℕ) → ∀ m, 1 ≤ m → (G j).coeff m = 0 := by
    intro j hj m hm; apply hdeg; unfold stripExp; rw [if_neg (by omega)]; omega
  have eY : ∀ t i, t < q + 2 → Y t i = ((Jmat ℓ v q hv β *ᵥ G) i).coeff t := by
    intro t i ht; rw [h i t, if_pos ht]
  have hE : ∀ j, q ≤ stripExp ℓ v q j := by intro j; unfold stripExp; split_ifs <;> omega
  have Ylow : ∀ t i, t < q → Y t i = (G i).coeff t := by
    intro t i ht
    rw [eY t i (by omega), interval_coeff hv β,
      if_neg (by have := hE ((shiftPerm ℓ v hv).symm i); omega)]
    simp
  -- U 成分の定数項は零
  have hU0 : ∀ j : Fin ℓ, (j : ℕ) < ℓ - v → (G j).coeff 0 = 0 := by
    intro j hj; rw [← Ylow 0 j (by omega)]; exact hY0 j (by omega)
  have Yq1 : ∀ i, Y (q + 1) i = β ((shiftPerm ℓ v hv).symm i) *
      (if ((shiftPerm ℓ v hv).symm i : ℕ) < ℓ - v then (G ((shiftPerm ℓ v hv).symm i)).coeff 1
        else (G ((shiftPerm ℓ v hv).symm i)).coeff 0) := by
    intro i
    rw [eY (q + 1) i (by omega), interval_coeff hv β, hU2 i (q + 1) (by omega), zero_add]
    congr 1
    unfold stripExp
    split_ifs <;> (congr 1; omega)
  refine ⟨fun t ht2 htq => ?_, fun i hi => ?_, fun h0 => ?_⟩
  · funext i
    rcases Nat.lt_or_ge t q with htq' | htq'
    · rw [Ylow t i htq', hU2 i t ht2]; rfl
    · have htq'' : t = q := le_antisymm htq htq'
      subst htq''
      rw [eY t i (by omega), interval_coeff hv β, hU2 i t ht2, zero_add]
      have hz : (if stripExp ℓ v t ((shiftPerm ℓ v hv).symm i) ≤ t then
          (G ((shiftPerm ℓ v hv).symm i)).coeff (t - stripExp ℓ v t ((shiftPerm ℓ v hv).symm i))
          else 0) = 0 := by
        unfold stripExp
        split_ifs with h1 <;>
          first | (rw [Nat.sub_self]; exact hU0 _ h1) | rfl | (exfalso; omega)
      rw [hz, mul_zero]; rfl
  · rw [Yq1]
    have hlt : (i : ℕ) < v := by omega
    have hs : ((shiftPerm ℓ v hv).symm i : ℕ) = i + ℓ - v := by
      rw [shiftPerm_symm_val ℓ v hv, if_neg (by omega)]
    rw [if_neg (by omega), ← Ylow 0 _ (by omega), hY0 _ (by omega), mul_zero]
  · have hG : ∀ j, (G j).coeff 0 = 0 ∧ (G j).coeff 1 = 0 := by
      intro j
      have := congrFun h0 ((shiftPerm ℓ v hv) j)
      rw [Yq1, Equiv.symm_apply_apply] at this
      have hz := (mul_eq_zero.mp this).resolve_left (hβ j)
      by_cases hj : (j : ℕ) < ℓ - v
      · rw [if_pos hj] at hz; exact ⟨hU0 j hj, hz⟩
      · rw [if_neg hj] at hz; exact ⟨hz, hW1 j (by omega) 1 le_rfl⟩
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · rw [Ylow 0 j (by omega)]; exact (hG j).1
    · rw [Ylow 1 j (by omega)]; exact (hG j).2

include hq hβ in
/-- `v = 0`、`o = 0`、幅 `q`：全ての係数が零。 -/
theorem interval_zero {G : Fin ℓ → K[X]} {Y : ℕ → Fin ℓ → K}
    (h : IntervalEq ℓ v q hv β G Y q) : ∀ t, t < q → Y t = 0 := by
  have hG : G = 0 := by
    refine eq_zero_of_strip_short (shiftPerm ℓ v hv) β hβ (stripExp ℓ v q) (fun j => ?_) G q
      (fun j => ?_) (fun i m hm => ?_)
    · unfold stripExp; split_ifs <;> omega
    · unfold stripExp; split_ifs <;> omega
    · have := h i m; rw [if_neg (by omega)] at this; exact this
  intro t ht
  funext i
  have := h i t
  rw [if_pos ht, hG] at this
  simpa using this.symm

end Interval

/-! ## 全区間 -/

/-- 区間 `m` の開始列と開始行、幅。 -/
def startCol (ℓ p m : ℕ) : ℕ := m * p / ℓ
def startRow (ℓ p m : ℕ) : ℕ := m * p % ℓ
def width (ℓ v q o : ℕ) : ℕ := if o + v = 0 then q else if o + v ≤ ℓ then q + 1 else q + 2

/-- 区間 `m` の理想的な検査が `J G` と書けること。 -/
def StripCond (ℓ v q : ℕ) (hv : v < ℓ) (β : Fin ℓ → K) (X : ℕ → Fin ℓ → K) (m : ℕ) : Prop :=
  ∃ G : Fin ℓ → K[X], IntervalEq ℓ v q hv β G
    (fun t => X (startCol ℓ (q * ℓ + v) m + t)) (width ℓ v q (startRow ℓ (q * ℓ + v) m))

theorem next_start {ℓ v q m : ℕ} (hℓ : 0 < ℓ) (hv : v < ℓ) :
    let c := startCol ℓ (q * ℓ + v) m
    let o := startRow ℓ (q * ℓ + v) m
    (o + v < ℓ → startCol ℓ (q * ℓ + v) (m + 1) = c + q ∧
        startRow ℓ (q * ℓ + v) (m + 1) = o + v) ∧
    (ℓ ≤ o + v → startCol ℓ (q * ℓ + v) (m + 1) = c + q + 1 ∧
        startRow ℓ (q * ℓ + v) (m + 1) = o + v - ℓ) := by
  intro c o
  have hdiv : m * (q * ℓ + v) = ℓ * c + o := (Nat.div_add_mod _ _).symm
  have ho : o < ℓ := Nat.mod_lt _ hℓ
  have hsucc : (m + 1) * (q * ℓ + v) = ℓ * (c + q) + (o + v) := by
    rw [add_mul, one_mul, hdiv]; ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold startCol startRow
    rw [hsucc]
    constructor
    · rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt h, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · have hsucc' : (m + 1) * (q * ℓ + v) = ℓ * (c + q + 1) + (o + v - ℓ) := by
      rw [hsucc]; zify [h]; ring
    unfold startCol startRow
    rw [hsucc']
    constructor
    · rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt (by omega), add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- **区間の帰納法（第6.13節・第8.27節）。** `nI` 個の区間の条件が全て成り立ち、
覆われないマス（通し番号 `nI·p` 以上）の座標が全て零なら、全ての列は零。 -/
theorem strip_zero {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) (X : ℕ → Fin ℓ → K) (nI : ℕ)
    (hcond : ∀ m, m < nI → StripCond ℓ v q hv β X m)
    (hout : ∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) :
    ∀ c, X c = 0 := by
  classical
  have hℓ : 0 < ℓ := by omega
  set p := q * ℓ + v with hp
  -- 前向きの不変量：開始列の先頭 o_m 行は零
  have fwd : ∀ m, m ≤ nI → ∀ i : Fin ℓ, (i : ℕ) < startRow ℓ p m →
      X (startCol ℓ p m) i = 0 := by
    intro m
    induction m with
    | zero => intro _ i hi; simp [startRow] at hi
    | succ m ih =>
      intro hm i hi
      have ih' := ih (by omega)
      obtain ⟨G, hG⟩ := hcond m (by omega)
      have ho : startRow ℓ p m < ℓ := Nat.mod_lt _ hℓ
      obtain ⟨hA, hB⟩ := next_start (q := q) (m := m) hℓ hv
      rw [← hp] at hA hB
      by_cases hlt : startRow ℓ p m + v < ℓ
      · obtain ⟨hc, hr⟩ := hA hlt
        rw [hr] at hi
        by_cases h0 : startRow ℓ p m + v = 0
        · omega
        · have hw : width ℓ v q (startRow ℓ p m) = q + 1 := by
            unfold width; rw [if_neg h0, if_pos hlt.le]
          rw [hw] at hG
          have := (interval_A hv hq β hβ hG hlt.le (fun i hi => ih' i hi)).2.1 i hi
          rw [hc]; exact this
      · obtain ⟨hc, hr⟩ := hB (by omega)
        rw [hr] at hi
        by_cases heq : startRow ℓ p m + v = ℓ
        · omega
        · have hw : width ℓ v q (startRow ℓ p m) = q + 2 := by
            unfold width; rw [if_neg (by omega), if_neg (by omega)]
          rw [hw] at hG
          have := (interval_B hv hq β hβ hG (by omega) ho.le (fun i hi => ih' i hi)).2.1 i hi
          rw [hc]; exact this
  -- 後ろ向き：第 c_m 列以降は全て零
  have bwd : ∀ k, k ≤ nI → ∀ c, startCol ℓ p (nI - k) ≤ c → X c = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ c hc
      funext i
      simp only [Nat.sub_zero] at hc
      by_cases hci : c = startCol ℓ p nI
      · subst hci
        by_cases hi : (i : ℕ) < startRow ℓ p nI
        · exact fwd nI le_rfl i hi
        · apply hout
          have := Nat.div_add_mod (nI * p) ℓ
          unfold startCol startRow at *
          nlinarith [Nat.mul_comm ℓ (nI * p / ℓ)]
      · apply hout
        have h1 := Nat.div_add_mod (nI * p) ℓ
        have h2 : nI * p % ℓ < ℓ := Nat.mod_lt _ hℓ
        have h3 : startCol ℓ p nI + 1 ≤ c := by omega
        unfold startCol at h3
        nlinarith [Nat.mul_comm ℓ (nI * p / ℓ)]
    | succ k ih =>
      intro hk c hc
      set m := nI - (k + 1) with hm
      have hm1 : nI - k = m + 1 := by omega
      have ih' := ih (by omega)
      rw [hm1] at ih'
      by_cases hcn : startCol ℓ p (m + 1) ≤ c
      · exact ih' c hcn
      · push Not at hcn
        obtain ⟨G, hG⟩ := hcond m (by omega)
        have ho : startRow ℓ p m < ℓ := Nat.mod_lt _ hℓ
        have hY0 := fwd m (by omega)
        obtain ⟨hA, hB⟩ := next_start (q := q) (m := m) hℓ hv
        rw [← hp] at hA hB
        obtain ⟨t, rfl⟩ : ∃ t, c = startCol ℓ p m + t := ⟨c - startCol ℓ p m, by omega⟩
        by_cases hlt : startRow ℓ p m + v < ℓ
        · obtain ⟨hcol, -⟩ := hA hlt
          rw [hcol] at hcn ih'
          have htq : t < q := by omega
          by_cases h0 : startRow ℓ p m + v = 0
          · have hw : width ℓ v q (startRow ℓ p m) = q := by unfold width; rw [if_pos h0]
            rw [hw] at hG
            exact interval_zero hv hq β hβ hG t htq
          · have hw : width ℓ v q (startRow ℓ p m) = q + 1 := by
              unfold width; rw [if_neg h0, if_pos hlt.le]
            rw [hw] at hG
            have hA' := interval_A hv hq β hβ hG hlt.le (fun i hi => hY0 i hi)
            have hYq : (fun t => X (startCol ℓ p m + t)) q = 0 := ih' _ le_rfl
            rcases Nat.eq_zero_or_pos t with ht0 | ht0
            · subst ht0; exact hA'.2.2 hYq
            · exact hA'.1 t ht0 htq
        · obtain ⟨hcol, -⟩ := hB (by omega)
          rw [hcol] at hcn ih'
          have htq : t ≤ q := by omega
          by_cases heq : startRow ℓ p m + v = ℓ
          · have hw : width ℓ v q (startRow ℓ p m) = q + 1 := by
              unfold width; rw [if_neg (by omega), if_pos (by omega)]
            rw [hw] at hG
            have hA' := interval_A hv hq β hβ hG (by omega) (fun i hi => hY0 i hi)
            have hYq : (fun t => X (startCol ℓ p m + t)) q = 0 := by
              funext i; exact hA'.2.1 i (by omega)
            rcases Nat.eq_zero_or_pos t with ht0 | ht0
            · subst ht0; exact hA'.2.2 hYq
            · rcases Nat.lt_or_ge t q with h1 | h1
              · exact hA'.1 t ht0 h1
              · have : t = q := le_antisymm htq h1
                subst this; exact hYq
          · have hw : width ℓ v q (startRow ℓ p m) = q + 2 := by
              unfold width; rw [if_neg (by omega), if_neg (by omega)]
            rw [hw] at hG
            have hB' := interval_B hv hq β hβ hG (by omega) ho.le (fun i hi => hY0 i hi)
            have hYq1 : (fun t => X (startCol ℓ p m + t)) (q + 1) = 0 := ih' _ le_rfl
            have h01 := hB'.2.2 hYq1
            rcases Nat.lt_or_ge t 2 with h2 | h2
            · interval_cases t
              · exact h01.1
              · exact h01.2
            · exact hB'.1 t h2 htq
  intro c
  have := bwd nI le_rfl c
  simp [startCol] at this
  exact this

/-! ## 評価の形での結論 -/

/-- 区間の理想的な検査の多項式 `F(T) = Σ_{t<w} T^t X_{c+t}`。 -/
noncomputable def Fpoly {ℓ : ℕ} (X : ℕ → Fin ℓ → K) (c w : ℕ) : Fin ℓ → K[X] :=
  fun i => ∑ t ∈ Finset.range w, C (X (c + t) i) * Polynomial.X ^ t

theorem Fpoly_coeff {ℓ : ℕ} (X : ℕ → Fin ℓ → K) (c w : ℕ) (i : Fin ℓ) (k : ℕ) :
    (Fpoly X c w i).coeff k = if k < w then X (c + k) i else 0 := by
  classical
  simp only [Fpoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

/-- **評価の形の区間定理。** `det J = c ∏ (T - t_i)`（相異なる根）で各根の左核が `ζ_i` で
張られるとき、各区間で全ての `i` について `ζ_i ⬝ F_m(t_i) = 0`、かつ覆われないマスが零なら、
全ての列は零。 -/
theorem strip_zero_of_eval {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) {ι : Type*} [Fintype ι] (t : ι → K) (ht : Function.Injective t)
    (c : K) (hc : c ≠ 0) (hdet : (Jmat ℓ v q hv β).det = C c * ∏ i, (Polynomial.X - C (t i)))
    (ζ : ι → Fin ℓ → K)
    (hζ : ∀ i, ζ i ᵥ* ((Jmat ℓ v q hv β).map (eval (t i))) = 0)
    (hker : ∀ i (x : Fin ℓ → K), x ᵥ* ((Jmat ℓ v q hv β).map (eval (t i))) = 0 →
      ∃ a : K, x = a • ζ i)
    (X : ℕ → Fin ℓ → K) (nI : ℕ)
    (hcheck : ∀ m, m < nI → ∀ i, ζ i ⬝ᵥ (fun k => (Fpoly X (startCol ℓ (q * ℓ + v) m)
      (width ℓ v q (startRow ℓ (q * ℓ + v) m)) k).eval (t i)) = 0)
    (hout : ∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) :
    ∀ c, X c = 0 := by
  refine strip_zero hv hq β hβ X nI (fun m hm => ?_) hout
  obtain ⟨G, hG⟩ := (kernel_eval_iff_factor _ t ht c hc hdet ζ hζ hker _).mp (hcheck m hm)
  refine ⟨G, fun i k => ?_⟩
  rw [← hG, Fpoly_coeff]

end RectangularH3.DuetU2
