import DuetU2.TangentLimit
import Mathlib.Tactic.LinearCombination

/-!
# 第7.77節 補題7.33 の極限形

点 `t ∈ ι` に番号 `blk t`（第一辺の基底番号）と、その番号の「次」`nxt (blk t)` を与え、
`x_t = e_{blk t} + δ (s_t e_{nxt} + θ V_t)`、`δ = ε^N`、`θ = ε`（`N ≥ 2`、まず `δ`、次に `θ` を零へ）とする。
次の五種の列を使う（いずれも実際の接ベクトルの多項式結合）。
* `S1`：`x_t ⊗ y_t ⊗ γ`、極限 `e_{blk t} ⊗ y_t ⊗ γ`。
* `S2`：`x_t ⊗ β ⊗ z_t`、極限 `e_{blk t} ⊗ β ⊗ z_t`。
* `T3`：`u ⊗ y_t ⊗ z_t`（第一因子を動かす列、通常列を含む）。
* `DQ`：差商の結合 `Σ_{u,j} w_{u j} (x_j ⊗ y_j ⊗ z_u - x_u ⊗ y_j ⊗ z_u)/(δ (s_j - s_u))`、
  極限 `Σ w_{u j} e_{nxt} ⊗ y_j ⊗ z_u`（`j = u` では第一因子を `e_{nxt}` へ動かす列）。
* `Rel`：`ε^0` の項が打ち消し合う関係（論文の (54) を `θ` で割った列と (55)）。
  極限 `-Σ_{u ≠ j} w_{u j} (V_j - V_u)/(s_j - s_u) ⊗ y_j ⊗ z_u`。
これらの極限が全空間を張れば `ComplexSpanD a b c |ι|`（`lemma733_limit`）。
論文の補題7.33 の「商 `⊕ V_g / im O_g` を張る」条件は、この極限の張る空間の計算に当たる。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/-- 単位ベクトル。 -/
def ev (i : Fin a) : Fin a → ℂ := fun i' => if i' = i then 1 else 0

variable (blk : ι → Fin a) (nxt : Fin a → Fin a) (s : ι → ℂ) (Vx : ι → Fin a → ℂ)
  (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (N : ℕ)

/-- 点の第一因子（`ε` の多項式）。 -/
noncomputable def XP (t : ι) : Fin a → ℂ[X] :=
  fun i => C (ev (blk t) i) + X ^ N * (C (s t * ev (nxt (blk t)) i) + X * C (Vx t i))

/-- 接ベクトルの多項式結合。 -/
noncomputable def tanP (U : ι → Fin a → ℂ[X]) (Vv : ι → Fin b → ℂ[X]) (W : ι → Fin c → ℂ[X]) :
    Fin a × Fin b × Fin c → ℂ[X] :=
  fun ijk => ∑ t, (U t ijk.1 * (C (y t ijk.2.1) * C (z t ijk.2.2)) +
    XP blk nxt s Vx N t ijk.1 * (Vv t ijk.2.1 * C (z t ijk.2.2)) +
    XP blk nxt s Vx N t ijk.1 * (C (y t ijk.2.1) * W t ijk.2.2))

variable {blk nxt s Vx y z N}

theorem tanP_add (U U' : ι → Fin a → ℂ[X]) (Vv Vv' : ι → Fin b → ℂ[X]) (W W' : ι → Fin c → ℂ[X]) :
    tanP blk nxt s Vx y z N (U + U') (Vv + Vv') (W + W') =
      tanP blk nxt s Vx y z N U Vv W + tanP blk nxt s Vx y z N U' Vv' W' := by
  funext ijk; simp only [tanP, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem tanP_smul (q : ℂ[X]) (U : ι → Fin a → ℂ[X]) (Vv : ι → Fin b → ℂ[X]) (W : ι → Fin c → ℂ[X]) :
    tanP blk nxt s Vx y z N (q • U) (q • Vv) (q • W) = q • tanP blk nxt s Vx y z N U Vv W := by
  funext ijk; simp only [tanP, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem tanP_zero : tanP blk nxt s Vx y z N 0 0 0 = 0 := by
  funext ijk; simp [tanP]

theorem tanP_sum {κ : Type*} (S : Finset κ) (U : κ → ι → Fin a → ℂ[X]) (Vv : κ → ι → Fin b → ℂ[X])
    (W : κ → ι → Fin c → ℂ[X]) :
    tanP blk nxt s Vx y z N (∑ k ∈ S, U k) (∑ k ∈ S, Vv k) (∑ k ∈ S, W k) =
      ∑ k ∈ S, tanP blk nxt s Vx y z N (U k) (Vv k) (W k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tanP_zero]
  | insert k S hk ih => simp only [sum_insert hk, tanP_add, ih]

/-- 一点だけの係数。 -/
noncomputable def single1 {n : ℕ} (t0 : ι) (f : Fin n → ℂ[X]) : ι → Fin n → ℂ[X] := fun t => if t = t0 then f else 0

theorem tanP_single3 (t0 : ι) (u : Fin a → ℂ[X]) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (single1 t0 u) 0 0 ijk = u ijk.1 * (C (y t0 ijk.2.1) * C (z t0 ijk.2.2)) := by
  simp only [tanP, single1, Pi.zero_apply, mul_zero, zero_mul, add_zero]
  rw [sum_eq_single t0 (fun t _ ht => by simp [ht]) (by simp)]; simp

theorem tanP_single2 (t0 : ι) (β : Fin b → ℂ[X]) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N 0 (single1 t0 β) 0 ijk =
      XP blk nxt s Vx N t0 ijk.1 * (β ijk.2.1 * C (z t0 ijk.2.2)) := by
  simp only [tanP, single1, Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
  rw [sum_eq_single t0 (fun t _ ht => by simp [ht]) (by simp)]; simp

theorem tanP_single1 (t0 : ι) (γ : Fin c → ℂ[X]) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N 0 0 (single1 t0 γ) ijk =
      XP blk nxt s Vx N t0 ijk.1 * (C (y t0 ijk.2.1) * γ ijk.2.2) := by
  simp only [tanP, single1, Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
  rw [sum_eq_single t0 (fun t _ ht => by simp [ht]) (by simp)]; simp

theorem XP_sub (t t' : ι) (hb : blk t = blk t') (i : Fin a) :
    XP blk nxt s Vx N t i - XP blk nxt s Vx N t' i =
      X ^ N * (C ((s t - s t') * ev (nxt (blk t)) i) + X * C (Vx t i - Vx t' i)) := by
  simp only [XP, hb, C_sub, C_mul, sub_mul]; ring

/-! ### 差商の対 -/

/-- 対 `(u, j)` の差商の係数（`j = u` は第一因子を `e_{nxt}` へ）。 -/
noncomputable def pairU (wm : ι → ι → ℂ) (u j : ι) : ι → Fin a → ℂ[X] :=
  if j = u then single1 u (fun i => C (wm u u) * X ^ N * C (ev (nxt (blk u)) i)) else 0
noncomputable def pairV (wm : ι → ι → ℂ) (u j : ι) : ι → Fin b → ℂ[X] :=
  if j = u then 0 else single1 u (fun k => -(C (wm u j / (s j - s u)) * C (y j k)))
noncomputable def pairW (wm : ι → ι → ℂ) (u j : ι) : ι → Fin c → ℂ[X] :=
  if j = u then 0 else single1 j (fun k => C (wm u j / (s j - s u)) * C (z u k))

/-- 差商の係数の条件：`w_{u j} ≠ 0`（`j ≠ u`）なら同じ番号で傾きが異なる。 -/
def WmOK (blk : ι → Fin a) (s : ι → ℂ) (wm : ι → ι → ℂ) : Prop :=
  ∀ u j, j ≠ u → wm u j ≠ 0 → blk j = blk u ∧ s j ≠ s u

/-- 対の極限の二つの部分。 -/
noncomputable def pair0 (blk : ι → Fin a) (nxt : Fin a → Fin a) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (wm : ι → ι → ℂ) (u j : ι) : Fin a × Fin b × Fin c → ℂ :=
  fun ijk => wm u j * (ev (nxt (blk j)) ijk.1 * (y j ijk.2.1 * z u ijk.2.2))
noncomputable def pair1 (s : ι → ℂ) (Vx : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (wm : ι → ι → ℂ) (u j : ι) : Fin a × Fin b × Fin c → ℂ :=
  fun ijk => if j = u then 0 else
    wm u j / (s j - s u) * ((Vx j ijk.1 - Vx u ijk.1) * (y j ijk.2.1 * z u ijk.2.2))

theorem tanP_pair (wm : ι → ι → ℂ) (hwm : WmOK blk s wm) (u j : ι) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (pairU (blk := blk) (nxt := nxt) (N := N) wm u j)
      (pairV (s := s) (y := y) wm u j) (pairW (s := s) (z := z) wm u j) ijk =
      X ^ N * (C (pair0 blk nxt y z wm u j ijk) + X * C (pair1 s Vx y z wm u j ijk)) := by
  by_cases hju : j = u
  · subst hju
    simp only [pairU, pairV, pairW, if_true, pair0, pair1]
    rw [tanP_single3]; simp only [C_mul, C_0, mul_zero, add_zero]; ring
  · simp only [pairU, pairV, pairW, hju, if_false, pair0, pair1]
    have e : tanP blk nxt s Vx y z N 0 (single1 u (fun k => -(C (wm u j / (s j - s u)) * C (y j k))))
        (single1 j (fun k => C (wm u j / (s j - s u)) * C (z u k))) ijk =
        tanP blk nxt s Vx y z N 0 (single1 u (fun k => -(C (wm u j / (s j - s u)) * C (y j k)))) 0 ijk +
        tanP blk nxt s Vx y z N 0 0 (single1 j (fun k => C (wm u j / (s j - s u)) * C (z u k))) ijk := by
      rw [← Pi.add_apply (tanP blk nxt s Vx y z N 0 _ 0), ← tanP_add]; simp
    rw [e, tanP_single2, tanP_single1]
    by_cases hw : wm u j = 0
    · simp [hw]
    · obtain ⟨hb, hs⟩ := hwm u j hju hw
      have hsu : s j - s u ≠ 0 := sub_ne_zero.mpr hs
      have hx := XP_sub (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (N := N) j u hb ijk.1
      have : XP blk nxt s Vx N u ijk.1 * (-(C (wm u j / (s j - s u)) * C (y j ijk.2.1)) * C (z u ijk.2.2)) +
          XP blk nxt s Vx N j ijk.1 * (C (y j ijk.2.1) * (C (wm u j / (s j - s u)) * C (z u ijk.2.2))) =
          (XP blk nxt s Vx N j ijk.1 - XP blk nxt s Vx N u ijk.1) *
            (C (wm u j / (s j - s u)) * (C (y j ijk.2.1) * C (z u ijk.2.2))) := by ring
      rw [this, hx]
      have hc : C (wm u j / (s j - s u)) * C (s j - s u) = C (wm u j) := by
        rw [← C_mul, div_mul_cancel₀ _ hsu]
      simp only [C_mul, C_sub] at hc ⊢
      rw [hb]
      linear_combination (X ^ N * (C (ev (nxt (blk u)) ijk.1) * (C (y j ijk.2.1) * C (z u ijk.2.2)))) * hc

/-! ### 関係の列 -/

/-- `x_t = e_{blk t} + ε^N R_t`。 -/
noncomputable def RP (t : ι) : Fin a → ℂ[X] :=
  fun i => C (s t * ev (nxt (blk t)) i) + X * C (Vx t i)

theorem XP_eq (t : ι) (i : Fin a) :
    XP blk nxt s Vx N t i = C (ev (blk t) i) + X ^ N * RP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) t i := rfl

theorem XP_eval0 (hN : 1 ≤ N) (t : ι) (i : Fin a) : (XP blk nxt s Vx N t i).eval 0 = ev (blk t) i := by
  simp [XP, zero_pow (by omega : N ≠ 0)]

/-- 三つの和の接ベクトル（`T3` 部分、`S2` 部分、`S1` 部分）。 -/
theorem tanP_sum3 (lam : ι → Fin a → ℂ) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (∑ α, single1 α (fun i => C (lam α i))) 0 0 ijk =
      C (∑ α, lam α ijk.1 * (y α ijk.2.1 * z α ijk.2.2)) := by
  have := congrFun (tanP_sum (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y) (z := z) (N := N)
    univ (fun α => single1 α (fun i => C (lam α i))) (fun _ => 0) (fun _ => 0)) ijk
  simp only [sum_const_zero, Finset.sum_apply] at this
  rw [this, map_sum]
  simp only [tanP_single3, map_mul]

theorem tanP_sum2 (β : ι → Fin b → ℂ) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N 0 (∑ j, single1 j (fun k => C (β j k))) 0 ijk =
      C (∑ j, ev (blk j) ijk.1 * (β j ijk.2.1 * z j ijk.2.2)) +
        X ^ N * ∑ j, RP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) j ijk.1 *
          (C (β j ijk.2.1) * C (z j ijk.2.2)) := by
  have := congrFun (tanP_sum (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y) (z := z) (N := N)
    univ (fun _ => 0) (fun j => single1 j (fun k => C (β j k))) (fun _ => 0)) ijk
  simp only [sum_const_zero, Finset.sum_apply] at this
  rw [this, map_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun _ _ => ?_)
  rw [tanP_single2, XP_eq]; simp only [map_mul]; ring

theorem tanP_sum1 (γ : ι → Fin c → ℂ) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N 0 0 (∑ j, single1 j (fun l => C (γ j l))) ijk =
      C (∑ j, ev (blk j) ijk.1 * (y j ijk.2.1 * γ j ijk.2.2)) +
        X ^ N * ∑ j, RP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) j ijk.1 *
          (C (y j ijk.2.1) * C (γ j ijk.2.2)) := by
  have := congrFun (tanP_sum (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y) (z := z) (N := N)
    univ (fun _ => 0) (fun _ => 0) (fun j => single1 j (fun l => C (γ j l)))) ijk
  simp only [sum_const_zero, Finset.sum_apply] at this
  rw [this, map_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun _ _ => ?_)
  rw [tanP_single1, XP_eq]; simp only [map_mul]; ring

theorem tanP_pairs (wm : ι → ι → ℂ) (hwm : WmOK blk s wm) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (∑ uj : ι × ι, pairU (blk := blk) (nxt := nxt) (N := N) wm uj.1 uj.2)
      (∑ uj : ι × ι, pairV (s := s) (y := y) wm uj.1 uj.2)
      (∑ uj : ι × ι, pairW (s := s) (z := z) wm uj.1 uj.2) ijk =
      X ^ N * (C (∑ uj : ι × ι, pair0 blk nxt y z wm uj.1 uj.2 ijk) +
        X * C (∑ uj : ι × ι, pair1 s Vx y z wm uj.1 uj.2 ijk)) := by
  rw [tanP_sum, Finset.sum_apply, map_sum, map_sum, mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl (fun uj _ => by rw [tanP_pair wm hwm])

/-! ### 点の付け替えと極限原理 -/

/-- 点の添字が一般の有限型の接写像。 -/
noncomputable def tanMapI (x : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) :
    ((ι → Fin a → ℂ) × (ι → Fin b → ℂ) × (ι → Fin c → ℂ)) →ₗ[ℂ] (Fin a × Fin b × Fin c → ℂ) where
  toFun uvw := fun ijk => ∑ t, (uvw.1 t ijk.1 * (y t ijk.2.1 * z t ijk.2.2) +
    x t ijk.1 * (uvw.2.1 t ijk.2.1 * z t ijk.2.2) + x t ijk.1 * (y t ijk.2.1 * uvw.2.2 t ijk.2.2))
  map_add' p q := by
    funext ijk; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  map_smul' r p := by
    funext ijk; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)

theorem complexSpan_of_rangeI (x : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (h : LinearMap.range (tanMapI x y z) = ⊤) : ComplexSpanD a b c (Fintype.card ι) := by
  set e := Fintype.equivFin ι
  refine ⟨fun t => x (e.symm t), fun t => y (e.symm t), fun t => z (e.symm t), fun T => ?_⟩
  obtain ⟨uvw, huvw⟩ := (LinearMap.range_eq_top.mp h) (fun ijk => T ijk.1 ijk.2.1 ijk.2.2)
  refine ⟨fun t => uvw.1 (e.symm t), fun t => uvw.2.1 (e.symm t), fun t => uvw.2.2 (e.symm t),
    fun i j k => ?_⟩
  have := congrFun huvw (i, j, k)
  simp only [tanMapI, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [← this]
  exact (Equiv.sum_comp e.symm (fun t => uvw.1 t i * (y t j * z t k) +
    x t i * (uvw.2.1 t j * z t k) + x t i * (y t j * uvw.2.2 t k))).symm

/-- 一般の多項式結合の極限原理（`tanP` 版）。 -/
theorem complexSpan_of_tanP {κ : Type*} [Fintype κ] (U : κ → ι → Fin a → ℂ[X])
    (Vv : κ → ι → Fin b → ℂ[X]) (W : κ → ι → Fin c → ℂ[X]) (V' : κ → Fin a × Fin b × Fin c → ℂ[X])
    (e : κ → ℕ) (hV : ∀ k ijk, tanP blk nxt s Vx y z N (U k) (Vv k) (W k) ijk = X ^ e k * V' k ijk)
    (hspan : span ℂ (Set.range fun k => fun ijk => (V' k ijk).eval 0) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  obtain ⟨ε, -, -, hε⟩ := exists_finrank_span_ge_of_limit
    (fun k ijk => tanP blk nxt s Vx y z N (U k) (Vv k) (W k) ijk) V' e hV ∅
  set x : ι → Fin a → ℂ := fun t i => (XP blk nxt s Vx N t i).eval ε
  apply complexSpan_of_rangeI x y z
  have hsub : span ℂ (Set.range fun k => fun ijk =>
      (tanP blk nxt s Vx y z N (U k) (Vv k) (W k) ijk).eval ε) ≤ LinearMap.range (tanMapI x y z) := by
    rw [span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨(fun t i => (U k t i).eval ε, fun t j => (Vv k t j).eval ε, fun t l => (W k t l).eval ε), ?_⟩
    funext ijk
    simp only [tanMapI, LinearMap.coe_mk, AddHom.coe_mk, tanP, eval_finsetSum, eval_add, eval_mul,
      eval_C, x]
  have hfull : finrank ℂ (Fin a × Fin b × Fin c → ℂ) ≤ finrank ℂ (LinearMap.range (tanMapI x y z)) := by
    have h1 : finrank ℂ (span ℂ (Set.range fun k => fun ijk => (V' k ijk).eval 0)) =
        finrank ℂ (Fin a × Fin b × Fin c → ℂ) := by rw [hspan, finrank_top]
    rw [← h1]
    exact hε.trans (Submodule.finrank_mono hsub)
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hfull)

theorem tanP_split3 (U : ι → Fin a → ℂ[X]) (Vv : ι → Fin b → ℂ[X]) (W : ι → Fin c → ℂ[X]) :
    tanP blk nxt s Vx y z N U Vv W =
      tanP blk nxt s Vx y z N U 0 0 + tanP blk nxt s Vx y z N 0 Vv 0 + tanP blk nxt s Vx y z N 0 0 W := by
  funext ijk; simp only [tanP, Pi.add_apply, Pi.zero_apply, zero_mul, mul_zero, add_zero, zero_add,
    ← sum_add_distrib]

/-! ### 補題7.33 の極限形 -/

/-- 関係の列の係数。 -/
noncomputable def relU (lam : ι → Fin a → ℂ) (wm : ι → ι → ℂ) : ι → Fin a → ℂ[X] :=
  (X ^ N : ℂ[X]) • (∑ α, single1 α (fun i => C (lam α i))) +
    (-1 : ℂ[X]) • ∑ uj : ι × ι, pairU (blk := blk) (nxt := nxt) (N := N) wm uj.1 uj.2
noncomputable def relV (β : ι → Fin b → ℂ) (wm : ι → ι → ℂ) : ι → Fin b → ℂ[X] :=
  (-(X ^ N) : ℂ[X]) • (∑ j, single1 j (fun k => C (β j k))) +
    (-1 : ℂ[X]) • ∑ uj : ι × ι, pairV (s := s) (y := y) wm uj.1 uj.2
noncomputable def relW (γ : ι → Fin c → ℂ) (wm : ι → ι → ℂ) : ι → Fin c → ℂ[X] :=
  (-(X ^ N) : ℂ[X]) • (∑ j, single1 j (fun l => C (γ j l))) +
    (-1 : ℂ[X]) • ∑ uj : ι × ι, pairW (s := s) (z := z) wm uj.1 uj.2

/-- 関係の列の余り。 -/
noncomputable def relE (γ : ι → Fin c → ℂ) (β : ι → Fin b → ℂ) (ijk : Fin a × Fin b × Fin c) : ℂ[X] :=
  (∑ j, RP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) j ijk.1 * (C (y j ijk.2.1) * C (γ j ijk.2.2))) +
    ∑ j, RP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) j ijk.1 * (C (β j ijk.2.1) * C (z j ijk.2.2))

/-- 打ち消しの条件。 -/
def RelOK (blk : ι → Fin a) (nxt : Fin a → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (lam : ι → Fin a → ℂ) (γ : ι → Fin c → ℂ) (β : ι → Fin b → ℂ) (wm : ι → ι → ℂ) : Prop :=
  ∀ ijk : Fin a × Fin b × Fin c,
    (∑ α, lam α ijk.1 * (y α ijk.2.1 * z α ijk.2.2)) -
      (∑ j, ev (blk j) ijk.1 * (β j ijk.2.1 * z j ijk.2.2)) -
      (∑ j, ev (blk j) ijk.1 * (y j ijk.2.1 * γ j ijk.2.2)) -
      (∑ uj : ι × ι, pair0 blk nxt y z wm uj.1 uj.2 ijk) = 0

theorem tanP_lin4 (q1 q2 q3 q4 : ℂ[X]) (A3 PU : ι → Fin a → ℂ[X]) (B PV : ι → Fin b → ℂ[X])
    (G PW : ι → Fin c → ℂ[X]) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (q1 • A3 + q4 • PU) (q2 • B + q4 • PV) (q3 • G + q4 • PW) ijk =
      q1 * tanP blk nxt s Vx y z N A3 0 0 ijk + q2 * tanP blk nxt s Vx y z N 0 B 0 ijk +
        q3 * tanP blk nxt s Vx y z N 0 0 G ijk + q4 * tanP blk nxt s Vx y z N PU PV PW ijk := by
  simp only [tanP, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem tanP_rel (hN : 1 ≤ N) (lam : ι → Fin a → ℂ) (γ : ι → Fin c → ℂ) (β : ι → Fin b → ℂ)
    (wm : ι → ι → ℂ) (hwm : WmOK blk s wm) (hrel : RelOK blk nxt y z lam γ β wm)
    (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (relU (blk := blk) (nxt := nxt) (N := N) lam wm)
      (relV (s := s) (y := y) (N := N) β wm) (relW (s := s) (z := z) (N := N) γ wm) ijk =
      X ^ (N + 1) * (-(X ^ (N - 1) * relE (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y)
        (z := z) γ β ijk) - C (∑ uj : ι × ι, pair1 s Vx y z wm uj.1 uj.2 ijk)) := by
  unfold relU relV relW
  rw [tanP_lin4, tanP_sum3, tanP_sum2, tanP_sum1, tanP_pairs wm hwm]
  have h := hrel ijk
  have hC : C (∑ α, lam α ijk.1 * (y α ijk.2.1 * z α ijk.2.2)) =
      C (∑ j, ev (blk j) ijk.1 * (β j ijk.2.1 * z j ijk.2.2)) +
        C (∑ j, ev (blk j) ijk.1 * (y j ijk.2.1 * γ j ijk.2.2)) +
        C (∑ uj : ι × ι, pair0 blk nxt y z wm uj.1 uj.2 ijk) := by
    rw [← map_add, ← map_add]; congr 1; linear_combination h
  rw [hC]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [relE, show M + 1 - 1 = M by omega]
  ring

/-- **補題7.33 の極限形。** 五種の列の極限が全空間を張れば `S_r`（`ComplexSpanD`）が成り立つ。 -/
theorem lemma733_limit (hN : 2 ≤ N)
    {κ1 κ2 κ3 κ4 κ5 : Type*} [Fintype κ1] [Fintype κ2] [Fintype κ3] [Fintype κ4] [Fintype κ5]
    (t1 : κ1 → ι) (γ1 : κ1 → Fin c → ℂ) (t2 : κ2 → ι) (β2 : κ2 → Fin b → ℂ)
    (t3 : κ3 → ι) (u3 : κ3 → Fin a → ℂ)
    (wm4 : κ4 → ι → ι → ℂ) (h4 : ∀ k, WmOK blk s (wm4 k))
    (wm5 : κ5 → ι → ι → ℂ) (h5 : ∀ k, WmOK blk s (wm5 k)) (lam5 : κ5 → ι → Fin a → ℂ)
    (γ5 : κ5 → ι → Fin c → ℂ) (β5 : κ5 → ι → Fin b → ℂ)
    (hrel : ∀ k, RelOK blk nxt y z (lam5 k) (γ5 k) (β5 k) (wm5 k))
    (hspan : span ℂ (Set.range (Sum.elim (fun k ijk => ev (blk (t1 k)) ijk.1 * (y (t1 k) ijk.2.1 * γ1 k ijk.2.2))
      (Sum.elim (fun k ijk => ev (blk (t2 k)) ijk.1 * (β2 k ijk.2.1 * z (t2 k) ijk.2.2))
      (Sum.elim (fun k ijk => u3 k ijk.1 * (y (t3 k) ijk.2.1 * z (t3 k) ijk.2.2))
      (Sum.elim (fun k ijk => ∑ uj : ι × ι, pair0 blk nxt y z (wm4 k) uj.1 uj.2 ijk)
        (fun k ijk => -∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk)))) :
        κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → Fin a × Fin b × Fin c → ℂ)) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  let U : κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → ι → Fin a → ℂ[X] :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun k => single1 (t3 k) (fun i => C (u3 k i)))
      (Sum.elim (fun k => ∑ uj : ι × ι, pairU (blk := blk) (nxt := nxt) (N := N) (wm4 k) uj.1 uj.2)
        (fun k => relU (blk := blk) (nxt := nxt) (N := N) (lam5 k) (wm5 k)))))
  let Vv : κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → ι → Fin b → ℂ[X] :=
    Sum.elim (fun _ => 0) (Sum.elim (fun k => single1 (t2 k) (fun j => C (β2 k j))) (Sum.elim (fun _ => 0)
      (Sum.elim (fun k => ∑ uj : ι × ι, pairV (s := s) (y := y) (wm4 k) uj.1 uj.2)
        (fun k => relV (s := s) (y := y) (N := N) (β5 k) (wm5 k)))))
  let W : κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → ι → Fin c → ℂ[X] :=
    Sum.elim (fun k => single1 (t1 k) (fun l => C (γ1 k l))) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (Sum.elim (fun k => ∑ uj : ι × ι, pairW (s := s) (z := z) (wm4 k) uj.1 uj.2)
        (fun k => relW (s := s) (z := z) (N := N) (γ5 k) (wm5 k)))))
  let e : κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => N) (fun _ => N + 1))))
  let V' : κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → Fin a × Fin b × Fin c → ℂ[X] :=
    Sum.elim (fun k ijk => tanP blk nxt s Vx y z N 0 0 (single1 (t1 k) (fun l => C (γ1 k l))) ijk)
      (Sum.elim (fun k ijk => tanP blk nxt s Vx y z N 0 (single1 (t2 k) (fun j => C (β2 k j))) 0 ijk)
      (Sum.elim (fun k ijk => tanP blk nxt s Vx y z N (single1 (t3 k) (fun i => C (u3 k i))) 0 0 ijk)
      (Sum.elim (fun k ijk => C (∑ uj : ι × ι, pair0 blk nxt y z (wm4 k) uj.1 uj.2 ijk) +
          X * C (∑ uj : ι × ι, pair1 s Vx y z (wm4 k) uj.1 uj.2 ijk))
        (fun k ijk => -(X ^ (N - 1) * relE (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y)
          (z := z) (γ5 k) (β5 k) ijk) - C (∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk)))))
  refine complexSpan_of_tanP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y) (z := z) (N := N)
    U Vv W V' e (fun k ijk => ?_) ?_
  · rcases k with k | k | k | k | k
    · simp [U, Vv, W, e, V']
    · simp [U, Vv, W, e, V']
    · simp [U, Vv, W, e, V']
    · exact tanP_pairs (wm4 k) (h4 k) ijk
    · exact tanP_rel (by omega) (lam5 k) (γ5 k) (β5 k) (wm5 k) (h5 k) (hrel k) ijk
  · convert hspan using 3
    funext k ijk
    rcases k with k | k | k | k | k
    · simp only [V', Sum.elim_inl]
      rw [tanP_single1, eval_mul, XP_eval0 (by omega)]; simp
    · simp only [V', Sum.elim_inr, Sum.elim_inl]
      rw [tanP_single2, eval_mul, XP_eval0 (by omega)]; simp
    · simp only [V', Sum.elim_inr, Sum.elim_inl]
      rw [tanP_single3]; simp
    · simp only [V', Sum.elim_inr, Sum.elim_inl]; simp [eval_finsetSum]
    · simp only [V', Sum.elim_inr]
      simp [zero_pow (by omega : N - 1 ≠ 0), eval_finsetSum]

end RectangularH3.DuetU2

