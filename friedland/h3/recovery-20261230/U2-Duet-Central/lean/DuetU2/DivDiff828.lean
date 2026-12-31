import DuetU2.Interp828
import Mathlib.Algebra.Ring.GeomSum

/-!
# 差商の第二因子（第8.28節、第6.15節）

第8.28節：`Y_h = Σ_s c_s P_s(t_h)`、速度 `v_h = t_h^u`、対角の差商は微分値とする。このとき係数
`w_a` に対する (69) の第二因子は
  `Σ_j w_{a,j} (v_j - v_h)/(t_j - t_h) Y_j = Σ_{l=0}^{u-1} t_h^{u-1-l} c_{a-l}`（`u ≤ a + 1`）。
差商 `(t_j^u - t_h^u)/(t_j - t_h)` を等比和 `Σ_l t_j^l t_h^{u-1-l}` に直し（`divDiff_eq_geom`）、
第8.28節の恒等式 `wForm_identity` を使う（`second_factor`）。`c_s` は任意の加群の元でよい。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset

variable {F : Type*} [Field F]

open Classical in
/-- 速度 `v = t^u` の差商。対角（`x = y`）は微分値 `u y^{u-1}`。 -/
noncomputable def divDiff (u : ℕ) (x y : F) : F :=
  if x = y then (u : F) * y ^ (u - 1) else (x ^ u - y ^ u) / (x - y)

/-- 差商は等比和。 -/
theorem divDiff_eq_geom (u : ℕ) (x y : F) :
    divDiff u x y = ∑ l ∈ range u, x ^ l * y ^ (u - 1 - l) := by
  unfold divDiff
  split_ifs with hxy
  · subst hxy
    rw [Finset.sum_congr rfl (fun l hl => by
      rw [← pow_add, show l + (u - 1 - l) = u - 1 by simp at hl; omega])]
    simp
  · rw [div_eq_iff (sub_ne_zero.mpr hxy), ← geom_sum₂_mul]

variable {p : ℕ} (t : Fin p → F) (ht : Function.Injective t)
variable {M : Type*} [AddCommGroup M] [Module F M]

/-- 傾き `x` での第二ベクトル `Σ_{s<p} P_s(x) c_s`（追加点でも同じ式を使う）。 -/
noncomputable def Yat (c : ℕ → M) (x : F) : M :=
  ∑ s ∈ range p, (Pb (H0 t) p s).eval x • c s

/-- `Y_j = Σ_{s<p} P_s(t_j) c_s`。 -/
noncomputable def Yvec (c : ℕ → M) (j : Fin p) : M := Yat t c (t j)

include ht in
/-- **差商の第二因子（第8.28節）。** 評価点 `x` は任意（追加点でも成立）。 -/
theorem second_factor (c : ℕ → M) (u a : ℕ) (hu : u ≤ a + 1) (ha : a < p) (x : F) :
    ∑ j, wForm t a j • (divDiff u (t j) x • Yvec t c j) =
      ∑ l ∈ range u, x ^ (u - 1 - l) • c (a - l) := by
  classical
  have step1 : ∀ j : Fin p, wForm t a j • (divDiff u (t j) x • Yvec t c j) =
      ∑ l ∈ range u, ∑ s ∈ range p,
        (wForm t a j * (t j ^ l * (Pb (H0 t) p s).eval (t j)) * x ^ (u - 1 - l)) • c s := by
    intro j
    rw [divDiff_eq_geom, Yvec, Yat, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun j _ => step1 j), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hl' : l < u := Finset.mem_range.mp hl
  rw [Finset.sum_comm]
  have hcoef : ∀ s ∈ range p,
      ∑ j, (wForm t a j * (t j ^ l * (Pb (H0 t) p s).eval (t j)) * x ^ (u - 1 - l)) • c s =
        ((if s + l = a then (1 : F) else 0) * x ^ (u - 1 - l)) • c s := by
    intro s hs
    rw [← Finset.sum_smul, ← Finset.sum_mul,
      wForm_identity t ht s l a (Finset.mem_range.mp hs) (by omega) ha]
  rw [Finset.sum_congr rfl hcoef]
  rw [Finset.sum_eq_single (a - l)]
  · rw [if_pos (by omega), one_mul]
  · intro s _ hs
    rw [if_neg (by omega), zero_mul, zero_smul]
  · intro hn
    exact absurd (Finset.mem_range.mpr (by omega)) hn

end RectangularH3.DuetU2
