import DuetU2.EigenConc72

/-!
# 連立系 (72)：指標の付け替えと `w = 0` の場合（第8.41節）

* `finrank_sol72_reindex`：点の指標を全単射で付け替えても解空間の次元は同じ。
* `w0_bound`：`w = 0` では `T` を第一成分に `ω ≠ 1` を掛ける対角行列とする（極限は取らない）。
  `ω` を掛けた出力の行 `N T D₀^{b_j}` の系の解は `C₀ = (ω - 1) α_0^{b_j} x_0` の系の解でもあり、
  `count72` の評価が成り立つ。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {S v : ℕ}

theorem finrank_sol72_reindex (e : ι' ≃ ι) (A Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ) :
    finrank ℂ (Sol72 S (fun i c a => A i c (e a)) (fun j c a => Out j c (e a)) b) =
      finrank ℂ (Sol72 S A Out b) := by
  let Φ : (Fin (S + 1) × ι → ℂ) ≃ₗ[ℂ] (Fin (S + 1) × ι' → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodCongr (Equiv.refl _) e)
  have hΦ : ∀ Z x, Φ Z x = Z (x.1, e x.2) := fun Z x => rfl
  have hmap : (Sol72 S A Out b).map Φ.toLinearMap =
      Sol72 S (fun i c a => A i c (e a)) (fun j c a => Out j c (e a)) b := by
    ext W
    have key : ∀ Z : Fin (S + 1) × ι → ℂ, (Φ Z ∈ Sol72 S (fun i c a => A i c (e a))
        (fun j c a => Out j c (e a)) b ↔ Z ∈ Sol72 S A Out b) := by
      intro Z
      rw [mem_sol72_iff, mem_sol72_iff]
      simp only [hΦ]
      have hs : ∀ (j : Fin (S + 1)) (g : ι → ℂ), ∑ a, Z (j, e a) * g (e a) = ∑ a, Z (j, a) * g a :=
        fun j g => Equiv.sum_comp e (fun a => Z (j, a) * g a)
      simp only [hs]
    constructor
    · rintro ⟨Z, hZ, rfl⟩; exact (key Z).mpr hZ
    · intro hW
      refine ⟨Φ.symm W, (key _).mp (by simpa using hW), by simp⟩
  rw [← hmap, LinearEquiv.finrank_map_eq]

variable {k : ℕ}

/-- `w = 0` での `T` の対角成分。 -/
def thetaW0 (ω : ℂ) : Idx k v 0 → ℂ
  | Sum.inl (i, _) => if (i : ℕ) = 0 then ω else 1
  | Sum.inr _ => 1

/-- `w = 0` での `N`。 -/
def NW0 (hw : 0 < v) (c : Fin v) (a : Idx k v 0) : ℂ := if crd hw a = c then 1 else 0

theorem w0_bound (hv : 0 < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0) (ω : ℂ) (hω : ω ≠ 1)
    (S : ℕ) (b : ℕ → ℕ) (hb : ∀ j, j < S → b j = k) :
    finrank ℂ (Sol72 S (fun i c a => NW0 hv c a * nd α αs a ^ i)
      (fun j c a => NW0 hv c a * thetaW0 ω a * nd α αs a ^ b j) b) ≤
      0 + (k * v + 0) - (b S + 1) * v := by
  classical
  have hcard : ∀ c : Fin v, Fintype.card (Fib (k := k) (w := 0) hv c) = k + 1 := by
    intro c; rw [card_Fib]; simp
  set A : ℕ → Fin v → Idx k v 0 → ℂ := fun i c a => NW0 hv c a * nd α αs a ^ i with hA
  have hAA : A = Arow hv α αs := by
    funext i c a; simp only [hA, NW0, Arow]; split_ifs <;> simp
  set κ : ℕ → Fin v → ℂ := fun j _ => (ω - 1) * α 0 ^ b j with hκ
  refine le_trans (Submodule.finrank_mono ?_) (count72 hv α hα hα0 αs hαs hαs0 (fun _ => 0) κ
    (fun j t => mul_ne_zero (sub_ne_zero.mpr hω) (pow_ne_zero _ (hα0 0))) S b (fun _ => 0) rfl
    (fun j => by simp) (fun j hj => by simp [hb j hj]; omega))
  intro Z hZ
  rw [hAA] at hZ
  rw [mem_sol72_iff] at hZ ⊢
  obtain ⟨h0, h1, h2, h3⟩ := hZ
  -- 出力の行は `A_{b_j}` の行と `C₀` の行の和
  have hr : ∀ t : Fin v, (rot hv).symm t = t := by
    intro t
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by rw [rot_val]; simp [Nat.mod_eq_of_lt t.2])
  have hsplit : ∀ (j : Fin (S + 1)) (t : Fin v),
      ∑ a, Z (j, a) * (NW0 hv t a * thetaW0 ω a * nd α αs a ^ b j) =
      ∑ a, Z (j, a) * Arow hv α αs (b j) t a + ∑ a, Z (j, a) * Orow hv (fun _ => 0) κ j t a := by
    intro j t
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← mul_add]
    congr 1
    rcases a with ⟨i, c⟩ | c
    · simp only [NW0, thetaW0, Arow, Orow, crd_inl, hκ, nd, hr]
      by_cases hc : c = t
      · subst hc
        by_cases hi : (i : ℕ) = 0
        · have hi' : i = 0 := Fin.ext hi
          subst hi'
          simp only [if_true, one_mul, Fin.val_zero]
          ring
        · have : ¬ (Sum.inl (i, c) : Idx k v 0) = Sum.inl (0, c) := by
            intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hi (by rw [h.1]; rfl)
          simp [hi, this]
      · have : ¬ (Sum.inl (i, c) : Idx k v 0) = Sum.inl (0, t) := by
          intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hc h.2
        simp [hc, this]
    · exact absurd c.2 (by omega)
  -- 前向き：区間 `j < S` は零
  have hzero : ∀ (j : ℕ) (hj : j < S) (a : Idx k v 0), Z (⟨j, by omega⟩, a) = 0 := by
    intro j
    induction j with
    | zero =>
      intro hS a
      have := fib_zero hv α hα hα0 αs hαs hαs0 (crd hv a) (fun a => Z (0, a)) 0 (k + 1)
        (by rw [hcard]) (fun i _ hi => by
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact h0 _
          · exact h1 0 i _ hi0 (by rw [show ((0 : Fin (S + 1)) : ℕ) = 0 from rfl, hb 0 hS]; omega))
        ⟨a, rfl⟩
      exact this
    | succ j ih =>
      intro hS a
      have hin : ∀ c, ∑ a, Z (⟨j + 1, by omega⟩, a) * Arow hv α αs 0 c a = 0 := by
        intro c
        have := h2 ⟨j, by omega⟩ c
        have e1 : (Fin.succ (⟨j, by omega⟩ : Fin S) : Fin (S + 1)) = ⟨j + 1, by omega⟩ := rfl
        rw [e1] at this
        rw [this]
        refine sum_eq_zero (fun a _ => ?_)
        have := ih (by omega) a
        simp only [Fin.castSucc_mk] at this ⊢
        rw [this, zero_mul]
      have := fib_zero hv α hα hα0 αs hαs hαs0 (crd hv a) (fun a => Z (⟨j + 1, by omega⟩, a)) 0 (k + 1)
        (by rw [hcard]) (fun i _ hi => by
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact hin _
          · exact h1 ⟨j + 1, by omega⟩ i _ hi0 (by rw [hb (j + 1) hS]; omega))
        ⟨a, rfl⟩
      exact this
  have hzero' : ∀ j : Fin (S + 1), (j : ℕ) < S → ∀ a, Z (j, a) = 0 := fun j hj a => by
    have := hzero j hj a; simpa using this
  -- 最後の区間の入力は零
  have hlastin : ∀ c, ∑ a, Z (Fin.last S, a) * Arow hv α αs 0 c a = 0 := by
    intro c
    rcases Nat.eq_zero_or_pos S with hS | hS
    · have := h0 c
      have e : (Fin.last S) = 0 := Fin.ext (by simp [hS])
      rw [e]; exact this
    · obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
      have := h2 (Fin.last S') c
      rw [show (Fin.last S').succ = Fin.last (S' + 1) from rfl] at this
      rw [this]
      refine sum_eq_zero (fun a _ => ?_)
      rw [hzero' _ (by simp) a, zero_mul]
  refine ⟨h0, h1, fun j c => ?_, fun c => ?_⟩
  · -- つなぎ：両辺とも零
    rw [sum_Orow, hzero' _ (by simp) _, mul_zero]
    by_cases hj : (j : ℕ) + 1 < S
    · refine sum_eq_zero (fun a _ => ?_)
      rw [hzero' _ (by simpa using hj) a, zero_mul]
    · have : j.succ = Fin.last S := Fin.ext (by simp; omega)
      rw [this]; exact hlastin c
  · -- 末端：`A_{b_S}` の行は零なので `C₀` の行も零
    have hA0 : ∑ a, Z (Fin.last S, a) * Arow hv α αs (b S) c a = 0 := by
      rcases Nat.eq_zero_or_pos (b S) with hbS | hbS
      · rw [hbS]; exact hlastin c
      · exact h1 (Fin.last S) (b S) c hbS le_rfl
    have := h3 c
    have hs := hsplit (Fin.last S) c
    rw [Fin.val_last] at hs
    rw [hs, hA0, zero_add] at this
    exact this

end RectangularH3.DuetU2
