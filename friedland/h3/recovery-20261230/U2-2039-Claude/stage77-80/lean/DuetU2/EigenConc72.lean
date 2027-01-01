import DuetU2.Conc72
import DuetU2.Eigen72

/-!
# 第8.41節：固有基底での (72)

辺の部分関数 `scI`（成分 `γ c` の `(γ c, c) ↦ (γ c, c + w)`）を `Eigen72` に渡し、
固有基底 `E` で係数を取り替える。新しい行は `N_e D₀^i` と `N_e Δ D₀^{b_j}`（`N_e = N E`）で、
`D₀`・`Δ` はともに対角。次元評価は `conc72_bound` から変わらない（`eigen72_bound`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

variable {k v w : ℕ}

/-- 辺の部分関数。 -/
def scI (hw : w < v) (γ : Fin v → Fin (k + 1)) : Idx k v w → Option (Idx k v w)
  | Sum.inl (i, c) => if γ c = i then some (Sum.inl (i, rot hw c)) else none
  | Sum.inr _ => none

theorem nd_scI (hw : w < v) (γ : Fin v → Fin (k + 1)) (α : Fin (k + 1) → ℂ) (αs : ℂ)
    {a b : Idx k v w} (h : scI hw γ a = some b) : nd α αs b = nd α αs a := by
  rcases a with ⟨i, c⟩ | c
  · simp only [scI] at h
    split_ifs at h
    cases h; rfl
  · simp [scI] at h

theorem Em_nd (hw : w < v) (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (η : ℂ)
    (α : Fin (k + 1) → ℂ) (αs : ℂ) {b a : Idx k v w} (h : Em (scI hw γ) Δ η b a ≠ 0) :
    nd α αs b = nd α αs a := by
  by_cases hb : b = a
  · rw [hb]
  by_cases h1 : scI hw γ a = some b
  · exact nd_scI hw γ α αs h1
  by_cases h2 : sc2 (scI hw γ) a = some b
  · unfold sc2 at h2
    rcases hc : scI hw γ a with _ | c
    · rw [hc] at h2; simp at h2
    · rw [hc, Option.bind_some] at h2
      rw [nd_scI hw γ α αs h2, nd_scI hw γ α αs hc]
  · exact absurd (by simp [Em, hb, h1, h2]) h

/-- `N T` の列。 -/
theorem sum_crd_Tm (hw : w < v) (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (η : ℂ)
    (t : Fin v) (a : Idx k v w) :
    ∑ a', (if crd hw a' = t then (1 : ℂ) else 0) * Tm (scI hw γ) Δ η a' a =
      (if crd hw a = t then Δ a else 0) + (if a = edgeSrc hw γ t then η⁻¹ else 0) := by
  simp only [Tm, mul_add, sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  congr 1
  · rw [sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rcases a with ⟨i, c⟩ | c
    · simp only [scI, edgeSrc]
      by_cases hγ : γ c = i
      · rw [sum_eq_single (Sum.inl (i, rot hw c) : Idx k v w)
          (fun b _ hb => by simp [hγ, Ne.symm hb]) (by simp)]
        simp only [hγ, if_true, crd_inl]
        by_cases ht : rot hw c = t
        · subst ht; simp [hγ]
        · have : ¬ (Sum.inl (i, c) : Idx k v w) = Sum.inl (γ ((rot hw).symm t), (rot hw).symm t) := by
            intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
            exact ht (by rw [h.2]; simp)
          simp [ht, this]
      · have : ¬ (Sum.inl (i, c) : Idx k v w) = Sum.inl (γ ((rot hw).symm t), (rot hw).symm t) := by
          intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
          exact hγ (by rw [h.1, ← h.2])
        simp [hγ, this]
    · simp [scI, edgeSrc]

/-- 固有基底での `N_e = N E`。 -/
noncomputable def Ne (hw : w < v) (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (η : ℂ)
    (c : Fin v) (a : Idx k v w) : ℂ :=
  ∑ b, (if crd hw b = c then (1 : ℂ) else 0) * Em (scI hw γ) Δ η b a

theorem mulRows_Arow (hw : w < v) (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (η : ℂ)
    (α : Fin (k + 1) → ℂ) (αs : ℂ) :
    mulRows (Em (scI hw γ) Δ η)ᵀ (Arow hw α αs) =
      fun i c a => Ne hw γ Δ η c a * nd α αs a ^ i := by
  funext i c a
  simp only [mulRows, transpose_apply, Ne, Arow, sum_mul]
  refine sum_congr rfl (fun b _ => ?_)
  by_cases h : Em (scI hw γ) Δ η b a = 0
  · simp [h]
  · rw [Em_nd hw γ Δ η α αs h]; split_ifs <;> ring

theorem mulRows_OutN (hw : w < v) (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ)
    (hP : PathCond (scI hw γ) Δ) (η : ℂ) (α : Fin (k + 1) → ℂ) (αs : ℂ) (b : ℕ → ℕ) :
    mulRows (Em (scI hw γ) Δ η)ᵀ (OutN hw α αs γ Δ η b) =
      fun j c a => Ne hw γ Δ η c a * Δ a * nd α αs a ^ b j := by
  funext j c a
  simp only [mulRows, transpose_apply, OutN]
  -- `Σ_b E_{b a} (N T)_{c b} nd_b^{b_j} = nd_a^{b_j} (N T E)_{c a}`
  have h1 : ∀ x, Em (scI hw γ) Δ η x a *
      (((if crd hw x = c then Δ x else 0) + (if x = edgeSrc hw γ c then η⁻¹ else 0)) *
        nd α αs x ^ b j) =
      nd α αs a ^ b j * (Em (scI hw γ) Δ η x a *
        ∑ a', (if crd hw a' = c then (1 : ℂ) else 0) * Tm (scI hw γ) Δ η a' x) := by
    intro x
    rw [sum_crd_Tm]
    by_cases h : Em (scI hw γ) Δ η x a = 0
    · simp [h]
    · rw [Em_nd hw γ Δ η α αs h]; ring
  simp only [h1, ← mul_sum]
  have h2 : ∑ x, Em (scI hw γ) Δ η x a *
      ∑ a', (if crd hw a' = c then (1 : ℂ) else 0) * Tm (scI hw γ) Δ η a' x =
      ∑ a', (if crd hw a' = c then (1 : ℂ) else 0) * (Tm (scI hw γ) Δ η * Em (scI hw γ) Δ η) a' a := by
    simp only [mul_sum, Matrix.mul_apply]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  rw [h2]
  simp only [TE_eq hP η, mul_diagonal, Ne, sum_mul]
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

/-- **固有基底での (72) の次元評価。** -/
theorem eigen72_bound (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0)
    (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (hP : PathCond (scI hw γ) Δ)
    (S : ℕ) (b u : ℕ → ℕ) (hu0 : u 0 = 0) (hus : ∀ j, u (j + 1) = (u j + w) % v)
    (hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0) (T' : Finset ℂ) :
    ∃ η, η ∉ T' ∧ η ≠ 0 ∧
      finrank ℂ (Sol72 S (fun i c a => Ne hw γ Δ η c a * nd α αs a ^ i)
        (fun j c a => Ne hw γ Δ η c a * Δ a * nd α αs a ^ b j) b) ≤
        u S + (k * v + w) - (b S + 1) * v := by
  obtain ⟨η, h1, h2, h3⟩ := conc72_bound hw α hα hα0 αs hαs hαs0 γ Δ S b u hu0 hus hb T'
  refine ⟨η, h1, h2, ?_⟩
  rw [← mulRows_Arow hw γ Δ η α αs, ← mulRows_OutN hw γ Δ hP η α αs b,
    finrank_sol72_mulRows _ (by rw [det_transpose, det_Em hP]; exact isUnit_one)]
  exact h3

end RectangularH3.DuetU2
