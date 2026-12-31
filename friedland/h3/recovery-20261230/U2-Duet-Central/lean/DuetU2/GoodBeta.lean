import DuetU2.StripDet
import DuetU2.Strip
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# 相異なる根と一次元の左核をもつ `β` の存在（第6.12節）

論文：「各巡回成分の行列式は `1+βT^h`。各 `β` を別々に選んで根を重ねなければ、全体で `m'` 個の
相異なる非零根がある。…左核は1次元である。」

ここでは複素数上で、置換 `π` の各軌道 `O` の代表点にだけ重み `λ_O = (2^{idx O})^{h_O}` を置き
（他は `β = -1`）、根を `t = 2^{-idx O} ζ^k`（`ζ` は 1 の原始 `h_O` 乗根、`k < h_O`）と具体的に与える。
軌道ごとに絶対値が異なるので根は重ならず、左核は一次元。行列式の次数 `≤ Σ e_j = Σ h_O` と合わせ、
`det J = c ∏ (T - t)` を得る（`exists_good_beta`）。行列式の巡回成分への分解は使わない。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix Finset Function

variable {n : Type*} [Fintype n] [DecidableEq n] (π : Equiv.Perm n) (e : n → ℕ)

/-- 軌道の型。 -/
abbrev Orb := Quotient (Equiv.Perm.SameCycle.setoid π)

/-- 軌道の代表点。 -/
noncomputable def rep (q : Orb π) : n := Quotient.out q

/-- 軌道の重み付き長さ `h_O = Σ_{m < 周期} e(π^m r)`。 -/
noncomputable def orbH (q : Orb π) : ℕ :=
  ∑ m ∈ range (minimalPeriod π (rep π q)), e (π^[m] (rep π q))

omit [Fintype n] [DecidableEq n] in
theorem rep_mk_sameCycle (j : n) :
    π.SameCycle (rep π (Quotient.mk _ j)) j := by
  have := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid π) j
  exact this

omit [Fintype n] [DecidableEq n] in
theorem mk_iterate_rep (q : Orb π) (m : ℕ) :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid π) (π^[m] (rep π q))) = q := by
  exact (Quotient.sound (sameCycle_iterate π (rep π q) m).symm).trans (Quotient.out_eq q)

omit [DecidableEq n] in
theorem orbH_pos (he : ∀ j, 1 ≤ e j) (q : Orb π) : 1 ≤ orbH π e q := by
  unfold orbH
  have hL := minimalPeriod_perm_pos π (rep π q)
  calc 1 ≤ e (π^[0] (rep π q)) := he _
    _ ≤ _ := Finset.single_le_sum (f := fun m => e (π^[m] (rep π q))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hL)

omit [DecidableEq n] in
/-- `Σ_O h_O = Σ_j e_j`。 -/
theorem sum_orbH [Fintype (Orb π)] : ∑ q : Orb π, orbH π e q = ∑ j, e j := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun j => (Quotient.mk _ j : Orb π)) e]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  unfold orbH
  refine Finset.sum_bij (fun m _ => π^[m] (rep π q)) (fun m _ => ?_)
    (fun m₁ h₁ m₂ h₂ h => ?_) (fun j hj => ?_) (fun m _ => rfl)
  · simp [Finset.mem_filter, mk_iterate_rep]
  · exact iterate_inj_lt π _ (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂) h
  · have hq : Quotient.mk _ j = q := (Finset.mem_filter.mp hj).2
    have hs : π.SameCycle (rep π q) j := by rw [← hq]; exact rep_mk_sameCycle π j
    obtain ⟨k, hk, hkj⟩ := exists_iterate_lt π _ j hs
    exact ⟨k, Finset.mem_range.mpr hk, hkj⟩

section Complex

open Complex

noncomputable instance : Fintype (Orb π) := Fintype.ofFinite _

/-- 軌道の番号。 -/
noncomputable def idx (q : Orb π) : ℕ := (Fintype.equivFin (Orb π) q : ℕ)

omit [DecidableEq n] in
theorem idx_injective : Function.Injective (idx π) := by
  intro a b h
  exact (Fintype.equivFin (Orb π)).injective (Fin.ext h)

/-- 代表点の重み `λ_O = (2^{idx O})^{h_O}`。 -/
noncomputable def lam (q : Orb π) : ℂ := ((2 : ℂ) ^ idx π q) ^ orbH π e q

/-- 選んだ `β`：代表点で `-λ_O`、他で `-1`。 -/
noncomputable def betaG (j : n) : ℂ :=
  if j = rep π (Quotient.mk _ j) then -(lam π e (Quotient.mk _ j)) else -1

omit [DecidableEq n] in
theorem lam_ne_zero (q : Orb π) : lam π e q ≠ 0 := by
  unfold lam; exact pow_ne_zero _ (pow_ne_zero _ two_ne_zero)

theorem betaG_ne_zero (j : n) : betaG π e j ≠ 0 := by
  unfold betaG; split_ifs
  · exact neg_ne_zero.mpr (lam_ne_zero π e _)
  · exact neg_ne_zero.mpr one_ne_zero

/-- 軌道を一周する積は `λ_O t^{h_O}`。 -/
theorem prod_orbit (q : Orb π) (t : ℂ) :
    ∏ m ∈ range (minimalPeriod π (rep π q)),
      (-(betaG π e (π^[m] (rep π q))) * t ^ e (π^[m] (rep π q))) = lam π e q * t ^ orbH π e q := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  obtain ⟨L, hL⟩ : ∃ L, minimalPeriod π (rep π q) = L + 1 :=
    ⟨minimalPeriod π (rep π q) - 1, by have := minimalPeriod_perm_pos π (rep π q); omega⟩
  rw [hL, Finset.prod_range_succ']
  have h0 : -(betaG π e (π^[0] (rep π q))) = lam π e q := by
    have hq : Quotient.mk (Equiv.Perm.SameCycle.setoid π) (rep π q) = q := Quotient.out_eq q
    simp only [iterate_zero, id_eq, betaG, hq, if_true, neg_neg]
  rw [h0, Finset.prod_eq_one, one_mul]
  intro m hm
  have hm' : m + 1 < minimalPeriod π (rep π q) := by rw [hL]; simpa using hm
  have hne : π^[m + 1] (rep π q) ≠ rep π q := by
    intro h
    have := iterate_inj_lt π (rep π q) hm' (minimalPeriod_perm_pos π _) (by rw [h]; rfl)
    omega
  have hmk := mk_iterate_rep π q (m + 1)
  simp only [betaG, hmk, if_neg hne, neg_neg]

/-- 根の候補 `t_{O,k} = 2^{-idx O} ζ^k`。 -/
noncomputable def rootPt (q : Orb π) (k : ℕ) : ℂ :=
  ((2 : ℂ) ^ idx π q)⁻¹ * exp (2 * Real.pi * I / orbH π e q) ^ k

variable (he : ∀ j, 1 ≤ e j)

omit [DecidableEq n] in
include he in
theorem orbH_ne_zero (q : Orb π) : (orbH π e q : ℂ) ≠ 0 := by
  have := orbH_pos π e he q; exact_mod_cast (by omega : orbH π e q ≠ 0)

omit [DecidableEq n] in
include he in
theorem lam_rootPt (q : Orb π) (k : ℕ) : lam π e q * rootPt π e q k ^ orbH π e q = 1 := by
  have hz := (isPrimitiveRoot_exp (orbH π e q) (by have := orbH_pos π e he q; omega)).pow_eq_one
  unfold lam rootPt
  set z := exp (2 * Real.pi * I / orbH π e q) with hzdef
  have hz' : (z ^ k) ^ orbH π e q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  rw [mul_pow, hz', mul_one, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ two_ne_zero))]

omit [DecidableEq n] in
include he in
theorem rootPt_ne_zero (q : Orb π) (k : ℕ) : rootPt π e q k ≠ 0 := by
  intro h
  have := lam_rootPt π e he q k
  rw [h, zero_pow (by have := orbH_pos π e he q; omega), mul_zero] at this
  exact zero_ne_one this

omit [DecidableEq n] in
include he in
/-- `λ_O t^{h_O} = 1` なら `‖t‖ = 2^{-idx O}`。 -/
theorem norm_of_lam (q : Orb π) (t : ℂ) (h : lam π e q * t ^ orbH π e q = 1) :
    ‖t‖ = ((2 : ℝ) ^ idx π q)⁻¹ := by
  have hh : orbH π e q ≠ 0 := by have := orbH_pos π e he q; omega
  have h1 : ‖t‖ ^ orbH π e q = (((2 : ℝ) ^ idx π q)⁻¹) ^ orbH π e q := by
    have := congrArg (fun z : ℂ => ‖z‖) h
    simp only [norm_mul, norm_pow, norm_one, lam, Complex.norm_ofNat] at this
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_right this
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) hh).mp h1

omit [DecidableEq n] in
include he in
theorem idx_eq_of_lam (q q' : Orb π) (t : ℂ) (h : lam π e q * t ^ orbH π e q = 1)
    (h' : lam π e q' * t ^ orbH π e q' = 1) : q = q' := by
  have e1 := norm_of_lam π e he q t h
  have e2 := norm_of_lam π e he q' t h'
  rw [e1] at e2
  have e3 : (2 : ℝ) ^ idx π q = 2 ^ idx π q' := inv_injective e2
  exact idx_injective π (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast e3))

omit [DecidableEq n] in
include he in
theorem rootPt_injective (q q' : Orb π) (k k' : ℕ) (hk : k < orbH π e q) (hk' : k' < orbH π e q')
    (h : rootPt π e q k = rootPt π e q' k') : q = q' ∧ k = k' := by
  have hq : q = q' := idx_eq_of_lam π e he q q' (rootPt π e q k) (lam_rootPt π e he q k)
    (by rw [h]; exact lam_rootPt π e he q' k')
  subst hq
  refine ⟨rfl, ?_⟩
  have hz := isPrimitiveRoot_exp (orbH π e q) (by have := orbH_pos π e he q; omega)
  unfold rootPt at h
  have h2 := mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ two_ne_zero)) h
  exact hz.pow_inj hk hk' h2

/-- 左核の方程式の係数。 -/
noncomputable def cG (t : ℂ) (j : n) : ℂ := -(betaG π e j) * t ^ e j

theorem kernel_iff (t : ℂ) (x : n → ℂ) :
    x ᵥ* (stripMatrix π (betaG π e) e).map (eval t) = 0 ↔ ∀ i, x i = cG π e t i * x (π i) :=
  vecMul_strip_eq_zero_iff π (betaG π e) e t x

include he in
theorem cG_ne_zero (q : Orb π) (k : ℕ) (j : n) : cG π e (rootPt π e q k) j ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (betaG_ne_zero π e j)) (pow_ne_zero _ (rootPt_ne_zero π e he q k))

include he in
/-- 各根の候補で、軌道 `O` 上にだけ値をもつ左核の元がある。 -/
theorem kernel_exists (q : Orb π) (k : ℕ) :
    ∃ x : n → ℂ, x ᵥ* (stripMatrix π (betaG π e) e).map (eval (rootPt π e q k)) = 0 ∧
      x (rep π q) = 1 ∧ (∀ j, ¬ π.SameCycle (rep π q) j → x j = 0) := by
  obtain ⟨x, hx, h1, h2⟩ := rec_exists π (cG π e (rootPt π e q k)) (cG_ne_zero π e he q k)
    (rep π q) (by unfold cG; rw [prod_orbit]; exact lam_rootPt π e he q k)
  exact ⟨x, (kernel_iff π e _ x).mpr hx, h1, h2⟩

include he in
/-- 左核は一次元。 -/
theorem kernel_unique (q : Orb π) (k : ℕ) (x₀ x : n → ℂ)
    (hx₀ : x₀ ᵥ* (stripMatrix π (betaG π e) e).map (eval (rootPt π e q k)) = 0)
    (h0 : x₀ (rep π q) = 1) (hs₀ : ∀ j, ¬ π.SameCycle (rep π q) j → x₀ j = 0)
    (hx : x ᵥ* (stripMatrix π (betaG π e) e).map (eval (rootPt π e q k)) = 0) :
    x = x (rep π q) • x₀ := by
  set t := rootPt π e q k
  have hc := cG_ne_zero π e he q k
  rw [kernel_iff] at hx₀ hx
  funext j
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hj : π.SameCycle (rep π q) j
  · obtain ⟨k', -, rfl⟩ := exists_iterate_lt π _ j hj
    rw [rec_iterate_eq π _ hc x hx, rec_iterate_eq π _ hc x₀ hx₀, h0, mul_one]
    ring
  · rw [hs₀ j hj, mul_zero]
    by_contra hxj
    set q' : Orb π := Quotient.mk _ j
    have hr' : π.SameCycle (rep π q') j := rep_mk_sameCycle π j
    have hxr' : x (rep π q') ≠ 0 := fun h0' =>
      hxj (rec_zero_on_orbit π _ hc x hx _ _ hr' h0')
    have hp := rec_prod_one π _ x hx _ hxr'
    unfold cG at hp
    rw [prod_orbit] at hp
    have hqq : q' = q := idx_eq_of_lam π e he q' q t hp (lam_rootPt π e he q k)
    exact hj (by rw [← hqq]; exact hr')

/-- 根の集合。 -/
noncomputable def rootSet : Finset ℂ :=
  Finset.univ.image (fun s : (Σ q : Orb π, Fin (orbH π e q)) => rootPt π e s.1 s.2)

omit [DecidableEq n] in
include he in
theorem card_rootSet : (rootSet π e).card = ∑ j, e j := by
  classical
  rw [rootSet, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_sigma]
  · simp only [Fintype.card_fin]; exact sum_orbH π e
  · rintro ⟨q, k⟩ ⟨q', k'⟩ h
    obtain ⟨hq, hk⟩ := rootPt_injective π e he q q' k k' k.2 k'.2 h
    subst hq
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Fin.ext hk

include he in
/-- **第6.12節の根の選択。** `β` を選ぶと、`det J` は相異なる `Σ e_j` 個の根の積の定数倍で、
各根での左核は一次元。 -/
theorem exists_good_beta :
    ∃ β : n → ℂ, (∀ j, β j ≠ 0) ∧ ∃ U : Finset ℂ, U.card = ∑ j, e j ∧
      ∃ c : ℂ, c ≠ 0 ∧ (stripMatrix π β e).det = C c * ∏ u : U, (X - C (u : ℂ)) ∧
      ∃ ζ : U → n → ℂ, (∀ u : U, ζ u ᵥ* (stripMatrix π β e).map (eval (u : ℂ)) = 0) ∧
        (∀ (u : U) (x : n → ℂ), x ᵥ* (stripMatrix π β e).map (eval (u : ℂ)) = 0 →
          ∃ a : ℂ, x = a • ζ u) := by
  classical
  refine ⟨betaG π e, betaG_ne_zero π e, rootSet π e, card_rootSet π e he, ?_⟩
  set D := (stripMatrix π (betaG π e) e).det with hD
  have hD0 : D ≠ 0 := det_strip_ne_zero π _ e he
  -- 各点の表示
  have hmem : ∀ u ∈ rootSet π e, ∃ s : (Σ q : Orb π, Fin (orbH π e q)), rootPt π e s.1 s.2 = u := by
    intro u hu
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hu
    exact ⟨s, hs⟩
  -- 各点は根
  have hroot : ∀ u ∈ rootSet π e, u ∈ D.roots := by
    intro u hu
    obtain ⟨⟨q, k⟩, rfl⟩ := hmem u hu
    obtain ⟨x, hx, h1, -⟩ := kernel_exists π e he q k
    have hx0 : x ≠ 0 := fun h => by rw [h] at h1; simp at h1
    have hdet := exists_vecMul_eq_zero_iff.mp ⟨x, hx0, hx⟩
    rw [mem_roots hD0, IsRoot.def]
    have := (Polynomial.evalRingHom (rootPt π e q k)).map_det (stripMatrix π (betaG π e) e)
    rw [coe_evalRingHom] at this
    rw [hD, this]
    exact hdet
  -- 次数と根の個数
  have hsub : rootSet π e ⊆ D.roots.toFinset := fun u hu => Multiset.mem_toFinset.mpr (hroot u hu)
  have hdeg : D.natDegree ≤ (rootSet π e).card := by
    rw [card_rootSet π e he]; exact natDegree_det_strip_le π _ e
  have hc1 := Finset.card_le_card hsub
  have hc2 : D.roots.toFinset.card ≤ Multiset.card D.roots := Multiset.toFinset_card_le _
  have hc3 := card_roots' D
  have hnodup : D.roots.Nodup := by
    rw [← Multiset.dedup_eq_self]
    refine Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) ?_
    rw [← Multiset.card_toFinset]; omega
  have hset : D.roots.toFinset = rootSet π e :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hcard : Multiset.card D.roots = D.natDegree := by
    have := Multiset.toFinset_card_of_nodup hnodup; omega
  refine ⟨D.leadingCoeff, leadingCoeff_ne_zero.mpr hD0, ?_, ?_⟩
  · have hval : D.roots = (rootSet π e).val := by
      rw [← hset, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [hval] at hfac
    rw [Finset.prod_coe_sort (rootSet π e) (fun u => X - C u), Finset.prod_eq_multiset_prod]
    exact hfac.symm
  · -- 左核の生成元
    let sOf : rootSet π e → (Σ q : Orb π, Fin (orbH π e q)) :=
      fun u => Classical.choose (hmem u.1 u.2)
    have hsOf : ∀ u : rootSet π e, rootPt π e (sOf u).1 (sOf u).2 = u :=
      fun u => Classical.choose_spec (hmem u.1 u.2)
    let ζ : rootSet π e → n → ℂ :=
      fun u => Classical.choose (kernel_exists π e he (sOf u).1 (sOf u).2)
    have hζ : ∀ u, ζ u ᵥ* (stripMatrix π (betaG π e) e).map
          (eval (rootPt π e (sOf u).1 (sOf u).2)) = 0 ∧ ζ u (rep π (sOf u).1) = 1 ∧
        (∀ j, ¬ π.SameCycle (rep π (sOf u).1) j → ζ u j = 0) :=
      fun u => Classical.choose_spec (kernel_exists π e he (sOf u).1 (sOf u).2)
    refine ⟨ζ, fun u => ?_, fun u x hx => ?_⟩
    · have := (hζ u).1; rwa [hsOf u] at this
    · rw [← hsOf u] at hx
      exact ⟨x (rep π (sOf u).1),
        kernel_unique π e he _ _ (ζ u) x (hζ u).1 (hζ u).2.1 (hζ u).2.2 hx⟩

end Complex

end RectangularH3.DuetU2

/-! ## 第6.12〜6.13節の結論（複素数） -/

namespace RectangularH3.DuetU2

open Polynomial Matrix Finset

theorem sum_stripExp {ℓ v q : ℕ} (hv : v < ℓ) : ∑ j : Fin ℓ, stripExp ℓ v q j = q * ℓ + v := by
  classical
  have h1 : ∀ j : Fin ℓ, stripExp ℓ v q j = q + (if (j : ℕ) < ℓ - v then 0 else 1) := by
    intro j; unfold stripExp; split_ifs <;> rfl
  have hc : #{j : Fin ℓ | ¬ (j : ℕ) < ℓ - v} = v := by
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
      (fun j : Fin ℓ => (j : ℕ) < ℓ - v)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h2
    omega
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite, Finset.sum_const_zero,
    zero_add, Finset.sum_const, smul_eq_mul, mul_one, hc]
  ring

/-- **第6.12〜6.13節（第8.26〜8.27節）の階数の主張。** `ℓ > v`、`q ≥ 2`、`p = qℓ + v` とする。
相異なる `p` 個の複素数 `t_u` と第三ベクトル `ζ_u` を選ぶと、長さ `ℓ` の列 `X_0, X_1, …` について
各区間の理想的な検査 `ζ_u ⬝ F_m(t_u) = 0`（全ての `u`、`m < nI`）と、覆われないマスの座標が
零であることから、全ての列が零になる。すなわち検査は独立で、解の次元は `Kℓ - nI·p` 以下。 -/
theorem strip_rank_complex {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) :
    ∃ β : Fin ℓ → ℂ, (∀ j, β j ≠ 0) ∧ ∃ U : Finset ℂ, U.card = q * ℓ + v ∧
      ∃ ζ : U → Fin ℓ → ℂ, ∀ (X : ℕ → Fin ℓ → ℂ) (nI : ℕ),
        (∀ m, m < nI → ∀ u : U, ζ u ⬝ᵥ (fun k => (Fpoly X (startCol ℓ (q * ℓ + v) m)
          (width ℓ v q (startRow ℓ (q * ℓ + v) m)) k).eval (u : ℂ)) = 0) →
        (∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) →
        ∀ c, X c = 0 := by
  have he : ∀ j : Fin ℓ, 1 ≤ stripExp ℓ v q j := by
    intro j; unfold stripExp; split_ifs <;> omega
  obtain ⟨β, hβ, U, hU, c, hc, hdet, ζ, hζ, hker⟩ :=
    exists_good_beta (shiftPerm ℓ v hv) (stripExp ℓ v q) he
  refine ⟨β, hβ, U, by rw [hU, sum_stripExp hv], ζ, fun X nI hcheck hout => ?_⟩
  exact strip_zero_of_eval hv hq β hβ (fun u : U => (u : ℂ)) Subtype.val_injective c hc hdet ζ hζ
    hker X nI hcheck hout

end RectangularH3.DuetU2
