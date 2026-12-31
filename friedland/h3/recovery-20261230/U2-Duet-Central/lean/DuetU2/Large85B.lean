import DuetU2.Large85A
import DuetU2.Lemma85First

/-!
# 補題8.5（P ≥ 2l）の組み立て、その二：全体の階数

`J(T)` の根 `t_h`（`P = qℓ + v` 個、全て非零で相異なる）と左核 `ζ_h` を与えると、`Large85A` の配置で
(69) の列族の張る空間の次元は `min(Kℓ, nI·P)` 以上になる（`large_core`）。

証明：`η` の多項式としての列族 `V`（通常列と各差商区間の列）と、差商区間の列を `η^{ddPowI m}`
で割った族 `V'` を作る。`η = 0` での `V'` を消す形式は、通常区間では理想の検査を、差商区間では
理想の検査に前区間の末尾の一つ前の列の一項を加えたものを満たす。繰り越し版の区間定理により、
覆われたマス以外で零の形式は零。消滅形式の原理で `η = 0` の次元は `min(Kℓ, nI·P)` 以上、
極限の原理で有限個を除く `η` でも同じ。その `η` の列は全て (69) の族に入る（第二因子の恒等式）。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset Matrix Module Submodule

/-- 区間の理想的な検査の値。 -/
theorem dot_Fpoly {ℓ : ℕ} (Xs : ℕ → Fin ℓ → ℂ) (ζ : Fin ℓ → ℂ) (c w : ℕ) (x : ℂ) :
    ζ ⬝ᵥ (fun b => (Fpoly Xs c w b).eval x) = ∑ r ∈ range w, x ^ r * (ζ ⬝ᵥ Xs (c + r)) := by
  simp only [Fpoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun r _ => sum_congr rfl (fun b _ => by ring))

/-- (69) の比は差商。 -/
theorem ratio_eq_divDiff {P : ℕ} (t : Fin P → ℂ) (ht : Function.Injective t) (u : ℕ) (h j : Fin P) :
    ratio t (fun h => t h ^ u) (fun h => (u : ℂ) * t h ^ (u - 1)) h j = divDiff u (t j) (t h) := by
  unfold ratio divDiff
  by_cases hj : j = h
  · subst hj; simp
  · rw [if_neg hj, if_neg (fun e => hj (ht e))]

theorem sum_range_ite_lt {M : Type*} [AddCommMonoid M] (f : ℕ → M) {w p : ℕ} (h : w ≤ p) :
    ∑ s ∈ range p, (if s < w then f s else 0) = ∑ s ∈ range w, f s := by
  rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s := Ico w p) (fun s hs => if_neg (by
    simp only [mem_Ico] at hs; omega)), add_zero]
  exact sum_congr rfl (fun s hs => if_pos (mem_range.mp hs))

theorem sum_ecol_lin {K l : ℕ} (Xf : Fin K × Fin l → ℂ) (z : Fin l → ℂ) (n : ℕ) (a : ℕ → ℂ)
    (c : ℕ → ℕ) :
    ∑ k : Fin K, (∑ r ∈ range n, a r * (ecol (c r) : Fin K → ℂ) k) * (z ⬝ᵥ fun b => Xf (k, b)) =
      ∑ r ∈ range n, a r * (z ⬝ᵥ colOf Xf (c r)) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun r _ => ?_)
  rw [← sum_ecol Xf z (c r), mul_sum]
  exact sum_congr rfl (fun k _ => by ring)

theorem large_core {l v q p K nI d : ℕ} (hv : v < l) (hq : 2 ≤ q) (hp : p ≤ q * l + v)
    (hnI : 1 ≤ nI) (hnIK : (nI - 1) * (q * l + v) < K * l)
    (hbud : min K ((nI * (q * l + v) + l - 1) / l) + 2 ≤ p) (hd : nI - 1 ≤ d) (hdp : d ≤ p)
    (β : Fin l → ℂ) (hβ : ∀ j, β j ≠ 0) (t : Fin (q * l + v) → ℂ) (ht : Function.Injective t)
    (ht0 : ∀ h, t h ≠ 0) (c0 : ℂ) (hc0 : c0 ≠ 0)
    (hdet : (Jmat l v q hv β).det = C c0 * ∏ h, (Polynomial.X - C (t h)))
    (ζ : Fin (q * l + v) → Fin l → ℂ)
    (hζ : ∀ h, ζ h ᵥ* ((Jmat l v q hv β).map (eval (t h))) = 0)
    (hker : ∀ h (x : Fin l → ℂ), x ᵥ* ((Jmat l v q hv β).map (eval (t h))) = 0 →
      ∃ a : ℂ, x = a • ζ h) :
    ∃ (s vv cc : Fin (q * l + v) → ℂ) (Y : Fin (q * l + v) → Fin K → ℂ)
      (z : Fin (q * l + v) → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (K * l) (nI * (q * l + v)) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) := by
  classical
  set L := nI - 1 with hLdef
  have hl : 0 < l := by omega
  set tb : Fin p → ℂ := fun j => t (Fin.castLE hp j) with htbdef
  have htb : Function.Injective tb := fun a b hab => Fin.castLE_injective hp (ht hab)
  set w0 := w0Of l v q K nI with hw0def
  set u := uOf v q with hudef
  -- 予算
  have hscL : startCol l (q * l + v) L < K := by
    unfold startCol; rw [Nat.div_lt_iff_lt_mul hl]; exact hnIK
  have hceil : startCol l (q * l + v) L + width l v q (startRow l (q * l + v) L) = (nI * (q * l + v) + l - 1) / l := by
    rw [ceil_eq hv L, show L + 1 = nI by omega]
  have hw0sc : w0 + startCol l (q * l + v) L + 2 ≤ p := by
    have : w0 + startCol l (q * l + v) L = min K ((nI * (q * l + v) + l - 1) / l) := by
      rw [hw0def, w0Of, ← hLdef, ← hceil]; omega
    omega
  have hw0p : w0 ≤ p := by omega
  have hscle : ∀ m, m < L → startCol l (q * l + v) m + width l v q (startRow l (q * l + v) m) ≤ startCol l (q * l + v) L + 1 := by
    intro m hm
    have h1 := next_col (q := q) hv m
    have h2 := startCol_le (ℓ := l) (v := v) (q := q) hv (by omega) (show m + 1 ≤ L by omega)
    split_ifs at h1 <;> omega
  have haP : ∀ m, m < L → aOf l v q K nI m < p := by
    intro m hm
    have := hscle m hm
    have hw := width_ge (ℓ := l) (v := v) (q := q) (startRow l (q * l + v) m)
    unfold aOf; rw [← hw0def]; omega
  have hau : ∀ m, u ≤ aOf l v q K nI m + 1 := by
    intro m
    have := (width_le_u (q := q) hv m).2
    have hw := width_ge (ℓ := l) (v := v) (q := q) (startRow l (q * l + v) m)
    unfold aOf; rw [← hw0def]; omega
  -- 通常区間の係数
  obtain ⟨cord, hcord⟩ := ord_coeffs tb K (startCol l (q * l + v) L) w0 hw0p
  -- 係数抽出の指数の集合
  obtain ⟨A, hA1, hA2, hAcard⟩ := exists_subsuperset_card_eq (n := d)
    (show (range L).image (aOf l v q K nI) ⊆ range p by
      intro a ha
      obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (haP m (mem_range.mp hm)))
    (card_image_le.trans (by rw [card_range]; exact hd)) (by rw [card_range]; exact hdp)
  set W : Submodule ℂ (Fin p → ℂ) := span ℂ (Set.range fun a : A => wForm tb (a : ℕ)) with hWdef
  have hWli : LinearIndependent ℂ (fun a : A => wForm tb (a : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a0
    have ha0 : (a0 : ℕ) < p := mem_range.mp (hA2 a0.2)
    have key : ∀ a : A, ∑ h, wForm tb (a : ℕ) h * (tb h ^ 0 * (Pb (H0 tb) p a0).eval (tb h)) =
        if (a0 : ℕ) + 0 = a then 1 else 0 := fun a =>
      wForm_identity tb htb a0 0 a ha0 (Nat.zero_le _) (mem_range.mp (hA2 a.2))
    have hsum : ∑ a : A, g a * (∑ h, wForm tb (a : ℕ) h *
        (tb h ^ 0 * (Pb (H0 tb) p a0).eval (tb h))) = 0 := by
      have : ∀ h, ∑ a : A, g a * wForm tb (a : ℕ) h = 0 := fun h => by
        have := congrFun hg h
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_eq_zero (fun h _ => ?_)
      rw [← zero_mul (tb h ^ 0 * eval (tb h) (Pb (H0 tb) p ↑a0)), ← this h, sum_mul]
      exact sum_congr rfl (fun _ _ => by ring)
    have hsel : ∑ a : A, g a * (if (a0 : ℕ) + 0 = a then (1 : ℂ) else 0) = g a0 := by
      rw [Fintype.sum_eq_single a0]
      · simp
      · intro a ha
        rw [if_neg (fun h => ha (Subtype.ext (by simpa using h.symm))), mul_zero]
    simp only [key] at hsum
    rw [hsel] at hsum
    exact hsum
  have hWrank : finrank ℂ W = d := by
    rw [hWdef, finrank_span_eq_card hWli, Fintype.card_coe, hAcard]
  have hWmem : ∀ m, m < L → wForm tb (aOf l v q K nI m) ∈ W := by
    intro m hm
    exact subset_span ⟨⟨_, hA1 (mem_image_of_mem _ (mem_range.mpr hm))⟩, rfl⟩
  -- 列族（η の多項式）
  let V : Fin (q * l + v) ⊕ (Fin L × Fin (q * l + v)) → Fin K × Fin l → ℂ[X] :=
    Sum.elim (fun h x => yPoly l v q K nI tb cord (t h) x.1 * C (ζ h x.2))
      (fun mh x => dPoly l v q K nI cord (t mh.2) mh.1 x.1 * C (ζ mh.2 x.2))
  let V' : Fin (q * l + v) ⊕ (Fin L × Fin (q * l + v)) → Fin K × Fin l → ℂ[X] :=
    Sum.elim (fun h x => yPoly l v q K nI tb cord (t h) x.1 * C (ζ h x.2))
      (fun mh x => dScal l v q K nI (t mh.2) mh.1 x.1 * C (ζ mh.2 x.2))
  let e : Fin (q * l + v) ⊕ (Fin L × Fin (q * l + v)) → ℕ :=
    Sum.elim (fun _ => 0) (fun mh => ddPowI l v q L mh.1)
  have hV : ∀ k x, V k x = X ^ e k * V' k x := by
    intro k x
    rcases k with h | ⟨m, h⟩
    · simp [V, V', e]
    · simp only [V, V', e, Sum.elim_inr]
      rw [dPoly_eq hv hq cord (t h) m (by have := m.2; omega) x.1]; ring
  -- η = 0 での消滅形式
  set C0 : Finset (Fin K × Fin l) :=
    univ.filter (fun x => (x.1 : ℕ) * l + x.2 < nI * (q * l + v)) with hC0
  have hann : C0.card ≤ finrank ℂ (span ℂ (Set.range fun k => fun x => (V' k x).eval 0)) := by
    refine le_finrank_span_of_annihilator _ C0 (fun Xf hout hvan => ?_)
    have hvanK : ∀ k, Xf ⬝ᵥ (fun x => (V' k x).eval 0) = 0 := fun k => hvan _ ⟨k, rfl⟩
    -- 通常列
    have hord : ∀ h, ∑ r ∈ range w0,
        t h ^ r * (ζ h ⬝ᵥ colOf Xf (startCol l (q * l + v) L + r)) = 0 := by
      intro h
      have hv0 := hvanK (Sum.inl h)
      have hy : ∀ k, (yPoly l v q K nI tb cord (t h) k).eval 0 =
          ∑ r ∈ range w0, t h ^ r * (ecol (startCol l (q * l + v) L + r) : Fin K → ℂ) k := by
        intro k
        have := congrFun (hcord (t h)) k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [← this, yPoly, eval_finsetSum]
        simp only [eval_smul, cPoly_eval_zero, smul_eq_mul, mul_ite, mul_zero]
        rw [← hw0def]
        exact sum_range_ite_lt _ hw0p
      have : (fun x : Fin K × Fin l => (V' (Sum.inl h) x).eval 0) =
          fun x => (yPoly l v q K nI tb cord (t h) x.1).eval 0 * ζ h x.2 := by
        funext x; simp [V']
      rw [this, dot_tensor Xf (fun k => (yPoly l v q K nI tb cord (t h) k).eval 0) (ζ h)] at hv0
      simp only [hy] at hv0
      rwa [sum_ecol_lin] at hv0
    -- 差商区間の列
    have hdd : ∀ m (hm : m < L) h,
        ∑ r ∈ range (width l v q (startRow l (q * l + v) m)),
          t h ^ (u - width l v q (startRow l (q * l + v) m) + r) *
            (ζ h ⬝ᵥ colOf Xf (startCol l (q * l + v) m + r)) +
        (if width l v q (startRow l (q * l + v) m) < u ∧ 1 ≤ m ∧
            startRow l (q * l + v) m ≠ 0 then
          ζ h ⬝ᵥ colOf Xf (startCol l (q * l + v) m - 1) else 0) = 0 := by
      intro m hm h
      have hv0 := hvanK (Sum.inr (⟨m, hm⟩, h))
      have : (fun x : Fin K × Fin l => (V' (Sum.inr (⟨m, hm⟩, h)) x).eval 0) =
          fun x => (dScal l v q K nI (t h) m x.1).eval 0 * ζ h x.2 := by
        funext x; simp [V']
      rw [this, dot_tensor Xf (fun k => (dScal l v q K nI (t h) m k).eval 0) (ζ h)] at hv0
      simp only [dScal_eval_zero hv hq (t h) m (by omega : m < nI - 1), add_mul] at hv0
      rw [sum_add_distrib, sum_ecol_lin] at hv0
      rw [← hudef] at hv0
      convert hv0 using 2
      split_ifs
      · exact (sum_ecol Xf (ζ h) _).symm
      · simp
    have hXs := strip_zero_carry_of_eval hv hq β hβ t ht c0 hc0 hdet ζ hζ hker (colOf Xf) nI
      (fun m hm hpen h => ?_) (fun c i hci => ?_)
    · funext x
      have := congrFun (hXs x.1) x.2
      simpa [colOf, x.1.2] using this
    · rw [dot_Fpoly]
      by_cases hmL : m < L
      · have h1 := hdd m hmL h
        have hext : (if width l v q (startRow l (q * l + v) m) < u ∧ 1 ≤ m ∧
            startRow l (q * l + v) m ≠ 0 then
            ζ h ⬝ᵥ colOf Xf (startCol l (q * l + v) m - 1) else 0) = 0 := by
          split_ifs with hc
          · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            have hn := next_col (q := q) hv m'
            rw [if_neg hc.2.2] at hn
            have hpc : penultCol l v q m' = startCol l (q * l + v) (m' + 1) - 1 := by
              unfold penultCol; omega
            rw [← hpc, hpen m' (by omega), dotProduct_zero]
          · rfl
        rw [hext, add_zero] at h1
        have h2 : t h ^ (u - width l v q (startRow l (q * l + v) m)) *
            ∑ r ∈ range (width l v q (startRow l (q * l + v) m)),
              t h ^ r * (ζ h ⬝ᵥ colOf Xf (startCol l (q * l + v) m + r)) = 0 := by
          rw [mul_sum, ← h1]
          exact sum_congr rfl (fun r _ => by rw [pow_add]; ring)
        exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (ht0 h))
      · have hmeq : m = L := by omega
        subst hmeq
        have hw0le : w0 ≤ width l v q (startRow l (q * l + v) L) := by
          rw [hw0def, w0Of, ← hLdef]; exact min_le_left _ _
        rw [← sum_range_add_sum_Ico _ hw0le, hord h, zero_add]
        refine sum_eq_zero (fun r hr => ?_)
        simp only [mem_Ico] at hr
        have hK : K ≤ startCol l (q * l + v) L + r := by
          have : w0 = min (width l v q (startRow l (q * l + v) L)) (K - startCol l (q * l + v) L) := by
            rw [hw0def, w0Of, ← hLdef]
          omega
        have : colOf Xf (startCol l (q * l + v) L + r) = 0 := by
          funext b; simp [colOf, show ¬ (startCol l (q * l + v) L + r < K) by omega]
        rw [this, dotProduct_zero, mul_zero]
    · unfold colOf
      split_ifs with hc
      · exact hout _ (by simp [hC0]; omega)
      · rfl
  have hcard : C0.card = min (K * l) (nI * (q * l + v)) := card_covered K l _
  obtain ⟨ε, -, -, hε⟩ := exists_finrank_span_ge_of_limit V V' e hV ∅
  -- η = ε での列は (69) の族に入る
  set cε : ℕ → Fin K → ℂ := fun s k => (cPoly l v q K nI cord s k).eval ε with hcε
  refine ⟨t, fun h => t h ^ u, fun h => (u : ℂ) * t h ^ (u - 1), fun h => Yat tb cε (t h), ζ, W,
    ht, hWrank, ?_⟩
  set fam := family69 hp t (fun h => t h ^ u) (fun h => (u : ℂ) * t h ^ (u - 1))
    (fun h => Yat tb cε (t h)) ζ W with hfam
  let fl : (Fin K → Fin l → ℂ) →ₗ[ℂ] (Fin K × Fin l → ℂ) :=
    (LinearEquiv.curry ℂ ℂ (Fin K) (Fin l)).symm.toLinearMap
  have hsub : Set.range (fun k => fun x => (V k x).eval ε) ⊆ fl '' fam := by
    rintro _ ⟨k, rfl⟩
    rcases k with h | ⟨⟨m, hm⟩, h⟩
    · refine ⟨tensor (Yat tb cε (t h)) (ζ h), Or.inl ⟨h, rfl⟩, ?_⟩
      funext x
      show Yat tb cε (t h) x.1 * ζ h x.2 = _
      simp only [V, Sum.elim_inl, eval_mul, eval_C]
      congr 1
      simp [yPoly, Yat, eval_finsetSum, Finset.sum_apply, hcε]
    · refine ⟨tensor (∑ j : Fin p, (wForm tb (aOf l v q K nI m) j *
          ratio t (fun h => t h ^ u) (fun h => (u : ℂ) * t h ^ (u - 1)) h (Fin.castLE hp j)) •
          Yat tb cε (t (Fin.castLE hp j))) (ζ h), Or.inr ⟨h, _, hWmem m hm, rfl⟩, ?_⟩
      funext x
      show (∑ j : Fin p, (wForm tb (aOf l v q K nI m) j *
          ratio t (fun h => t h ^ u) (fun h => (u : ℂ) * t h ^ (u - 1)) h (Fin.castLE hp j)) •
          Yat tb cε (t (Fin.castLE hp j))) x.1 * ζ h x.2 = _
      simp only [V, Sum.elim_inr, eval_mul, eval_C]
      congr 1
      have hsf := second_factor tb htb cε u (aOf l v q K nI m) (hau m) (haP m hm) (t h)
      simp only [ratio_eq_divDiff t ht u, mul_smul] 
      have hY : ∀ j : Fin p, Yat tb cε (t (Fin.castLE hp j)) = Yvec tb cε j := fun j => rfl
      simp only [hY]
      have hsf' : (∑ j : Fin p, wForm tb (aOf l v q K nI m) j •
          divDiff u (t (Fin.castLE hp j)) (t h) • Yvec tb cε j) = _ := hsf
      rw [hsf']
      simp [dPoly, eval_finsetSum, Finset.sum_apply, hcε, ← hudef]
  calc min (K * l) (nI * (q * l + v)) = C0.card := hcard.symm
    _ ≤ _ := hann
    _ ≤ _ := hε
    _ ≤ finrank ℂ (span ℂ (fl '' fam)) := Submodule.finrank_mono (span_mono hsub)
    _ = finrank ℂ (span ℂ fam) := by
      rw [Submodule.span_image]
      exact LinearEquiv.finrank_map_eq (LinearEquiv.curry ℂ ℂ (Fin K) (Fin l)).symm _

end RectangularH3.DuetU2
