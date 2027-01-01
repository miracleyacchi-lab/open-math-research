import DuetU2.SmallD

/-!
# 第8.40節：P < 2l の場合の列族の構成（補題8.5 第二主張の核心）

`small_lower`：極限の列族の張る次元は `K l - B₀` 以上（`B₀` は固有基底の (72) の解空間の次元の上界）。
`small_core`：有限個を除く `ε ≠ 0` で、傾き `s_h(ε)`、速度 `s_h⁴ - s_h`、`Y_h = Σ_ν c_ν P_ν(s_h)`、
第三ベクトル `ζ_h`、係数空間 `W = span{w_{o+2+q} : q 番号付き}` の族 (69) の張る次元は `K l - B₀` 以上。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

variable {P p l v K : ℕ}

/-- 係数抽出の形式は相異なる指数で一次独立。 -/
theorem wForm_li {p : ℕ} (tb : Fin p → ℂ) (htb : Function.Injective tb) {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (ha : Function.Injective a) (hap : ∀ i, a i < p) :
    LinearIndependent ℂ (fun i => wForm tb (a i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  have key : ∀ i, ∑ h, wForm tb (a i) h * (tb h ^ 0 * (Pb (H0 tb) p (a i0)).eval (tb h)) =
      if a i0 + 0 = a i then 1 else 0 := fun i =>
    wForm_identity tb htb (a i0) 0 (a i) (hap i0) (Nat.zero_le _) (hap i)
  have hsum : ∑ i, g i * (∑ h, wForm tb (a i) h * (tb h ^ 0 * (Pb (H0 tb) p (a i0)).eval (tb h))) = 0 := by
    have : ∀ h, ∑ i, g i * wForm tb (a i) h = 0 := fun h => by
      have := congrFun hg h
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero (fun h _ => ?_)
    rw [← zero_mul (tb h ^ 0 * eval (tb h) (Pb (H0 tb) p (a i0))), ← this h, sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [key, add_zero, mul_ite, mul_one, mul_zero] at hsum
  rw [Fintype.sum_eq_single i0 (fun i hi => if_neg (fun h => hi (ha h).symm))] at hsum
  simpa using hsum

variable (hp : p ≤ P) {θ lam : Fin P → ℂ} {b : ℕ → ℕ} {S o : ℕ} {ζ : Fin P → Fin l → ℂ}

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **極限の列族の階数。** -/
theorem small_lower (hK : K = startP b S + b S + 2) (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hθ : ∀ h, θ h ^ 3 = 1) (hlam : ∀ h, lam h ≠ 0) (Ne : Fin v → Fin P → ℂ)
    (hζU : ∀ m c, ∑ h, Ne c h * ζ h m = 0)
    (hζli : ∀ y : Fin l → ℂ, (∀ h, ∑ m, ζ h m * y m = 0) → y = 0) (B0 : ℕ)
    (hB0 : finrank ℂ (Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b) ≤ B0) :
    K * l - B0 ≤ finrank ℂ (span ℂ (Set.range fun k => fun x =>
      (VPp (K := K) hp θ lam b S o ζ k x).eval 0)) := by
  set A := ann (Set.range fun k => fun x => (VPp (K := K) hp θ lam b S o ζ k x).eval 0) with hAdef
  let Φ : (Fin K × Fin l → ℂ) →ₗ[ℂ] (Fin (S + 1) × Fin P → ℂ) :=
    { toFun := fun X => Zof b S θ (xOf ζ X)
      map_add' := fun X Y => by
        funext ih
        simp only [Zof, xOf, Pi.add_apply]
        split_ifs <;> simp [mul_add, sum_add_distrib] <;> ring
      map_smul' := fun c X => by
        funext ih
        simp only [Zof, xOf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp only [mul_left_comm _ c, ← mul_sum, mul_add, add_zero, mul_zero] <;> ring }
  have hmem : ∀ X ∈ A, Φ X ∈ Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b := fun X hX =>
    zof_mem hθ hbpos ho (limrel_of_ann hp hK hbpos ho hθ hlam Ne hζU X hX)
  let Ψ : A →ₗ[ℂ] Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b :=
    LinearMap.codRestrict _ (Φ.comp A.subtype) (fun X => hmem X.1 X.2)
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have h0 : Φ X.1 = 0 := congrArg Subtype.val hX
    have hx := zof_inj hθ hbpos ho (limrel_of_ann hp hK hbpos ho hθ hlam Ne hζU X.1 X.2) h0
    apply Subtype.ext
    funext x
    have hq := congrFun (hx x.1 (by rw [← hK]; exact x.1.2))
    have hy := hζli (fun m => X.1 (x.1, m)) (fun h => by
      have := hq h
      simpa [xOf, x.1.2] using this)
    exact congrFun hy x.2
  have hA : finrank ℂ A ≤ B0 := (LinearMap.finrank_le_finrank_of_injective hinj).trans hB0
  have := le_finrank_span (Set.range fun k => fun x =>
    (VPp (K := K) hp θ lam b S o ζ k x).eval 0) B0 hA
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  exact this

theorem divDiff_one (x y : ℂ) : divDiff 1 x y = 1 := by
  unfold divDiff
  split_ifs with h
  · simp
  · rw [pow_one, pow_one, div_self (sub_ne_zero.mpr h)]

/-- **P < 2l の場合の列族の構成。** -/
theorem small_core (hK : K = startP b S + b S + 2) (hKp : K + 3 ≤ p)
    (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hθ : ∀ h, θ h ^ 3 = 1) (hlam : ∀ h, lam h ≠ 0) (Ne : Fin v → Fin P → ℂ)
    (hζU : ∀ m c, ∑ h, Ne c h * ζ h m = 0)
    (hζli : ∀ y : Fin l → ℂ, (∀ h, ∑ m, ζ h m * y m = 0) → y = 0) (B0 : ℕ)
    (hB0 : finrank ℂ (Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b) ≤ B0) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = cntP b S (Qm b S o) ∧
      K * l - B0 ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) := by
  classical
  have ho3 : o ≤ 3 := by rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hop : o ≤ p := by omega
  have hoK : o ≤ startP b S + b S + 2 := by
    rcases ho with ⟨rfl, -⟩ | ⟨rfl, -, hS1⟩
    · omega
    · have := startP_ge b S; omega
  -- 傾きが重なる ε の有限集合
  set T' : Finset ℂ := univ.biUnion (fun hh : Fin P × Fin P =>
    if hh.1 = hh.2 then ∅ else (sP θ lam hh.1 - sP θ lam hh.2).roots.toFinset) with hT'
  obtain ⟨ε, hεT, -, hrank⟩ := exists_finrank_span_ge_of_limit (VP (K := K) hp θ lam b S o ζ)
    (VPp hp θ lam b S o ζ) (eP b S o) (VP_eq hp hθ) T'
  set sε : Fin P → ℂ := fun h => (sP θ lam h).eval ε with hsε
  have hsinj : Function.Injective sε := by
    intro h h' he
    by_contra hne
    apply hεT
    refine mem_biUnion.mpr ⟨(h, h'), mem_univ _, ?_⟩
    simp only [hne, if_false, Multiset.mem_toFinset]
    rw [mem_roots (sub_ne_zero.mpr (sP_injective h h' hne)), IsRoot, eval_sub]
    exact sub_eq_zero.mpr he
  set tb := tbE hp θ lam ε with htbdef
  have htb : Function.Injective tb := fun a c hac =>
    Fin.castLE_injective hp (hsinj hac)
  obtain ⟨cord, hcord⟩ := ord_coeffs tb K (startP b S + b S + 2 - o) o hop
  set cfull : ℕ → Fin K → ℂ := fun ν => if ν < o then cord ν else fun r => (cP b S o ν r).eval ε
    with hcfull
  -- 係数空間
  set aN : NsetP b S o → ℕ := fun q => o + 2 + q with haN
  have haNp : ∀ q, aN q < p := fun q => by
    have := (mem_NsetP.mp q.2).1; unfold Qm at this; simp only [haN]; omega
  set W : Submodule ℂ (Fin p → ℂ) := span ℂ (Set.range fun q : NsetP b S o => wForm tb (aN q))
    with hWdef
  have hWrank : finrank ℂ W = cntP b S (Qm b S o) := by
    rw [hWdef, finrank_span_eq_card (wForm_li tb htb aN (fun q q' h => Subtype.ext (by
      simp only [haN] at h; omega)) haNp), Fintype.card_coe, card_NsetP]
  refine ⟨sε, fun h => sε h ^ 4 - sε h, fun h => 4 * sε h ^ 3 - 1, fun h => Yat tb cfull (sε h), ζ, W,
    hsinj, hWrank, ?_⟩
  set fam := family69 hp sε (fun h => sε h ^ 4 - sε h) (fun h => 4 * sε h ^ 3 - 1)
    (fun h => Yat tb cfull (sε h)) ζ W with hfam
  let fl : (Fin K → Fin l → ℂ) →ₗ[ℂ] (Fin K × Fin l → ℂ) :=
    (LinearEquiv.curry ℂ ℂ (Fin K) (Fin l)).symm.toLinearMap
  have hsub : Set.range (fun k => fun x => (VP (K := K) hp θ lam b S o ζ k x).eval ε) ⊆ fl '' fam := by
    rintro _ ⟨k, rfl⟩
    rcases k with h | ⟨q, h⟩
    · refine ⟨tensor (Yat tb cfull (sε h)) (ζ h), Or.inl ⟨h, rfl⟩, ?_⟩
      funext x
      show Yat tb cfull (sε h) x.1 * ζ h x.2 = _
      simp only [VP, eval_mul, eval_C]
      rw [YP_eval hp θ lam b S o hop ε cord hcord h x.1]
    · have hq := mem_NsetP.mp q.2
      have hq1 : 1 ≤ (q : ℕ) := num_pos hq.2
      have hWm : wForm tb (aN q) ∈ W := subset_span ⟨q, rfl⟩
      refine ⟨tensor (∑ j : Fin p, (wForm tb (aN q) j *
          ratio sε (fun h => sε h ^ 4 - sε h) (fun h => 4 * sε h ^ 3 - 1) h (Fin.castLE hp j)) •
          Yat tb cfull (sε (Fin.castLE hp j))) (ζ h), Or.inr ⟨h, _, hWm, rfl⟩, ?_⟩
      funext x
      show (∑ j : Fin p, (wForm tb (aN q) j *
          ratio sε (fun h => sε h ^ 4 - sε h) (fun h => 4 * sε h ^ 3 - 1) h (Fin.castLE hp j)) •
          Yat tb cfull (sε (Fin.castLE hp j))) x.1 * ζ h x.2 = _
      simp only [VP, eval_mul, eval_C]
      congr 1
      have hY : ∀ j : Fin p, Yat tb cfull (sε (Fin.castLE hp j)) = Yvec tb cfull j := fun j => rfl
      simp only [ratio_quartic sε hsinj, hY]
      have hsplit : (∑ j : Fin p, (wForm tb (aN q) j * (divDiff 4 (sε (Fin.castLE hp j)) (sε h) - 1)) •
          Yvec tb cfull j) = (∑ j : Fin p, wForm tb (aN q) j •
            (divDiff 4 (tb j) (sε h) • Yvec tb cfull j)) -
          ∑ j : Fin p, wForm tb (aN q) j • (divDiff 1 (tb j) (sε h) • Yvec tb cfull j) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        rw [divDiff_one, one_smul, smul_smul, ← sub_smul, mul_sub, mul_one]; rfl
      rw [hsplit, second_factor tb htb cfull 4 (aN q) (by simp only [haN]; omega) (haNp q),
        second_factor tb htb cfull 1 (aN q) (by simp only [haN]; omega) (haNp q)]
      have hc : ∀ t, t ≤ 3 → cfull (aN q - t) = fun r => (cP b S o (aN q - t) r).eval ε := by
        intro t ht
        simp only [hcfull, haN]
        rw [if_neg (by omega)]
      simp only [sum_range_succ, sum_range_zero, zero_add, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega)]
      simp only [FP, eval_add, eval_mul, eval_sub, eval_pow, eval_one, haN]
      simp only [Nat.sub_zero]
      ring
  calc K * l - B0 ≤ _ := small_lower hp hK hbpos ho hθ hlam Ne hζU hζli B0 hB0
    _ ≤ _ := hrank
    _ ≤ finrank ℂ (span ℂ (fl '' fam)) := Submodule.finrank_mono (span_mono hsub)
    _ = finrank ℂ (span ℂ fam) := by
      rw [Submodule.span_image]
      exact LinearEquiv.finrank_map_eq (LinearEquiv.curry ℂ ℂ (Fin K) (Fin l)).symm _

end RectangularH3.DuetU2
