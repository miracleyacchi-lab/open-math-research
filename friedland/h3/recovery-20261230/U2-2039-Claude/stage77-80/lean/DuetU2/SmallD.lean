import DuetU2.SmallC
import DuetU2.Annihilator

/-!
# 第8.40節：極限の列族の階数（P < 2l）

列族（通常列 `Y_h ⊗ z_h` と、番号付きの位置 `q` の差商列 `F_{q,h} ⊗ z_h`）を `ε` の多項式で書き
（`VP`）、`ε^{E(q-1)}` で割った族 `VPp` の `ε = 0` での値の張る次元が `K l - B₀` 以上であること
（`small_lower`）を示す。消滅形式 `X` から評価ベクトル `x_q = Σ_m ζ_{h m} X(q, m) ∈ ker N_e` を作ると
極限の関係（`LimRel`）を満たし、`SmallB` により固有基底の (72) の解へ単射に移る。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

variable {P p l v K : ℕ}

/-- 番号付きの位置の集合。 -/
noncomputable def NsetP (b : ℕ → ℕ) (S o : ℕ) : Finset ℕ :=
  open Classical in (range (Qm b S o + 1)).filter (isNum b S)

theorem card_NsetP (b : ℕ → ℕ) (S o : ℕ) : (NsetP b S o).card = cntP b S (Qm b S o) := by
  classical
  unfold NsetP cntP; congr 1

theorem mem_NsetP {b : ℕ → ℕ} {S o q : ℕ} : q ∈ NsetP b S o ↔ q ≤ Qm b S o ∧ isNum b S q := by
  classical
  unfold NsetP; simp only [mem_filter, mem_range]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

variable (hp : p ≤ P) (θ lam : Fin P → ℂ) (b : ℕ → ℕ) (S o : ℕ) (ζ : Fin P → Fin l → ℂ)

/-- 列族の添字。 -/
abbrev KIdx := Fin P ⊕ (NsetP b S o × Fin P)

/-- 列族（`ε` の多項式）。 -/
noncomputable def VP : KIdx (P := P) b S o → Fin K × Fin l → ℂ[X]
  | Sum.inl h => fun x => YP hp θ lam b S o h x.1 * C (ζ h x.2)
  | Sum.inr (q, h) => fun x => FP (θ := θ) (lam := lam) b S o q h x.1 * C (ζ h x.2)

/-- 割った列族。 -/
noncomputable def VPp : KIdx (P := P) b S o → Fin K × Fin l → ℂ[X]
  | Sum.inl h => fun x => YP hp θ lam b S o h x.1 * C (ζ h x.2)
  | Sum.inr (q, h) => fun x => FPp (θ := θ) (lam := lam) b S o q h x.1 * C (ζ h x.2)

/-- 冪。 -/
noncomputable def eP : KIdx (P := P) b S o → ℕ
  | Sum.inl _ => 0
  | Sum.inr (q, _) => Ee b S o ((q : ℕ) - 1)

variable {θ lam b S o ζ}

theorem VP_eq (hθ : ∀ h, θ h ^ 3 = 1) (k : KIdx (P := P) b S o) (x : Fin K × Fin l) :
    VP (K := K) hp θ lam b S o ζ k x = X ^ eP b S o k * VPp hp θ lam b S o ζ k x := by
  rcases k with h | ⟨q, h⟩
  · simp [VP, VPp, eP]
  · simp only [VP, VPp, eP]
    obtain ⟨hqQ, hqn⟩ := mem_NsetP.mp q.2
    rw [FP_eq hqn hqQ hθ]; ring

/-- 評価ベクトル `x_q(h) = Σ_m ζ_{h m} X(q, m)`。 -/
noncomputable def xOf (ζ : Fin P → Fin l → ℂ) (X : Fin K × Fin l → ℂ) (q : ℕ) (h : Fin P) : ℂ :=
  if hq : q < K then ∑ m, ζ h m * X (⟨q, hq⟩, m) else 0

theorem sum_fin_ite (f : Fin K → ℂ) (n : ℕ) (a : ℂ) (hn : n < K) :
    ∑ r : Fin K, (if (r : ℕ) = n then a else 0) * f r = a * f ⟨n, hn⟩ := by
  rw [Fintype.sum_eq_single ⟨n, hn⟩ (fun r hr => by
    rw [if_neg (fun h => hr (Fin.ext h)), zero_mul])]
  simp

theorem dot_xOf (X : Fin K × Fin l → ℂ) (y : Fin K → ℂ) (h : Fin P) :
    X ⬝ᵥ (fun x => y x.1 * ζ h x.2) = ∑ r : Fin K, y r * xOf ζ X r h := by
  rw [dot_tensor]
  refine sum_congr rfl (fun r _ => ?_)
  simp [xOf, r.2, dotProduct]

/-- **極限の消滅形式は極限の関係を満たす。** -/
theorem limrel_of_ann (hK : K = startP b S + b S + 2) (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hθ : ∀ h, θ h ^ 3 = 1) (hlam : ∀ h, lam h ≠ 0) (Ne : Fin v → Fin P → ℂ)
    (hζU : ∀ m c, ∑ h, Ne c h * ζ h m = 0) (X : Fin K × Fin l → ℂ)
    (hX : X ∈ ann (Set.range fun k => fun x => (VPp (K := K) hp θ lam b S o ζ k x).eval 0)) :
    LimRel b S o lam θ Ne (xOf ζ X) := by
  classical
  have hθ0 : ∀ h, θ h ≠ 0 := fun h h0 => by have := hθ h; rw [h0] at this; norm_num at this
  have hθ6 : ∀ h, θ h ^ 6 = 1 := fun h => by rw [show 6 = 3 * 2 by rfl, pow_mul, hθ h, one_pow]
  have hθ4 : ∀ h, θ h ^ 4 = θ h := fun h => by rw [show 4 = 3 + 1 by rfl, pow_add, hθ h, one_mul, pow_one]
  have hvan : ∀ k, X ⬝ᵥ (fun x => (VPp (K := K) hp θ lam b S o ζ k x).eval 0) = 0 :=
    fun k => (mem_ann.mp hX) _ ⟨k, rfl⟩
  have ho3 : o ≤ startP b S + b S + 2 := by
    rcases ho with ⟨rfl, -⟩ | ⟨rfl, -, hS1⟩
    · omega
    · have := startP_ge b S; omega
  refine ⟨fun q hq c => ?_, fun h => ?_, fun i hi m hm1 hm h => ?_⟩
  · -- `x_q ∈ ker N_e`
    simp only [xOf, show q < K by omega, dif_pos, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero (fun m _ => ?_)
    rw [← zero_mul (X (⟨q, by omega⟩, m)), ← hζU m c, sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  · -- 通常列
    have := hvan (Sum.inl h)
    have e : (fun x : Fin K × Fin l => (VPp (K := K) hp θ lam b S o ζ (Sum.inl h) x).eval 0) =
        fun x => (YP hp θ lam b S o h x.1).eval 0 * ζ h x.2 := by
      funext x; simp [VPp]
    rw [e, dot_xOf (ζ := ζ) X (fun r => (YP hp θ lam b S o h r).eval 0) h] at this
    simp only [YP_eval0, sum_mul, ite_mul, zero_mul] at this
    rw [sum_comm] at this
    rw [← this]
    refine sum_congr rfl (fun ρ hρ => ?_)
    have hρ' : startP b S + b S + 2 - o + ρ < K := by have := mem_range.mp hρ; omega
    rw [Fintype.sum_eq_single ⟨_, hρ'⟩ (fun r hr => by rw [if_neg (fun h' => hr (Fin.ext h'))])]
    simp [xOf, hρ']
  · -- 番号付きの位置
    set q := startP b i + m with hqdef
    have hqn : isNum b S q := isNum_mid hi hm1 hm
    have hqQ : q ≤ Qm b S o := by
      unfold Qm
      rcases ho with ⟨rfl, -⟩ | ⟨rfl, hb0, hS1⟩
      · have : startP b i + b i ≤ startP b S + b S := by
          rcases Nat.lt_or_ge i S with h' | h'
          · have := startP_mono b (show i + 1 ≤ S by omega); rw [startP_succ] at this; omega
          · rw [show i = S by omega]
        omega
      · have hiS : i < S := by
          by_contra h'; have : i = S := by omega
          subst this; omega
        have := startP_mono b (show i + 1 ≤ S by omega); rw [startP_succ] at this; omega
    have hqK : q < K := by unfold Qm at hqQ; omega
    have hv := hvan (Sum.inr (⟨q, mem_NsetP.mpr ⟨hqQ, hqn⟩⟩, h))
    have e : (fun x : Fin K × Fin l =>
        (VPp (K := K) hp θ lam b S o ζ (Sum.inr (⟨q, mem_NsetP.mpr ⟨hqQ, hqn⟩⟩, h)) x).eval 0) =
        fun x => (FPp (θ := θ) (lam := lam) b S o q h x.1).eval 0 * ζ h x.2 := by
      funext x; simp [VPp]
    rw [e, dot_xOf (ζ := ζ) X (fun r => (FPp (θ := θ) (lam := lam) b S o q h r).eval 0) h] at hv
    simp only [FPp_eval0 hqn hqQ hbpos hlam, add_mul, sum_add_distrib, ite_mul, zero_mul] at hv
    have hq1 : 1 ≤ q := by omega
    -- 三つの和を評価する
    have s1 : ∑ r : Fin K, (if (r : ℕ) = q then -(θ h ^ 4) / lam h * xOf ζ X r h else 0) =
        -(θ h ^ 4) / lam h * xOf ζ X q h := by
      rw [Fintype.sum_eq_single ⟨q, hqK⟩ (fun r hr => by rw [if_neg (fun h' => hr (Fin.ext h'))])]
      simp [xOf, hqK]
    have s2 : ∑ r : Fin K, (if (r : ℕ) + 1 = q then θ h ^ 4 * xOf ζ X r h else 0) =
        θ h ^ 4 * xOf ζ X (q - 1) h := by
      rw [Fintype.sum_eq_single ⟨q - 1, by omega⟩ (fun r hr => by
        rw [if_neg (fun h' => hr (Fin.ext (by simp; omega)))])]
      simp [xOf, show q - 1 < K by omega, show q - 1 + 1 = q by omega]
    have s3 : ∑ r : Fin K, (if (r : ℕ) + 2 = q ∧ ¬ isNum b S (q - 1) then θ h ^ 2 * xOf ζ X r h else 0) =
        if m = 1 ∧ 1 ≤ i then θ h ^ 2 * xOf ζ X (startP b i - 1) h else 0 := by
      have hiff : (2 ≤ q ∧ ¬ isNum b S (q - 1)) ↔ (m = 1 ∧ 1 ≤ i) := by
        rw [hqdef, isNum_pred_iff hi hm1 hm]
        have := startP_ge b i
        constructor
        · rintro ⟨h2, h3⟩
          refine ⟨by omega, ?_⟩
          by_contra hi0
          have : i = 0 := by omega
          subst this; simp [startP] at h2; omega
        · rintro ⟨rfl, hi1⟩; omega
      by_cases hc : m = 1 ∧ 1 ≤ i
      · rw [if_pos hc]
        have h2 := (hiff.mpr hc).1
        rw [Fintype.sum_eq_single ⟨q - 2, by omega⟩ (fun r hr => by
          rw [if_neg (fun h' => hr (Fin.ext (by simp; omega)))])]
        simp only [show q - 2 + 2 = q by omega, (hiff.mpr hc).2, not_false_eq_true, and_self, if_true]
        simp [xOf, show q - 2 = startP b i - 1 by omega]
      · rw [if_neg hc]
        refine sum_eq_zero (fun r _ => if_neg (fun h' => hc (hiff.mp ⟨by omega, h'.2⟩)))
    rw [s1, s2, s3] at hv
    rw [show startP b i + m - 1 = q - 1 by omega]
    have hLL : lam h * (lam h)⁻¹ = 1 := mul_inv_cancel₀ (hlam h)
    have e6 := hθ6 h
    have e4 := hθ4 h
    by_cases hc : m = 1 ∧ 1 ≤ i
    · rw [if_pos hc] at hv ⊢
      linear_combination (-(lam h) * θ h ^ 2) * hv + (lam h * xOf ζ X (q - 1) h - xOf ζ X q h) * e6 +
        lam h * xOf ζ X (startP b i - 1) h * e4 + (-(θ h ^ 6) * xOf ζ X q h) * hLL
    · rw [if_neg hc] at hv ⊢
      linear_combination (-(lam h) * θ h ^ 2) * hv + (lam h * xOf ζ X (q - 1) h - xOf ζ X q h) * e6 +
        (-(θ h ^ 6) * xOf ζ X q h) * hLL

end RectangularH3.DuetU2
