import DuetU2.Degeneration
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# 検査の消滅と多項式による分解（第6.12節、第8.26節）

第24版第6.12節（第8.26節で再利用）の主張：`ℓ` 次の多項式行列 `M(T)` の行列式が相異なる根
`t_i` だけを持ち（`det M = c ∏ (T - t_i)`、`c ≠ 0`）、各根での左核が `ζ_i` で張られる一次元
空間なら、ベクトル多項式 `f` について
  「全ての `i` で `ζ_i ⬝ f(t_i) = 0`」 ⇔ 「`f = M g` となる多項式ベクトル `g` がある」。
論文の証明（余因子行列を掛けると各根で消え、各成分が `det M` で割り切れる）をそのまま形式化する。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix

variable {K : Type*} [Field K]

/-- 評価と行列ベクトル積の交換。 -/
theorem eval_mulVec {m n : Type*} [Fintype n] (M : Matrix m n K[X]) (g : n → K[X]) (t : K) :
    (fun k => ((M *ᵥ g) k).eval t) = (M.map (eval t)) *ᵥ (fun k => (g k).eval t) := by
  funext k
  have := (Polynomial.evalRingHom t).map_mulVec M g k
  simpa [coe_evalRingHom, Function.comp_def] using this

/-- **第6.12節の分解定理。** -/
theorem kernel_eval_iff_factor {ℓ : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin ℓ) (Fin ℓ) K[X]) (t : ι → K) (ht : Function.Injective t) (c : K)
    (hc : c ≠ 0) (hdet : M.det = C c * ∏ i, (X - C (t i)))
    (ζ : ι → Fin ℓ → K)
    (hζ : ∀ i, ζ i ᵥ* (M.map (eval (t i))) = 0)
    (hker : ∀ i (x : Fin ℓ → K), x ᵥ* (M.map (eval (t i))) = 0 → ∃ a : K, x = a • ζ i)
    (f : Fin ℓ → K[X]) :
    (∀ i, ζ i ⬝ᵥ (fun k => (f k).eval (t i)) = 0) ↔ ∃ g : Fin ℓ → K[X], f = M *ᵥ g := by
  classical
  constructor
  · intro hf
    -- h = adj(M) f は各根で消える
    set h := M.adjugate *ᵥ f with hh
    have hroot : ∀ (k : Fin ℓ) (i : ι), (h k).eval (t i) = 0 := by
      intro k i
      have e1 : (fun k => (h k).eval (t i)) =
          (M.map (eval (t i))).adjugate *ᵥ (fun k => (f k).eval (t i)) := by
        rw [hh, eval_mulVec]
        congr 1
        have := (Polynomial.evalRingHom (t i)).map_adjugate M
        simpa [RingHom.mapMatrix_apply, coe_evalRingHom] using this
      have e2 := congrFun e1 k
      rw [e2]
      -- 余因子行列の第 k 行は左核に入る
      set A := M.map (eval (t i)) with hA
      have hdetA : A.det = 0 := by
        have := (Polynomial.evalRingHom (t i)).map_det M
        rw [coe_evalRingHom, hdet] at this
        have h0 : eval (t i) (C c * ∏ j, (X - C (t j))) = 0 := by
          rw [eval_mul, eval_prod]
          refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
          simp
        rw [h0] at this
        rw [hA]
        simpa [RingHom.mapMatrix_apply, coe_evalRingHom] using this.symm
      have hrow : (fun j => A.adjugate k j) ᵥ* A = 0 := by
        have := congrArg (fun B => B k) (adjugate_mul A)
        simp only [hdetA, zero_smul] at this
        funext j
        have hj := congrFun this j
        simpa [vecMul, dotProduct, mul_apply] using hj
      obtain ⟨a, ha⟩ := hker i _ hrow
      have : (A.adjugate *ᵥ fun k => (f k).eval (t i)) k =
          (fun j => A.adjugate k j) ⬝ᵥ (fun k => (f k).eval (t i)) := rfl
      rw [this, ha, smul_dotProduct, hf i, smul_zero]
    -- よって各成分は ∏ (X - t_i) で割り切れる
    have hdvd : ∀ k, (∏ i, (X - C (t i))) ∣ h k := by
      intro k
      refine Finset.prod_dvd_of_coprime ?_ (fun i _ => ?_)
      · intro i _ j _ hij
        exact pairwise_coprime_X_sub_C ht hij
      · exact dvd_iff_isRoot.mpr (hroot k i)
    choose q hq using hdvd
    refine ⟨fun k => C c⁻¹ * q k, ?_⟩
    set P0 := ∏ i, (X - C (t i)) with hP0
    have hP00 : P0 ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (t i))
    -- M h = det M • f
    have hMh : M *ᵥ h = M.det • f := by
      rw [hh, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    have hMq : ∀ k, P0 * (M *ᵥ q) k = P0 * (C c * f k) := by
      intro k
      have e := congrFun hMh k
      have : h = fun k => P0 * q k := funext hq
      rw [this, hdet] at e
      have e' : (M *ᵥ fun k => P0 * q k) k = P0 * (M *ᵥ q) k := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [e'] at e
      rw [e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    funext k
    have e := mul_left_cancel₀ hP00 (hMq k)
    have : (M *ᵥ fun k => C c⁻¹ * q k) k = C c⁻¹ * (M *ᵥ q) k := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  · rintro ⟨g, rfl⟩ i
    rw [eval_mulVec, dotProduct_mulVec, hζ i, zero_dotProduct]

end RectangularH3.DuetU2
