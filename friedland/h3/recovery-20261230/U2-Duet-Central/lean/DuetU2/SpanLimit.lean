import DuetU2.Generic
import DuetU2.Degeneration

/-!
# 張る空間の次元：極限と消滅形式

第8.28節の結びは二つの一般原理による。

* `exists_finrank_span_ge_of_limit`：多項式で径数付けたベクトルの族で、各ベクトルが
  `η^{e_k}` 倍の形なら、倍率を除いた族の `η = 0` での張る次元は、有限個を除く全ての `η` で
  元の族の張る次元以下（非零小行列式で極限前に戻す）。
* `le_finrank_span_of_annihilator`：`C` の外で零となる形式が族を全て消すなら零、という
  ときは、張る空間の次元は `|C|` 以上（第8.27節末の次元の数え方）。
-/

namespace RectangularH3.DuetU2

open Polynomial Module Submodule Matrix

variable {F : Type*} [Field F]

/-- **極限からの次元の下界。** -/
theorem exists_finrank_span_ge_of_limit [Infinite F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V V' : κ → ι → F[X]) (e : κ → ℕ) (hV : ∀ k i, V k i = X ^ e k * V' k i) (S : Finset F) :
    ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧
      finrank F (span F (Set.range fun k => fun i => (V' k i).eval 0)) ≤
        finrank F (span F (Set.range fun k => fun i => (V k i).eval ε)) := by
  classical
  set A0 : Matrix ι κ F := Matrix.of fun i k => (V' k i).eval 0 with hA0
  set r := finrank F (span F (Set.range fun k => fun i => (V' k i).eval 0))
  have hcols0 : (Set.range A0.col) = Set.range fun k => fun i => (V' k i).eval 0 := by
    congr 1
  have hr : r ≤ A0.rank := by
    rw [rank_eq_finrank_span_cols, hcols0]
  obtain ⟨rr, cc, hdet⟩ := exists_minor_of_le_rank A0 hr
  set M : Matrix ι κ F[X] := Matrix.of fun i k => V k i
  obtain ⟨ε, h1, h2, h3⟩ := exists_rank_ge_of_limit M rr cc
    (Matrix.of fun i j => V' (cc j) (rr i)) (fun _ => 0) (fun j => e (cc j))
    (fun i j => by simp [M, hV]) (by
      convert hdet using 2
      ext i j; simp [hA0]) S
  refine ⟨ε, h1, h2, ?_⟩
  have : (M.map (eval ε)).rank =
      finrank F (span F (Set.range fun k => fun i => (V k i).eval ε)) := by
    rw [rank_eq_finrank_span_cols]
    congr 2
  simpa [this] using h3

/-- **消滅形式による次元の下界。** -/
theorem le_finrank_span_of_annihilator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set (ι → F)) (C : Finset ι)
    (h : ∀ x : ι → F, (∀ i ∉ C, x i = 0) → (∀ s ∈ S, x ⬝ᵥ s = 0) → x = 0) :
    C.card ≤ finrank F (span F S) := by
  classical
  let E : (C → F) →ₗ[F] (ι → F) :=
    LinearMap.pi fun i => if hi : i ∈ C then LinearMap.proj (⟨i, hi⟩ : C) else 0
  let B : (ι → F) →ₗ[F] Module.Dual F (ι → F) :=
    LinearMap.mk₂ F (fun x y => x ⬝ᵥ y) add_dotProduct smul_dotProduct dotProduct_add
      dotProduct_smul
  let φ := (span F S).subtype.dualMap ∘ₗ B ∘ₗ E
  have hE : ∀ y i, E y i = if hi : i ∈ C then y ⟨i, hi⟩ else 0 := by
    intro y i; simp only [E, LinearMap.pi_apply]; split_ifs <;> rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hx : E y = 0 := by
      refine h (E y) (fun i hi => by rw [hE, dif_neg hi]) (fun s hs => ?_)
      have := LinearMap.congr_fun hy ⟨s, subset_span hs⟩
      simpa [φ, B] using this
    funext i
    have := congrFun hx i
    rw [hE, dif_pos i.2] at this
    simpa using this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  exact this

end RectangularH3.DuetU2
