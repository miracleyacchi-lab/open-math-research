import DuetU2.SpanLimit

/-!
# 接空間の極限原理（第7.77節 補題7.33 の枠組み）

`ComplexSpanD a b c r` は U2 の公式の目標 `ComplexSpan a b c r`（`Target.lean`）と字句どおり同じ定義で、
`r` 点での接空間の和が全テンソル空間であること。

`complexSpan_of_limit`：点の座標が `ε` の多項式で、接ベクトルの多項式係数の結合 `V_k(ε)` が
`V_k = ε^{e_k} V'_k` と割れて `V'_k(0)` が全空間を張るなら、`ComplexSpanD a b c r`。
論文の δ、θ、η の極限は、指数を一つの `ε` の冪に並べてこの形に書く。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

/-- U2 の `ComplexSpan` と同じ定義。 -/
def ComplexSpanD (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

variable {a b c r : ℕ}

/-- 接写像 `(u, v, w) ↦ Σ_t (u_t⊗y_t⊗z_t + x_t⊗v_t⊗z_t + x_t⊗y_t⊗w_t)`（平坦化した座標）。 -/
noncomputable def tanMap (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) :
    ((Fin r → Fin a → ℂ) × (Fin r → Fin b → ℂ) × (Fin r → Fin c → ℂ)) →ₗ[ℂ]
      (Fin a × Fin b × Fin c → ℂ) where
  toFun uvw := fun ijk => ∑ t, (uvw.1 t ijk.1 * (y t ijk.2.1 * z t ijk.2.2) +
    x t ijk.1 * (uvw.2.1 t ijk.2.1 * z t ijk.2.2) + x t ijk.1 * (y t ijk.2.1 * uvw.2.2 t ijk.2.2))
  map_add' p q := by
    funext ijk; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  map_smul' s p := by
    funext ijk; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)

theorem complexSpan_of_range (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (h : LinearMap.range (tanMap x y z) = ⊤) : ComplexSpanD a b c r := by
  refine ⟨x, y, z, fun T => ?_⟩
  obtain ⟨uvw, huvw⟩ := (LinearMap.range_eq_top.mp h) (fun ijk => T ijk.1 ijk.2.1 ijk.2.2)
  refine ⟨uvw.1, uvw.2.1, uvw.2.2, fun i j k => ?_⟩
  have := congrFun huvw (i, j, k)
  simp only [tanMap, LinearMap.coe_mk, AddHom.coe_mk] at this
  exact this.symm

/-- **極限原理。** 多項式の点 `X, Y, Z` と、接ベクトルの多項式結合 `V k = Σ_t (U⊗Y⊗Z + X⊗Vv⊗Z + X⊗Y⊗W)`。 -/
theorem complexSpan_of_limit {κ : Type*} [Fintype κ]
    (X : Fin r → Fin a → ℂ[X]) (Y : Fin r → Fin b → ℂ[X]) (Z : Fin r → Fin c → ℂ[X])
    (U : κ → Fin r → Fin a → ℂ[X]) (Vv : κ → Fin r → Fin b → ℂ[X]) (W : κ → Fin r → Fin c → ℂ[X])
    (V' : κ → Fin a × Fin b × Fin c → ℂ[X]) (e : κ → ℕ)
    (hV : ∀ k ijk, ∑ t, (U k t ijk.1 * (Y t ijk.2.1 * Z t ijk.2.2) +
      X t ijk.1 * (Vv k t ijk.2.1 * Z t ijk.2.2) + X t ijk.1 * (Y t ijk.2.1 * W k t ijk.2.2)) =
        Polynomial.X ^ e k * V' k ijk)
    (hspan : span ℂ (Set.range fun k => fun ijk => (V' k ijk).eval 0) = ⊤) :
    ComplexSpanD a b c r := by
  classical
  set V : κ → Fin a × Fin b × Fin c → ℂ[X] := fun k ijk => ∑ t, (U k t ijk.1 * (Y t ijk.2.1 * Z t ijk.2.2) +
      X t ijk.1 * (Vv k t ijk.2.1 * Z t ijk.2.2) + X t ijk.1 * (Y t ijk.2.1 * W k t ijk.2.2)) with hVdef
  obtain ⟨ε, -, -, hε⟩ := exists_finrank_span_ge_of_limit V V' e (fun k ijk => hV k ijk) ∅
  set x : Fin r → Fin a → ℂ := fun t i => (X t i).eval ε
  set y : Fin r → Fin b → ℂ := fun t j => (Y t j).eval ε
  set z : Fin r → Fin c → ℂ := fun t k => (Z t k).eval ε
  apply complexSpan_of_range x y z
  have hsub : span ℂ (Set.range fun k => fun ijk => (V k ijk).eval ε) ≤ LinearMap.range (tanMap x y z) := by
    rw [span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨(fun t i => (U k t i).eval ε, fun t j => (Vv k t j).eval ε, fun t l => (W k t l).eval ε), ?_⟩
    funext ijk
    simp only [tanMap, LinearMap.coe_mk, AddHom.coe_mk, hVdef, eval_finsetSum, eval_add, eval_mul, x, y, z]
  have hfull : finrank ℂ (Fin a × Fin b × Fin c → ℂ) ≤
      finrank ℂ (LinearMap.range (tanMap x y z)) := by
    have h1 : finrank ℂ (span ℂ (Set.range fun k => fun ijk => (V' k ijk).eval 0)) =
        finrank ℂ (Fin a × Fin b × Fin c → ℂ) := by rw [hspan, finrank_top]
    rw [← h1]
    exact hε.trans (Submodule.finrank_mono hsub)
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hfull)

end RectangularH3.DuetU2
