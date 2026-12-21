import G29OneTargetFullSparkChart
import Mathlib.LinearAlgebra.Dimension.DivisionRing

namespace RectangularH3.G29OneTarget
open Matrix

/-- With the already-selected adjacent donor frozen, take its actual span
quotient and lift a full-spark matrix to physical donor columns. -/
theorem native_next_quotient_full_spark {m n : Nat}
    (Yn : Fin m → (Fin 47 → ℂ)) (hy : LinearIndependent ℂ Yn) :
    ∃ (qn : (Fin 47 → ℂ) →ₗ[ℂ] (Fin (47-m) → ℂ))
      (Y : Fin n → (Fin 47 → ℂ)),
        LinearMap.ker qn = Submodule.span ℂ (Set.range Yn) ∧
        Function.Surjective qn ∧
        ∀ s : Fin (47-m) ↪ Fin n,
          Function.Injective (Matrix.of fun l j => qn (Y (s j)) l).mulVec := by
  let W := Submodule.span ℂ (Set.range Yn)
  have hdim : Module.finrank ℂ W = m := by
    simpa [W] using finrank_span_eq_card hy
  have hb := W.finrank_quotient_add_finrank
  rw [hdim, Module.finrank_fin_fun] at hb
  have hq : Module.finrank ℂ ((Fin 47 → ℂ) ⧸ W) =
      Module.finrank ℂ (Fin (47-m) → ℂ) := by
    rw [Module.finrank_fin_fun]
    omega
  let e := LinearEquiv.ofFinrankEq ((Fin 47 → ℂ) ⧸ W) (Fin (47-m) → ℂ) hq
  let qn := e.toLinearMap.comp W.mkQ
  have hs : Function.Surjective qn := e.surjective.comp W.mkQ_surjective
  obtain ⟨V,hV⟩ := exists_full_spark_row_matrix (I := Fin n) (47-m)
  choose Y hY using fun j => hs (V.col j)
  refine ⟨qn,Y,?_,hs,fun s => ?_⟩
  · ext x
    simp [qn, W]
  · have he : (Matrix.of fun l j => qn (Y (s j)) l) = V.submatrix id s := by
      ext l j
      exact congrFun (hY (s j)) l
    rw [he]
    exact hV s

#print axioms native_next_quotient_full_spark
end RectangularH3.G29OneTarget
