import PaperSmallCoreGuardedDensity73
import PaperCoreSeedGuard70
open scoped Polynomial
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Paper

theorem rowPencil_as_line73 {I : Type*} [Fintype I] [DecidableEq I]
    (A : Fin 6 → (I → ℂ) →ₗ[ℂ] (I → ℂ)) (S : Fin 5 → Submodule ℂ (I → ℂ))
    (Δ : ∀ i : Fin 5, (I → ℂ) →ₗ[ℂ] S i) (i : Fin 6) :
    rowPencil72 A S Δ i =
      matrixLine70 (LinearMap.toMatrix' (A i)) (LinearMap.toMatrix' (slotInc67 S Δ i)) := rfl

theorem rowGuard_seed73 (b s : ℕ) (hs : 0 < s)
    (A : Fin 6 → (Fin b → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    (h0 : LinearMap.toMatrix' (A 0) = 1) (h1 : LinearMap.toMatrix' (A 1) = 1)
    (hC : ∀ i : Fin 4, LinearMap.toMatrix' (A i.succ.succ) = triSeed68 b ((i.val+1)*s) 2)
    (S : Fin 5 → Submodule ℂ (Fin b → ℂ))
    (Δ : ∀ i : Fin 5, (Fin b → ℂ) →ₗ[ℂ] S i) :
    (rowGuard72 A S Δ).eval 0 ≠ 0 := by
  simpa only [rowGuard72,rowPencil_as_line73,h0,h1,hC] using
    seed_guard_origin70 b s hs (LinearMap.toMatrix' (slotInc67 S Δ 0))
      (LinearMap.toMatrix' (slotInc67 S Δ 1))
      (fun i => LinearMap.toMatrix' (slotInc67 S Δ i.succ.succ))

#print axioms rowGuard_seed73
end RectangularH3.Paper.SmallSeam
