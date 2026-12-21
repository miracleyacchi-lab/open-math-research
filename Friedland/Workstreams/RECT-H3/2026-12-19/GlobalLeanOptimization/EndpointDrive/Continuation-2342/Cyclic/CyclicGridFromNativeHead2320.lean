import CyclicNativeHeadSpan2320
import CyclicSpecialize2258

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial

/-- Composer with one raw seed and one physical column family. The remaining
rank obligation is exactly the *global* projected surjectivity. It is
not a stack of 25 unrelated witnesses or an assumption of full rank. -/
theorem grid_G29_of_native_head_and_tail2320 {σ J : Type*} [Fintype J]
    (M : Matrix (TensorIndex 25 47 75) J (MvPolynomial σ ℂ))
    (guard : MvPolynomial σ ℂ) (hg : guard ≠ 0)
    (index : RawYZ2320 → σ) (seed : σ → ℂ)
    (x : (σ → ℂ) → Fin 608 → Fin 25 → ℂ)
    (y : (σ → ℂ) → Fin 608 → Fin 47 → ℂ)
    (z : (σ → ℂ) → Fin 608 → Fin 75 → ℂ)
    (hframe : G29RawFrame2320 (seed ∘ index))
    (hY : ∀ g j v, pureCyclic2258 (rowDirection2320 g) (yBank2320 (seed ∘ index) g j) v
      ∈ LinearMap.range (M.map (eval seed)).mulVecLin)
    (hOwn : ∀ g u j, pureCyclic2258 (rowDirection2320 g) u (zBank2320 (seed ∘ index) g j)
      ∈ LinearMap.range (M.map (eval seed)).mulVecLin)
    (hPrev : ∀ g j u, pureCyclic2258 (rowDirection2320 g)
      (yBank2320 (seed ∘ index) (ownerPrev2320 g) j)
      (zBank2320 (seed ∘ index) (ownerPrev2320 g) u)
      ∈ LinearMap.range (M.map (eval seed)).mulVecLin)
    (hTail : Function.Surjective
      ((g29NativeQuotient2320 (seed ∘ index)).comp (M.map (eval seed)).mulVecLin))
    (hcol : ∀ t : σ → ℂ, eval t guard ≠ 0 → ∀ j : J,
      (fun p => eval t (M p j)) ∈ LinearMap.range (tangentMatrix (x t) (y t) (z t)).mulVecLin) :
    GridSpan 25 47 75 608 := by
  apply cyclic_grid_of_cleared_columns2258 M guard hg x y z seed _ hcol
  exact surjective_of_projected_and_kernel (M.map (eval seed)).mulVecLin
    (g29NativeQuotient2320 (seed ∘ index)) hTail (fun _ hT =>
      physical_seed_head_closes2320 (seed ∘ index) hframe _ hY hOwn hPrev hT)

#print axioms grid_G29_of_native_head_and_tail2320
end RectangularH3.G29OneTarget
