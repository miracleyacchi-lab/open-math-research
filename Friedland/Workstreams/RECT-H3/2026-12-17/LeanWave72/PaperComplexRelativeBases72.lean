import PaperGuardedRelativeBases70
import Mathlib.Analysis.Complex.Polynomial.Basic
open scoped Polynomial Matrix
namespace RectangularH3.Paper
open Module RectangularH3.PaperArc65
section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem complex_relative_bases72 (A B : Matrix I I ℂ[X]) (C : Fin 4 → Matrix I I ℂ[X])
    (t : ℂ) (ht : (commonRelativeGuard70 A B C).eval t ≠ 0) :
    (evalM t A).det ≠ 0 ∧ ∃ (b : Fin 4 → Basis I ℂ (I → ℂ)) (mu : Fin 4 → I → ℂ),
      ∀ i j, evalM t (C i) *ᵥ (b i j) - evalM t B *ᵥ (b i j) =
        mu i j • (evalM t A *ᵥ (b i j)) :=
  guarded_relative_bases70 A B C t ht (fun _ => IsAlgClosed.splits _)
end
#print axioms complex_relative_bases72
end RectangularH3.Paper
