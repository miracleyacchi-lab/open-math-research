import PaperCoreCommonGuard70
import PaperCoreRelativeBasis70
open scoped Polynomial Matrix
namespace RectangularH3.Paper
open Module RectangularH3.PaperArc65
section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem guarded_relative_bases70 (A B : Matrix I I ℂ[X]) (C : Fin 4 → Matrix I I ℂ[X])
    (t : ℂ) (ht : (commonRelativeGuard70 A B C).eval t ≠ 0)
    (hs : ∀ i, ((evalM t A).adjugate * (evalM t (C i)-evalM t B)).charpoly.Splits) :
    (evalM t A).det ≠ 0 ∧ ∃ (b : Fin 4 → Basis I ℂ (I → ℂ)) (mu : Fin 4 → I → ℂ),
      ∀ i j, evalM t (C i) *ᵥ (b i j) - evalM t B *ᵥ (b i j) =
        mu i j • (evalM t A *ᵥ (b i j)) := by
  obtain ⟨ha,hp⟩ := (commonRelativeGuard_eval70 A B C t).mp ht
  choose b mu h using fun i =>
    relative_basis70 (evalM t A) (evalM t B) (evalM t (C i)) ha (hs i) (hp i)
  exact ⟨ha,b,mu,h⟩
end
#print axioms guarded_relative_bases70
end RectangularH3.Paper
