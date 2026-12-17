import PaperCoreSpectrumOpen68
open scoped Polynomial BigOperators
namespace RectangularH3.Paper
open RectangularH3.PaperArc65
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def relativeAdjPencil70 (A B C : Matrix ι ι ℂ[X]) : Matrix ι ι ℂ[X] :=
  A.adjugate * (C-B)

theorem relativeAdjPencil_eval70 (A B C : Matrix ι ι ℂ[X]) (t : ℂ) :
    evalM t (relativeAdjPencil70 A B C) =
      (evalM t A).adjugate * (evalM t C-evalM t B) := by
  let F : Matrix ι ι ℂ[X] →+* Matrix ι ι ℂ := (Polynomial.evalRingHom t).mapMatrix
  change F (A.adjugate * (C-B)) = _
  rw [map_mul,map_sub]
  change evalM t A.adjugate * (evalM t C-evalM t B)=_
  rw [eval_adjugate]

noncomputable def commonRelativeGuard70 (A B : Matrix ι ι ℂ[X])
    (C : Fin 4 → Matrix ι ι ℂ[X]) : ℂ[X] :=
  A.det * ∏ i, sepMatrixGuard68 (relativeAdjPencil70 A B (C i))

theorem commonRelativeGuard_eval70 (A B : Matrix ι ι ℂ[X])
    (C : Fin 4 → Matrix ι ι ℂ[X]) (t : ℂ) :
    (commonRelativeGuard70 A B C).eval t≠0 ↔
      (evalM t A).det≠0 ∧ ∀ i,
        ((evalM t A).adjugate * (evalM t (C i)-evalM t B)).charpoly.Separable := by
  change Polynomial.evalRingHom t
    (A.det * ∏ i, sepMatrixGuard68 (relativeAdjPencil70 A B (C i)))≠0 ↔ _
  rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff]
  simp only [Polynomial.coe_evalRingHom, ←PaperArc65.eval_det]
  constructor
  · rintro ⟨hd,hs⟩
    refine ⟨hd,fun i => ?_⟩
    have h := (sepMatrixGuard_eval68 (relativeAdjPencil70 A B (C i)) t).1
      (hs i (Finset.mem_univ i))
    rwa [relativeAdjPencil_eval70] at h
  · rintro ⟨hd,hs⟩
    refine ⟨hd,fun i _ => (sepMatrixGuard_eval68 (relativeAdjPencil70 A B (C i)) t).2 ?_⟩
    rw [relativeAdjPencil_eval70]
    exact hs i
end
#print axioms commonRelativeGuard_eval70
end RectangularH3.Paper
