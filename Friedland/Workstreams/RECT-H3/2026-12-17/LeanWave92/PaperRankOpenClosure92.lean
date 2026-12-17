import PaperNestedRankGuard92
import Mathlib.Algebra.Polynomial.Roots

/-! A polynomial rank ceiling established on a nonempty principal open
is valid on the whole affine line, including the removed parameters. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial
variable {K I J : Type} [Field K] [Infinite K] [Fintype I] [Fintype J]

theorem polynomial_rank_bound_closed92 (M : Matrix I J K[X]) (g : K[X]) (hg : g ≠ 0)
    (n : Nat) (h : ∀ t : K, g.eval t ≠ 0 → (M.map (evalRingHom t)).rank ≤ n) :
    ∀ t : K, (M.map (evalRingHom t)).rank ≤ n := by
  intro t
  obtain ⟨p,q,hP⟩ := physical_rank_minor85 (M.map (evalRingHom t))
  let A := M.submatrix p q
  have ev (s : K) : A.det.eval s = ((M.map (evalRingHom s)).submatrix p q).det :=
    (evalRingHom s).map_det A
  have hA : A.det ≠ 0 := by
    intro h0
    apply hP
    rw [← ev,h0,eval_zero]
  have hn : g*A.det ≠ 0 := mul_ne_zero hg hA
  obtain ⟨s,hs⟩ : ∃ s : K, (g*A.det).eval s ≠ 0 := by
    by_contra! he
    exact hn (Polynomial.zero_of_eval_zero _ he)
  rw [eval_mul,mul_ne_zero_iff,ev] at hs
  let B := (M.map (evalRingHom s)).submatrix p q
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 (Ne.isUnit hs.2)
  have hlow := Matrix.rank_submatrix_le (M.map (evalRingHom s)) p q
  change B.rank ≤ _ at hlow
  rw [Matrix.rank_of_isUnit B hB,Fintype.card_fin] at hlow
  exact hlow.trans (h s hs.1)

#print axioms polynomial_rank_bound_closed92
end RectangularH3.Paper
