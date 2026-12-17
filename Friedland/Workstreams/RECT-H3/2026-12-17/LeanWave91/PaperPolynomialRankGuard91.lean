import PaperRankMinor85
import PaperJetMatrix83

/-! A single genuine physical pivot keeps a polynomial matrix at its
initial maximum rank on the corresponding open arc. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

theorem polynomial_rank_guard91 (M : Matrix I J K[X]) (t₀ : K)
    (hmax : ∀ t : K, (M.map (evalRingHom t)).rank ≤ (M.map (evalRingHom t₀)).rank) :
    ∃ d : K[X], d.eval t₀ ≠ 0 ∧
      ∀ t : K, d.eval t ≠ 0 → (M.map (evalRingHom t)).rank = (M.map (evalRingHom t₀)).rank := by
  obtain ⟨p,q,h⟩ := physical_rank_minor85 (M.map (evalRingHom t₀))
  let A := M.submatrix p q
  have ev (t : K) : A.det.eval t = ((M.map (evalRingHom t)).submatrix p q).det := by
    exact (evalRingHom t).map_det A
  refine ⟨A.det,fun h₀ => h ((ev t₀).symm.trans h₀),fun t ht => le_antisymm (hmax t) ?_⟩
  let B := (M.map (evalRingHom t)).submatrix p q
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2
    (Ne.isUnit (fun hb => ht ((ev t).trans hb)))
  have hlow := Matrix.rank_submatrix_le (M.map (evalRingHom t)) p q
  change B.rank ≤ _ at hlow
  rw [Matrix.rank_of_isUnit B hB,Fintype.card_fin] at hlow
  exact hlow

#print axioms polynomial_rank_guard91
end RectangularH3.Paper
