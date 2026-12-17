import PaperPolynomialRankGuard91

/-! A single open guard retains the maximum-rank coefficient stratum and
the support rank chosen maximal only on that stratum. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial
variable {K I J U V : Type} [Field K] [Fintype I] [Fintype J] [Fintype U] [Fintype V]

theorem polynomial_rank_nested_guard92 (M : Matrix I J K[X]) (t₀ : K) (g : K[X])
    (hg : g.eval t₀ ≠ 0)
    (hmax : ∀ t : K, g.eval t ≠ 0 →
      (M.map (evalRingHom t)).rank ≤ (M.map (evalRingHom t₀)).rank) :
    ∃ d : K[X], d.eval t₀ ≠ 0 ∧
      ∀ t : K, d.eval t ≠ 0 →
        g.eval t ≠ 0 ∧ (M.map (evalRingHom t)).rank = (M.map (evalRingHom t₀)).rank := by
  obtain ⟨p,q,h⟩ := physical_rank_minor85 (M.map (evalRingHom t₀))
  let A := M.submatrix p q
  have ev (t : K) : A.det.eval t = ((M.map (evalRingHom t)).submatrix p q).det :=
    (evalRingHom t).map_det A
  refine ⟨g*A.det, ?_, fun t ht => ?_⟩
  · rw [eval_mul, ev]
    exact mul_ne_zero hg h
  rw [eval_mul,mul_ne_zero_iff] at ht
  refine ⟨ht.1,le_antisymm (hmax t ht.1) ?_⟩
  let B := (M.map (evalRingHom t)).submatrix p q
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2
    (Ne.isUnit (fun hb => ht.2 ((ev t).trans hb)))
  have hlow := Matrix.rank_submatrix_le (M.map (evalRingHom t)) p q
  change B.rank ≤ _ at hlow
  rw [Matrix.rank_of_isUnit B hB,Fintype.card_fin] at hlow
  exact hlow

theorem coefficient_support_rank_guard92 (C : Matrix I J K[X]) (F : Matrix U V K[X]) (t₀ : K)
    (hC : ∀ t : K, (C.map (evalRingHom t)).rank ≤ (C.map (evalRingHom t₀)).rank)
    (hF : ∀ t : K, (C.map (evalRingHom t)).rank = (C.map (evalRingHom t₀)).rank →
      (F.map (evalRingHom t)).rank ≤ (F.map (evalRingHom t₀)).rank) :
    ∃ d : K[X], d.eval t₀ ≠ 0 ∧
      ∀ t : K, d.eval t ≠ 0 →
        (C.map (evalRingHom t)).rank = (C.map (evalRingHom t₀)).rank ∧
        (F.map (evalRingHom t)).rank = (F.map (evalRingHom t₀)).rank := by
  obtain ⟨g,hg,h⟩ := polynomial_rank_guard91 C t₀ hC
  obtain ⟨d,hd,hh⟩ := polynomial_rank_nested_guard92 F t₀ g hg (fun t ht => hF t (h t ht))
  exact ⟨d,hd,fun t ht => ⟨h t (hh t ht).1,(hh t ht).2⟩⟩

#print axioms coefficient_support_rank_guard92
end RectangularH3.Paper
