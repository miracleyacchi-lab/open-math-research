import SharedSpineActualOutsideMinorPolynomial
import SharedSpineActualAllLocalCommonChart

namespace RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial

/-- One original raw/free-normal point for the local moving-support
pivots and all fixed-label outside minors. The remaining guard G can
contain the genuine Schubert incidence polynomial and the rank caps;
it has to be nonzero in this very same ring, not in a differently
parameterized quotient. -/
theorem actual_common_local_and_outside_in_normal_chart
    {Z q I : Type} [Fintype q] [Fintype I]
    {a b c r w : ℕ}
    (X : Fin r → Fin a → MvPolynomial Z ℂ)
    (Y : Fin r → Fin b → MvPolynomial Z ℂ)
    (Z₃ : Fin r → Fin c → MvPolynomial Z ℂ)
    (P : Matrix (RawIndex a b c) q (MvPolynomial Z ℂ))
    (ρ : I → Vel a b) (keep : Fin w ↪ Fin r)
    (outRows : {i : Fin r // i ∉ Set.range keep} → Fin w → Vel a b)
    (G : MvPolynomial (Z ⊕ q) ℂ) (hG : G ≠ 0)
    (hLocal : ∀ i : Fin r, ∃ (v : Z → ℂ) (u : q → ℂ),
      (actual_static_support_restriction (P.map (eval v) *ᵥ u)
        (fun j => eval v (X i j)) (fun j => eval v (Y i j)) ρ).rank = w)
    (hOut : ∀ i : {i : Fin r // i ∉ Set.range keep}, ∃ (v : Z → ℂ) (u : q → ℂ),
      Matrix.det (Matrix.of (fun k j : Fin w =>
        rawNormal (P.map (eval v) *ᵥ u) (fun l => eval v (Z₃ (keep j) l))
          (pairD (fun l => eval v (X i.val l)) (outRows i k).1
            (fun l => eval v (Y i.val l)) (outRows i k).2))) ≠ 0) :
    ∃ (v : Z → ℂ) (u : q → ℂ), eval (Sum.elim v u) G ≠ 0 ∧
      (∀ i : Fin r, ∃ (n q' : Type) (_ : Fintype q') (er : Fin w ⊕ n ≃ I) (ec : Fin w ⊕ q' ≃ Fin c),
        ((actual_static_support_restriction (P.map (eval v) *ᵥ u)
          (fun j => eval v (X i j)) (fun j => eval v (Y i j)) ρ).submatrix
          (fun j => er (.inl j)) (fun j => ec (.inl j))).det ≠ 0) ∧
      ∀ i : {i : Fin r // i ∉ Set.range keep},
        Matrix.det (Matrix.of (fun k j : Fin w =>
          rawNormal (P.map (eval v) *ᵥ u) (fun l => eval v (Z₃ (keep j) l))
            (pairD (fun l => eval v (X i.val l)) (outRows i k).1
              (fun l => eval v (Y i.val l)) (outRows i k).2))) ≠ 0 := by
  classical
  let H (i : {i : Fin r // i ∉ Set.range keep}) :=
    actual_outside_minor_polynomial (actual_free_normal_polynomial P)
      (fun j => MvPolynomial.rename Sum.inl (X i.val j))
      (fun j => MvPolynomial.rename Sum.inl (Y i.val j))
      (fun j k => MvPolynomial.rename Sum.inl (Z₃ (keep j) k)) (outRows i)
  have hH (i : {i : Fin r // i ∉ Set.range keep}) (v : Z → ℂ) (u : q → ℂ) :
      eval (Sum.elim v u) (H i) = Matrix.det (Matrix.of (fun k j : Fin w =>
        rawNormal (P.map (eval v) *ᵥ u) (fun l => eval v (Z₃ (keep j) l))
          (pairD (fun l => eval v (X i.val l)) (outRows i k).1
            (fun l => eval v (Y i.val l)) (outRows i k).2))) := by
    dsimp only [H]
    rw [actual_outside_minor_polynomial_eval,actual_free_normal_polynomial_eval]
    simp only [actual_free_normal_lift_raw_eval]
  have hHN (i : {i : Fin r // i ∉ Set.range keep}) : H i ≠ 0 := by
    obtain ⟨v,u,h⟩ := hOut i
    intro hZ
    exact h (by rw [← hH,hZ,map_zero])
  have hProd : (∏ i, H i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hHN i)
  obtain ⟨v,u,hu,hPiv⟩ := actual_all_local_support_pivots_in_one_normal_chart X Y P ρ
      (G * ∏ i, H i) (mul_ne_zero hG hProd) hLocal
  rw [map_mul, map_prod] at hu
  exact ⟨v,u,left_ne_zero_of_mul hu,hPiv,fun i =>
    hH i v u ▸ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hu) i (Finset.mem_univ i)⟩

#print axioms actual_common_local_and_outside_in_normal_chart
end RectangularH3.SharedSpine.Literal
