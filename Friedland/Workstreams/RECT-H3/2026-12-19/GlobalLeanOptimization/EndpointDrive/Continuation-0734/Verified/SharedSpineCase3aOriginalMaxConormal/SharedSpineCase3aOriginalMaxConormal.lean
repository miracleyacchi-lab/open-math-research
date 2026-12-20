import PlateauEndpoint
import SharedSpineActualTwoMaximaExist
import SharedSpineActualOriginalNormalMvChart
import SharedSpineActualFreeNormalPoly
import SharedSpineActualRawConormalRankMv
import SharedSpineActualMatrixCoordinatePivot

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

set_option maxHeartbeats 900000 in
/-- Actual two maxima in the original Case 3a coordinates. The seed lies in
the very pivot chart that supplies every admissible normal in that chart.
The pullback minor is evaluated on that chart's own free normal coordinates. -/
theorem actual_case3a_original_max_conormal (a b c : ℕ) :
    let r := expected a b c
    let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
    let X (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inl (i,j)))
    let Y (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inr (i,j)))
    let Z₃ (i : Fin r) (j : Fin c) : MvPolynomial Z ℂ := MvPolynomial.X (.inr (i,j))
    let A := originalNormalMvMatrix X Y Z₃
    ∃ (μ p : ℕ) (n q : Type) (_ : Fintype q)
      (er : Fin μ ⊕ n ≃ RawArm a b c r) (ec : Fin μ ⊕ q ≃ RawIndex a b c)
      (P : Matrix (RawIndex a b c) q (MvPolynomial Z ℂ))
      (Nmax : MvPolynomial (Z ⊕ q) ℂ),
      let B := (A.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j))).det
      B ≠ 0 ∧ Nmax ≠ 0 ∧
      (∀ x' y' z', (originalNormalMatrix x' y' z' : Matrix (RawArm a b c r) (RawIndex a b c) ℂ).rank ≤ μ) ∧
      (∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ) N, (originalNormalMatrix x' y' z').rank = μ →
        originalNormalMatrix x' y' z' *ᵥ N = 0 →
        finrank ℂ (LinearMap.range (rawNormal (a := a) (b := b) (c := c) N)) ≤ p) ∧
      (∀ v : Z → ℂ, eval v B ≠ 0 →
        (A.map (eval v)).rank = μ ∧
        (∀ u, A.map (eval v) *ᵥ (P.map (eval v) *ᵥ u) = 0) ∧
        ∀ N, A.map (eval v) *ᵥ N = 0 → ∃ u, P.map (eval v) *ᵥ u = N) ∧
      ∀ (v : Z → ℂ) (u : q → ℂ), eval v B ≠ 0 → eval (Sum.elim v u) Nmax ≠ 0 →
        finrank ℂ (LinearMap.range (rawNormal (P.map (eval v) *ᵥ u))) = p := by
  classical
  dsimp only
  let r := expected a b c
  let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
  let X (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inl (i,j)))
  let Y (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inr (i,j)))
  let Z₃ (i : Fin r) (j : Fin c) : MvPolynomial Z ℂ := MvPolynomial.X (.inr (i,j))
  let A := originalNormalMvMatrix X Y Z₃
  obtain ⟨x₀,y₀,z₀,N,μ,hRank,hMax,hN,hMaxN⟩ := original_actual_two_maxima_exist a b c r
  obtain ⟨n,q,hq,er,ec,hDet⟩ := actual_matrix_rank_coordinate_pivot _ μ hRank
  let : Fintype q := hq
  let : Fintype n := Fintype.ofInjective (er ∘ Sum.inr) (er.injective.comp Sum.inr_injective)
  let B := (A.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j))).det
  let v₀ : Z → ℂ := Sum.elim (Sum.elim (fun t => x₀ t.1 t.2) (fun t => y₀ t.1 t.2)) (fun t => z₀ t.1 t.2)
  have hA (v : Z → ℂ) : A.map (eval v) = originalNormalMatrix
      (fun i j => eval v (X i j)) (fun i j => eval v (Y i j)) (fun i j => eval v (Z₃ i j)) :=
    originalNormalMvMatrix_eval X Y Z₃ v
  have hV : A.map (eval v₀) = originalNormalMatrix x₀ y₀ z₀ := by
    rw [hA]
    simp only [X,Y,Z₃,v₀,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr]
  have hEval (v : Z → ℂ) : eval v B = ((A.map (eval v)).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det := (eval v).map_det _
  have hB₀ : eval v₀ B ≠ 0 := by rwa [hEval,hV]
  obtain ⟨P,hP⟩ := actual_original_normal_polynomial_chart X Y Z₃ er ec
    (fun x' y' z' => by simpa only [Fintype.card_fin] using hMax x' y' z')
  have hR (v : Z → ℂ) (hv : eval v B ≠ 0) : (A.map (eval v)).rank = μ := by
    have hl := Matrix.rank_submatrix_le (A.map (eval v)) (fun i => er (.inl i)) (fun j => ec (.inl j))
    rw [Matrix.rank_of_det_ne_zero (hEval v ▸ hv),Fintype.card_fin] at hl
    exact le_antisymm ((hA v).symm ▸ hMax _ _ _) hl
  obtain ⟨u₀,hu₀⟩ := (hP v₀ hB₀).2 N (by rwa [hV])
  let p := finrank ℂ (LinearMap.range (rawNormal N))
  obtain ⟨H,hH₀,hLower⟩ := actual_raw_conormal_rank_mv_guard
    (actual_free_normal_polynomial P) (Sum.elim v₀ u₀)
  have hPbound (v : Z → ℂ) (u : q → ℂ) (hv : eval v B ≠ 0) :
      finrank ℂ (LinearMap.range (rawNormal (P.map (eval v) *ᵥ u))) ≤ p := by
    exact hMaxN _ _ _ _ ((hA v) ▸ hR v hv) ((hA v) ▸ (hP v hv).1 u)
  have hBn : B ≠ 0 := fun e => hB₀ (by rw [e,map_zero])
  refine ⟨μ,p,n,q,hq,er,ec,P,H,hBn,
    fun e => hH₀ (by rw [e,map_zero]),hMax,hMaxN,?_,?_⟩
  · exact fun v hv => ⟨hR v hv,(hP v hv).1,(hP v hv).2⟩
  · intro v u hv hh
    have hLower' := hLower (Sum.elim v u) hh
    rw [actual_free_normal_polynomial_eval,actual_free_normal_polynomial_eval,hu₀] at hLower'
    exact le_antisymm (hPbound v u hv) hLower'

#print axioms actual_case3a_original_max_conormal
end RectangularH3.SharedSpine.Literal
