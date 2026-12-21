import HigherRetainedNormalTarget1139
import SharedSpineSchubertGraph
import ContactOpen

namespace RectangularH3.LowDeficit
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.SharedSpine

abbrev HigherCellAtom (H I J : Type*) (E : ℕ) := HigherRetainedRecordCells H I J × Fin E

/-- Literal horizontal private block: all tests read the same retention atom. -/
noncomputable def higherHorizontalBlock1353
    {H I J : Type*} {E : ℕ} (i : H) :
    Matrix (Fin E) J (MvPolynomial (HigherCellAtom H I J E) ℂ) :=
  fun e j => X (.inl (i,j),e)

noncomputable def higherHorizontalPair1353
    {H I J : Type*} {E : ℕ} (i j : H) :
    Matrix (Fin E) (J ⊕ J) (MvPolynomial (HigherCellAtom H I J E) ℂ) :=
  fun e => Sum.elim (higherHorizontalBlock1353 (I:=I) i e) (higherHorizontalBlock1353 (I:=I) j e)

noncomputable def higherHorizontalTriple1353
    {H I J : Type*} {E : ℕ} (i j k : H) :
    Matrix (Fin E) ((J ⊕ J) ⊕ J) (MvPolynomial (HigherCellAtom H I J E) ℂ) :=
  fun e => Sum.elim (higherHorizontalPair1353 (I:=I) i j e)
    (higherHorizontalBlock1353 (I:=I) k e)

private theorem private_inj_chart1353
    {Z : Type*} {M N : Type} [Fintype M] [Fintype N]
    (A : Matrix M N (MvPolynomial Z ℂ)) (z₀ : Z → ℂ)
    (h : Function.Injective (A.map (eval z₀)).mulVec) :
    Generic (fun z : Z → ℂ => Function.Injective (A.map (eval z)).mulVec) := by
  classical
  obtain ⟨e,he⟩ := exists_pivot_rows (A.map (eval z₀)) h
  let B := A.submatrix e id
  have hRead (z : Z → ℂ) : eval z B.det = ((A.map (eval z)).submatrix e id).det :=
    (eval z).map_det _
  have hne : eval z₀ B.det ≠ 0 := by
    rw [hRead]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp he)
  refine ⟨B.det, fun hz => hne (by rw [hz,map_zero]),?_⟩
  intro z hz u v huv
  have hin := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ((hRead z) ▸ hz)))
  apply hin
  funext n
  exact congrFun huv (e n)

/-- The Schubert pullback and the physical private-plane tests meet in one
literal retained cell array. The only reference supplied is a private
rank-test point, not a second independently sampled Schubert witness. -/
theorem higher_raw_retained_chart_guard1353
    {H I J : Type} [Fintype H] [Fintype J] {E : ℕ}
    (i₁ i₂ i₃ : H) (z₀ : HigherCellAtom H I J E → ℂ)
    (h12 : Function.Injective ((higherHorizontalPair1353 (I:=I) i₁ i₂).map (eval z₀)).mulVec)
    (h13 : Function.Injective ((higherHorizontalPair1353 (I:=I) i₁ i₃).map (eval z₀)).mulVec)
    (h23 : Function.Injective ((higherHorizontalPair1353 (I:=I) i₂ i₃).map (eval z₀)).mulVec)
    (hfull : ∀ h : {h : H // h ≠ i₁ ∧ h ≠ i₂},
      Function.Surjective ((higherHorizontalTriple1353 (I:=I) i₁ i₂ h.val).map (eval z₀)).mulVec)
    (Q : MvPolynomial (HigherCellAtom H I J E) ℂ) (hQ : Q ≠ 0) :
    ∃ z : HigherCellAtom H I J E → ℂ, eval z Q ≠ 0 ∧
      Function.Injective ((higherHorizontalPair1353 (I:=I) i₁ i₂).map (eval z)).mulVec ∧
      Function.Injective ((higherHorizontalPair1353 (I:=I) i₁ i₃).map (eval z)).mulVec ∧
      Function.Injective ((higherHorizontalPair1353 (I:=I) i₂ i₃).map (eval z)).mulVec ∧
      ∀ h : {h : H // h ≠ i₁ ∧ h ≠ i₂},
        Function.Surjective ((higherHorizontalTriple1353 (I:=I) i₁ i₂ h.val).map (eval z)).mulVec := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have h₁₂ := private_inj_chart1353 _ z₀ h12
  have h₁₃ := private_inj_chart1353 _ z₀ h13
  have h₂₃ := private_inj_chart1353 _ z₀ h23
  have hQ' : Generic (fun z => eval z Q ≠ 0) := ⟨Q,hQ,fun _ h => h⟩
  have hF := generic_forall (fun h : {h : H // h ≠ i₁ ∧ h ≠ i₂} =>
    generic_surjective (higherHorizontalTriple1353 (I:=I) i₁ i₂ h.val) ⟨z₀,hfull h⟩)
  exact (hQ'.and (h₁₂.and (h₁₃.and (h₂₃.and hF)))).nonempty

#print axioms higher_raw_retained_chart_guard1353
end RectangularH3.LowDeficit
