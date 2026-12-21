import HigherRawRetainedChartWitness1353

namespace RectangularH3.LowDeficit
open Matrix MvPolynomial

/-- The private-column ranks are supplied in the *same* retained list as
all pair and triple tests and the Schubert polynomial. Triple onto by
itself does not imply these ranks, so we include the actual private
minors rather than silently using an abstract full owner. -/
theorem higher_retained_full_owner_guard1445
    {H I J D : Type} [Fintype H] [Fintype J] {E : ℕ}
    (i₁ i₂ i₃ : H) (h12 : i₁ ≠ i₂) (h13 : i₃ ≠ i₁) (h23 : i₃ ≠ i₂)
    (e : Fin E ≃ J ⊕ (J ⊕ D)) (d : D ↪ J)
    (Q : MvPolynomial (HigherCellAtom H I J E) ℂ) (hQ : Q ≠ 0) :
    ∃ z : HigherCellAtom H I J E → ℂ, eval z Q ≠ 0 ∧
      (∀ h : H, Function.Injective ((higherHorizontalBlock1353 (I:=I) h).map (eval z)).mulVec) ∧
      Function.Injective ((higherHorizontalPair1353 (I:=I) i₁ i₂).map (eval z)).mulVec ∧
      Function.Injective ((higherHorizontalPair1353 (I:=I) i₁ i₃).map (eval z)).mulVec ∧
      Function.Injective ((higherHorizontalPair1353 (I:=I) i₂ i₃).map (eval z)).mulVec ∧
      ∀ h : {h : H // h ≠ i₁ ∧ h ≠ i₂},
        Function.Surjective ((higherHorizontalTriple1353 (I:=I) i₁ i₂ h.val).map (eval z)).mulVec := by
  classical
  let p (j : J) : Fin E := e.symm (.inl j)
  have hp : Function.Injective p := e.symm.injective.comp Sum.inl_injective
  let A (h : H) := (higherHorizontalBlock1353 (I:=I) (J:=J) h).submatrix p id
  let z₁ : HigherCellAtom H I J E → ℂ := fun (q,r) =>
    match q with
    | .inl (_,j) => if r = p j then 1 else 0
    | .inr _ => 0
  have hRead (h : H) (z : HigherCellAtom H I J E → ℂ) :
      eval z (A h).det = ((A h).map (eval z)).det := (eval z).map_det _
  have hAt (h : H) : (A h).map (eval z₁) = 1 := by
    ext i j
    change eval z₁ (X (.inl (h,j),p i)) = _
    rw [MvPolynomial.eval_X]
    change (if p i = p j then 1 else 0) = _
    simp only [hp.eq_iff,Matrix.one_apply]
  have hA (h : H) : (A h).det ≠ 0 := by
    intro hz
    have he := hRead h z₁
    rw [hz,map_zero,hAt,Matrix.det_one] at he
    exact zero_ne_one he
  let Z := Q * ∏ h, (A h).det
  obtain ⟨z₀,h₁₂,h₁₃,h₂₃,hT⟩ :=
    higher_raw_retained_chart_witness1353 (I:=I) i₁ i₂ i₃ h12 h13 h23 e d
  obtain ⟨z,hz,h12',h13',h23',hT'⟩ :=
    higher_raw_retained_chart_guard1353 i₁ i₂ i₃ z₀ h₁₂ h₁₃ h₂₃ hT Z
      (mul_ne_zero hQ (Finset.prod_ne_zero_iff.mpr fun h _ => hA h))
  have hprod : eval z Q * (∏ h, eval z (A h).det) ≠ 0 := by
    simpa only [Z,map_mul,map_prod] using hz
  refine ⟨z,left_ne_zero_of_mul hprod,?_,h12',h13',h23',hT'⟩
  intro h u v huv
  have hn := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod) h (Finset.mem_univ h)
  have hu : IsUnit ((A h).map (eval z)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ((hRead h z) ▸ hn))
  apply Matrix.mulVec_injective_iff_isUnit.mpr hu
  funext j
  exact congrFun huv (p j)

#print axioms higher_retained_full_owner_guard1445
end RectangularH3.LowDeficit
