import ChartInverse28
import TrueContact28

/-! Polynomial annihilator equations for the entire actual contact
    candidate space, derived from the addition-Jacobian kernel. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

def flat28 (a b : ℕ) : (Fin b → Fin a → ℂ) →ₗ[ℂ] (Fin b × Fin a → ℂ) where
  toFun y i := y i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def trueGenerators28
    (K : Matrix (Vel28 r a b c) (Vel28 r a b c) (MvPolynomial (TripleMarks28 r a b c) ℂ)) :
    Matrix (Fin b × Fin a) (TrueCols28 r a b c) (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
  Matrix.of fun (j,k) => Sum.elim
    (fun i => X (.inl (i,.inr j)) * X (.inl (i,.inl k)))
    (fun (i,l) => X (.inl (i,.inr j)) * K (i,.inl k) l +
      K (i,.inr (.inl j)) l * X (.inl (i,.inl k)))

theorem true_range28
    (K : Matrix (Vel28 r a b c) (Vel28 r a b c) (MvPolynomial (TripleMarks28 r a b c) ℂ))
    (z : TripleMarks28 r a b c → ℂ)
    (hK : LinearMap.range (K.map (eval z)).mulVecLin = jacKernel28 z) :
    LinearMap.range ((trueGenerators28 K).map (eval z)).mulVecLin =
      (trueSpace28 z).map (flat28 a b) := by
  have he : ((trueGenerators28 K).map (eval z)).col =
      flat28 a b ∘ (trueCols28 z (K.map (eval z))) := by
    funext i ⟨j,k⟩
    rcases i with t|⟨t,l⟩ <;>
      simp [trueGenerators28,trueCols28,component28,Radial25,flat28,pairMap28]
  rw [Matrix.range_mulVecLin,he,Set.range_comp,← Submodule.map_span,true_span28 z _ hK]

theorem true_equations28 (r a b c : ℕ) :
    ∃ F : (Fin b × Fin a) → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ,
      Contact.Generic (fun z => LinearMap.ker (sectionMap28 z F) = trueSpace28 z) := by
  classical
  obtain ⟨K,_,hK⟩ := polynomial_charts28 (jac28 r a b c)
  obtain ⟨_,F,hF⟩ := polynomial_charts28 (trueGenerators28 K)
  let F' := fun l j k => F l (j,k)
  refine ⟨F',(hK.and hF).mono ?_⟩
  intro z hz
  have he := hz.2.2.trans (true_range28 K z hz.1.1)
  have hf (y : Fin b → Fin a → ℂ) :
      (F.map (eval z)).mulVecLin (flat28 a b y) = sectionMap28 z F' y := by
    funext l
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sectionMap28,F',flat28]
  ext y
  rw [LinearMap.mem_ker,← hf,← LinearMap.mem_ker,he]
  constructor
  · rintro ⟨v,hv,he'⟩
    have h : v = y := by
      funext j k
      exact congrFun he' (j,k)
    exact h ▸ hv
  · intro hy
    exact ⟨y,hy,rfl⟩

#print axioms true_range28
#print axioms true_equations28
end
end RectangularH3.FortyEight
