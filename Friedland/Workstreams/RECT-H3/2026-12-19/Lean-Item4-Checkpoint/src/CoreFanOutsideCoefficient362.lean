import CoreFanContactTensor286

/-! Close the linear-algebra step of EXACT_CONTACT_FLAG §1: equality of
nonzero ranks for outside coefficient projections and the actual moving
radial condition force every outside coefficient to vanish. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped TensorProduct

theorem fan_outside_coeff_zero_of_spanning_marks362
    {K V W I Rel : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (outside : I → Prop) (x : I → V)
    (coef : Rel → I → K)
    (G : Module.Dual K (V ⊗[K] W)) (hG : G≠0)
    (hspan : Submodule.span K (Set.range (fun i : {i : I // outside i} => x i))=⊤)
    (hMove : ∀ (ρ : Rel) (i : I), outside i → coef ρ i≠0 →
      ∀ y : W, G (x i ⊗ₜ[K] y)=0)
    (hSym : ∀ (ρ : Rel) (i j : I), outside i → outside j → coef ρ i≠0 →
      ∃ σ : Rel, coef σ j≠0) :
    ∀ (ρ : Rel) (i : I), outside i → coef ρ i=0 := by
  intro ρ i hi
  by_contra hc
  apply hG
  apply TensorProduct.ext'
  intro u y
  let f : V →ₗ[K] K := G.comp ((TensorProduct.mk K V W).flip y)
  have htop : (⊤ : Submodule K V)≤ker f := by
    rw [← hspan,Submodule.span_le]
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨σ,hσ⟩ := hSym ρ i j hi hj hc
    exact hMove σ j hj hσ y
  have hz : f u=0 := htop (by simp)
  exact hz

#print axioms fan_outside_coeff_zero_of_spanning_marks362
end RectangularH3.FortyEight.SmallWide
