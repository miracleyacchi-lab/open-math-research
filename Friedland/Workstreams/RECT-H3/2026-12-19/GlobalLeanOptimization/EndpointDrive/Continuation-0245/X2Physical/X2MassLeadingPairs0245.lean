import X2MassPairFrame0245
import X2ShortRetained0245
import Mathlib.LinearAlgebra.StdBasis

namespace RectangularH3.X2
open Module LinearMap
variable {k A B C : Type*} [Field k] [Fintype A] [Fintype B] [Fintype C]

noncomputable def massPairedLeading0245 (a : A ⊕ C) :
    A ⊕ B → PairLabels0134 A B C → k := by
  classical
  exact massPairFrame0245 a ∘
    LinearEquiv.sumArrowLequivProdArrow A B k k ∘ Pi.basisFun k (A⊕B)

theorem mass_pair_leading_basis_0245 (a : A ⊕ C) :
    let w := massPairedLeading0245 (B:=B) (k:=k) a
    LinearIndependent k w ∧ (∀ i, ∑ l, w i l = 0) ∧
      Submodule.span k (Set.range w) = LinearMap.range (massPairFrame0245 a) ∧
      Submodule.span k (Set.range (w ∘ Sum.inl)) = LinearMap.range (massPairSubframe0245 a) := by
  classical
  let f := LinearEquiv.sumArrowLequivProdArrow A B k k
  let g := (massPairFrame0245 (B:=B) (k:=k) a).comp f.toLinearMap
  let b := Pi.basisFun k (A⊕B)
  have hb : massPairedLeading0245 a = g ∘ b := rfl
  have hInject : Function.Injective g :=
    (mass_pair_frame_injective_0245 a).comp f.injective
  have hRange : LinearMap.range g = LinearMap.range (massPairFrame0245 a) := by
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
  have ha : (massPairedLeading0245 a) ∘ Sum.inl =
      massPairSubframe0245 a ∘ Pi.basisFun k A := by
    funext j
    change massPairFrame0245 a (f (b (.inl j))) =
      massPairFrame0245 a ((Pi.basisFun k A) j,(0:B→k))
    congr 1
    apply Prod.ext
    · funext l
      by_cases h : j=l
      · subst l; simp [f,b,Pi.basisFun_apply]
      · simp [f,b,Pi.basisFun_apply,h,Ne.symm h]
    · funext l
      simp [f,b,Pi.basisFun_apply]
  refine ⟨by rw [hb]; exact b.linearIndependent.map' g (LinearMap.ker_eq_bot.mpr hInject),
    fun i => mass_pair_total_zero_0245 a _,?_,?_⟩
  · rw [hb,Set.range_comp,Submodule.span_image,b.span_eq,Submodule.map_top,hRange]
  · rw [ha,Set.range_comp,Submodule.span_image,(Pi.basisFun k A).span_eq,Submodule.map_top]

end RectangularH3.X2
#print axioms RectangularH3.X2.mass_pair_leading_basis_0245
