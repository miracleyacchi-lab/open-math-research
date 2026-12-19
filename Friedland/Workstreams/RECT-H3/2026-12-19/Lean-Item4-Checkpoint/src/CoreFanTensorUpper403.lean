import CoreFanContactTensor286
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The dimension step in the mixed contact proof: phrase its premise
as a first-order lift of a bilinear test, and apply it to the exact
spans of the labelled tensor products (not to chosen surrogate ranks). -/
namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
open scoped TensorProduct
noncomputable section
variable {K P Z S I : Type*} [Field K]
  [AddCommGroup P] [Module K P] [FiniteDimensional K P]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]

def labelledContactTensor403 {V : Type*} [AddCommGroup V] [Module K V]
    (A : I → Submodule K V) (B : I → Submodule K S) : Submodule K (V ⊗[K] S) :=
  Submodule.span K {v | ∃ (i : I) (x : A i) (y : B i), (x : V) ⊗ₜ[K] (y : S)=v}

omit [FiniteDimensional K S] in
theorem labelled_contact_annihilator403 {V : Type*} [AddCommGroup V] [Module K V]
    (A : I → Submodule K V) (B : I → Submodule K S)
    (f : Module.Dual K (V ⊗[K] S)) :
    (labelledContactTensor403 A B).map f = ⊥ ↔
      ∀ (i : I) (x : A i) (y : B i), f ((x : V) ⊗ₜ[K] (y : S))=0 := by
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
  change labelledContactTensor403 A B ≤ LinearMap.ker f ↔ _
  rw [labelledContactTensor403, Submodule.span_le]
  constructor
  · intro h i x y
    exact LinearMap.mem_ker.mp (h ⟨i,x,y,rfl⟩)
  · rintro h _ ⟨i,x,y,rfl⟩
    exact LinearMap.mem_ker.mpr (h i x y)

/-- Assemble the exact upper bound from the geometric first-order
lifting property. A bilinear form on (P\times S) vanishing on the old
labelled products must extend to one vanishing on the enlarged products.
No assertion on separately sampled contact subspaces is used. -/
theorem labelled_contact_tensor_upper403
    (e : P →ₗ[K] Z) (he : Function.Injective e)
    (A : I → Submodule K P) (C : I → Submodule K Z) (B : I → Submodule K S)
    (hLift : ∀ f : P →ₗ[K] Module.Dual K S,
      (∀ i (x : A i) (y : B i), f (x:P) (y:S)=0) →
       ∃ g : Z →ₗ[K] Module.Dual K S, g.comp e=f ∧
         ∀ i (x : C i) (y : B i), g (x:Z) (y:S)=0) :
    finrank K (labelledContactTensor403 C B)+finrank K P*finrank K S ≤
      finrank K (labelledContactTensor403 A B)+finrank K Z*finrank K S := by
  let et := TensorProduct.map e (LinearMap.id : S →ₗ[K] S)
  have het : Function.Injective et := by
    obtain ⟨l,hl⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    have hcomp : (TensorProduct.map l (LinearMap.id : S →ₗ[K] S)).comp et=LinearMap.id := by
      apply TensorProduct.ext'
      intro p s
      have h : l (e p) = p := LinearMap.congr_fun hl p
      simp [et,h]
    exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun hcomp x)
  have H := fan_contact_tensor_upper286 et het (labelledContactTensor403 A B)
    (labelledContactTensor403 C B) ?_
  · simpa using H
  · intro a ha
    let f := TensorProduct.curry a
    have hf : ∀ i (x : A i) (y : B i), f (x:P) (y:S)=0 := by
      intro i x y
      exact (labelled_contact_annihilator403 A B a).mp ha i x y
    obtain ⟨g,hge,hg⟩ := hLift f hf
    refine ⟨TensorProduct.lift g,(labelled_contact_annihilator403 C B _).mpr ?_,?_⟩
    · intro i x y
      simpa using hg i x y
    · apply TensorProduct.ext'
      intro p s
      have h := LinearMap.congr_fun (LinearMap.congr_fun hge p) s
      simpa [et,f,TensorProduct.curry_apply] using h

#print axioms labelled_contact_tensor_upper403
end
end RectangularH3.FortyEight.SmallWide
