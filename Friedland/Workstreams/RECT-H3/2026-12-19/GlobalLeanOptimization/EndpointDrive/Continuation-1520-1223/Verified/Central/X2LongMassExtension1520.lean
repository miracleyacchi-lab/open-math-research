import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace RectangularH3.X2
open scoped BigOperators
open Module Submodule

/-- The difference blocks selected to fill the rectangle may be fewer than
the original d. Complete them inside the very same zero-mass hyperplane,
retaining every used original coefficient vector. -/
theorem long_extend_mass_zero1520 {p m d : ℕ}
    (hmd : m≤d) (hdp : d<p)
    (W : Fin m→Fin p→ℂ) (hLI : LinearIndependent ℂ W)
    (hMass : ∀ a,∑ j,W a j=0) :
    ∃ V : Fin d→Fin p→ℂ, LinearIndependent ℂ V ∧
      (∀ a,∑ j,V a j=0) ∧
      ∃ f : Fin m↪Fin d,∀ a,V (f a)=W a := by
  classical
  let mass : (Fin p→ℂ)→ₗ[ℂ] ℂ :=
    { toFun := fun v=>∑ i,v i
      map_add' := by intro v w;simp [Pi.add_apply,Finset.sum_add_distrib]
      map_smul' := by intro a v;simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum] }
  let H := LinearMap.ker mass
  have hp : 0<p := by omega
  have hr : LinearMap.range mass=⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨Pi.single (⟨0,hp⟩ : Fin p) a,?_⟩
    simp [mass,Pi.single_apply]
  have hdim : finrank ℂ H=p-1 := by
    have hh:=mass.finrank_range_add_finrank_ker
    rw [hr] at hh
    change finrank ℂ (⊤ : Submodule ℂ ℂ) + finrank ℂ H = finrank ℂ (Fin p→ℂ) at hh
    simp only [finrank_top,finrank_self,Module.finrank_pi,Fintype.card_fin] at hh
    omega
  let W' : Fin m→H := fun a=>⟨W a,hMass a⟩
  have hLI' : LinearIndependent ℂ W' := LinearIndependent.of_comp H.subtype hLI
  have hExt (n : ℕ) (hmn : m≤n) (hn : n≤finrank ℂ H) :
      ∃ V' : Fin n→H,LinearIndependent ℂ V' ∧
        ∃ f : Fin m↪Fin n,∀ a,V' (f a)=W' a := by
    induction n,hmn using Nat.le_induction with
    | base =>
      exact ⟨W',hLI',Function.Embedding.refl _,fun _=>rfl⟩
    | succ n hmn ih =>
      obtain ⟨V',hV,f,hf⟩ := ih (by omega)
      have hSmall : finrank ℂ (span ℂ (Set.range V'))<finrank ℂ H := by
        rw [finrank_span_eq_card hV,Fintype.card_fin]
        omega
      obtain ⟨v,hv⟩ := (span ℂ (Set.range V')).exists_of_finrank_lt hSmall
      have hnmem : v∉span ℂ (Set.range V') := by
        simpa only [one_smul] using hv 1 (one_ne_zero : (1:ℂ)≠0)
      refine ⟨Fin.snoc V' v,hV.finSnoc hnmem,
        f.trans Fin.castSuccEmb,?_⟩
      intro a
      simpa using hf a
  obtain ⟨V',hV,f,hf⟩ := hExt d hmd (by rw [hdim];omega)
  let V := fun a=>((V' a : H) : Fin p→ℂ)
  refine ⟨V,?_ ,?_ ,f,?_⟩
  · exact hV.map' H.subtype (Submodule.ker_subtype H)
  · intro a
    exact (V' a).property
  · intro a
    exact congrArg Subtype.val (hf a)


#print axioms long_extend_mass_zero1520
end RectangularH3.X2
