import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Ordinary columns complete an actual local receiver row span. A
coordinate product outside the current span is chosen at every step,
and its one-dimensional increment is measured by exact finrank. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators
open Submodule
noncomputable section
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem ordinary_completion_of_span {S : Set V} (hS : span F S=⊤) (hzero : 0∈S) :
    ∀ (n : ℕ) (W : Submodule F V), Module.finrank F V≤Module.finrank F W+n →
      ∃ r : Fin n → V,(∀ i,r i∈S) ∧ W ⊔ span F (Set.range r)=⊤ := by
  intro n
  induction n with
  | zero =>
    intro W h
    have hw : W=⊤ := Submodule.eq_top_of_finrank_eq
      ((Submodule.finrank_le W).antisymm (by simpa using h))
    exact ⟨Fin.elim0,fun i => i.elim0,by simp [hw]⟩
  | succ n ih =>
    intro W h
    by_cases hw : W=⊤
    · exact ⟨fun _ => 0,fun _ => hzero,by simp [hw]⟩
    have hex : ∃ x ∈ S,x∉W := by
      by_contra! ht
      have hs : span F S≤W := Submodule.span_le.mpr ht
      rw [hS] at hs
      exact hw (top_unique hs)
    obtain ⟨x,hx,hxW⟩ := hex
    let W' := W ⊔ span F {x}
    have hd : Module.finrank F W'=Module.finrank F W+1 :=
      Submodule.finrank_sup_span_singleton hxW
    have hb : Module.finrank F V≤Module.finrank F W'+n := by omega
    obtain ⟨r,hr,hcov⟩ := ih W' hb
    refine ⟨Fin.cons x r,Fin.cases hx hr,?_⟩
    rw [Fin.range_cons,Submodule.span_insert,← sup_assoc]
    exact hcov

variable {I J : Type*} [Fintype I] [Fintype J]

def ordinaryProduct (a : I → F) (b : J → F) : I×J → F :=
  fun ij => a ij.1*b ij.2

theorem ordinaryProduct_spans :
    span F {x : I×J → F | ∃ a b,x=ordinaryProduct a b}=⊤ := by
  classical
  apply top_unique
  intro y _
  have hsingle (k : I×J) :
      (Pi.single k 1 : I×J → F) ∈ span F {x : I×J → F | ∃ a b,x=ordinaryProduct a b} := by
    apply Submodule.subset_span
    refine ⟨Pi.single k.1 1,Pi.single k.2 1,funext fun p => ?_⟩
    by_cases h₁ : p.1=k.1 <;> by_cases h₂ : p.2=k.2 <;>
      simp [Pi.single_apply,ordinaryProduct,Prod.ext_iff,h₁,h₂]
  have he : y = ∑ k,y k • (Pi.single k 1 : I×J → F) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  rw [he]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hsingle k)

/-- If N further independent raw labels permit arbitrary projected middle
and third factors for the purpose of a local nonvanishing witness, then
the exact budget is sufficient for those literal rank-one columns. -/
theorem ordinary_product_completion (W : Submodule F (I×J → F)) {N : ℕ}
    (h : Fintype.card I*Fintype.card J≤Module.finrank F W+N) :
    ∃ (a : Fin N → I → F) (b : Fin N → J → F),
      W ⊔ span F (Set.range (fun i => ordinaryProduct (a i) (b i)))=⊤ := by
  let S : Set (I×J → F) := {x | ∃ a b,x=ordinaryProduct a b}
  have hS : span F S=⊤ := ordinaryProduct_spans
  have hz : 0∈S := ⟨0,0,by funext ij; simp [ordinaryProduct]⟩
  have hb : Module.finrank F (I×J → F) ≤ Module.finrank F W+N := by simpa using h
  obtain ⟨r,hr,he⟩ := ordinary_completion_of_span hS hz N W hb
  choose a b hr' using hr
  exact ⟨a,b,by simpa only [← hr'] using he⟩

#print axioms ordinary_completion_of_span
#print axioms ordinaryProduct_spans
#print axioms ordinary_product_completion
end
end RectangularH3.FirstAxes.SixOne
