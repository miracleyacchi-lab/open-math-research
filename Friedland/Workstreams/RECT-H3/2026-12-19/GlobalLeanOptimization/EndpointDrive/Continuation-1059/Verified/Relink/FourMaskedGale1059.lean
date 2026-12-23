import GaleCells
namespace RectangularH3.Four.Multirow
open Nodal Gale MvPolynomial

noncomputable section
variable {A B R S J : Type*} [Fintype A] [Fintype B] [Fintype R] [Fintype S] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

def maskVar1059 (own : R→Prop) [DecidablePred own] :
    Vars A B R → MvPolynomial (Vars A B R) ℂ
  | (p,.inl i) => X (p,.inl i)
  | (p,.inr j) => if own p then X (p,.inr j) else 0

def maskEval1059 (own : R→Prop) [DecidablePred own] (z : Vars A B R→ℂ) :
    Vars A B R→ℂ
  | (p,.inl i) => z (p,.inl i)
  | (p,.inr j) => if own p then z (p,.inr j) else 0

def maskTest1059 (own : R→Prop) [DecidablePred own]
    (s : S→R) (L : J→S→ℂ) :
    Matrix (GaleRow A B R S J) (S×B×A) (MvPolynomial (Vars A B R) ℂ) :=
  (Gale.test s L).map (aeval (maskVar1059 own) :
    MvPolynomial (Vars A B R) ℂ →ₐ[ℂ] MvPolynomial (Vars A B R) ℂ)

omit [Fintype A] [Fintype B] [Fintype R] [Fintype S] [Fintype J] in
theorem maskTest_eval1059 (own : R→Prop) [DecidablePred own]
    (s : S→R) (L : J→S→ℂ) (z : Vars A B R→ℂ) :
    (maskTest1059 own s L).map (eval z) = (Gale.test s L).map (eval (maskEval1059 own z)) := by
  ext u v
  rcases v with ⟨t,j,i⟩
  rcases u with ⟨r,k,l⟩|⟨q,p|l|k⟩ <;>
    simp [maskTest1059,Gale.test,maskVar1059,maskEval1059,apply_ite] <;> split_ifs <;> simp_all

/-- Preserve the physical y-support while forcing several contact tests
    to hold on one raw x/y space.  The mask is applied to the polynomial,
    not to chosen points after the generic-open argument. -/
theorem generic_gale_masked1059
    (own : R→Prop) [DecidablePred own] (s : S→R) (L : J→S→ℂ)
    (h : ∃ x : R→A→ℂ, ∃ y : R→B→ℂ,
      GaleDirect s L x (fun p j=>if own p then y p j else 0)) :
    Contact.Generic (fun z : Vars A B R→ℂ =>
      GaleDirect s L (fun p i=>z (p,.inl i))
        (fun p j=>if own p then z (p,.inr j) else 0)) := by
  have hiff (z : Vars A B R→ℂ) :
      Function.Injective ((maskTest1059 own s L).map (eval z)).mulVec ↔
        GaleDirect s L (fun p i=>z (p,.inl i))
          (fun p j=>if own p then z (p,.inr j) else 0) := by
    rw [maskTest_eval1059,Gale.test_iff]
    rfl
  apply (Contact.generic_injective (maskTest1059 own s L) ?_).mono
  · intro z hz
    exact (hiff z).mp hz
  · obtain ⟨x,y,h⟩ := h
    let z : Vars A B R→ℂ := fun (p,u)=>u.elim (x p) (y p)
    exact ⟨z,(hiff z).mpr h⟩

end

theorem generic_embedding1059 {σ τ : Type*} (e : σ↪τ) {P : (σ→ℂ)→Prop}
    (h : Contact.Generic P) :
    Contact.Generic (fun z : τ→ℂ => P (z ∘ e)) := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨rename e f, ?_, ?_⟩
  · intro hz
    apply hf
    apply rename_injective e e.injective
    simpa using hz
  · intro z hz
    exact h (z ∘ e) (by simpa [eval_rename] using hz)

#print axioms generic_gale_masked1059
#print axioms generic_embedding1059
end RectangularH3.Four.Multirow
