import WideOpen78

/-!
The fresh pair at slot j is the actual radial of one shared label.
The old variables, including any normalized bridge variables, may vary.
Other owners are allowed to reuse any of those labels in their own tests.
-/
namespace RectangularH3.FortyEight.Wide67
open Module MvPolynomial
noncomputable section
variable {a b r : ℕ} {η : Type}

abbrev RawMarks (a b r : ℕ) (η : Type) := Marks25 r a b ⊕ η

structure ActualSchedule (a b r : ℕ) (η : Type) where
  I : Type
  σ : Type
  n : ℕ
  d : ℕ
  finite : Fintype I
  priorVars : σ ↪ RawMarks a b r η
  labels : Fin n ↪ Fin r
  clean : ∀ u j t, priorVars u ≠ Sum.inl (labels j,t)
  old : PairPolys a b I σ
  bound : ∀ z, finrank ℂ (oldSpace old z) ≤ d
  witness : ∃ z, finrank ℂ (oldSpace old z) = d
  capacity : d+n ≤ a*b

theorem generic_pull {A B : Type} (e : A ↪ B) {P : (A → ℂ) → Prop}
    (h : Contact.Generic P) : Contact.Generic (fun z : B → ℂ => P (z ∘ e)) := by
  obtain ⟨f,hf,force⟩ := h
  refine ⟨rename e f,?_,?_⟩
  · intro hn
    apply hf
    exact rename_injective e e.injective (by simpa using hn)
  · intro z hz
    apply force
    simpa only [eval_rename] using hz

namespace ActualSchedule
variable (D : ActualSchedule a b r η)

def names : (D.σ ⊕ Marks25 D.n a b) ↪ RawMarks a b r η :=
  ⟨Sum.elim D.priorVars (fun p => .inl (D.labels p.1,p.2)), by
    intro u v h
    rcases u with u|u <;> rcases v with v|v
    · exact congrArg Sum.inl (D.priorVars.injective h)
    · exact False.elim (D.clean u v.1 v.2 h)
    · exact False.elim (D.clean v u.1 u.2 h.symm)
    · have hv : (D.labels u.1,u.2)=(D.labels v.1,v.2) := Sum.inl.inj h
      have hlabel : u.1 = v.1 := D.labels.injective (congrArg Prod.fst hv)
      have haxis : u.2 = v.2 := congrArg (fun x : Marks25 r a b => x.2) hv
      exact congrArg Sum.inr (Prod.ext hlabel haxis)⟩

def space (z : RawMarks a b r η → ℂ) := oldSpace D.old (z ∘ D.priorVars)

def radials (z : RawMarks a b r η → ℂ) : Fin D.n → Pair31 a b :=
  Radial25 (z ∘ Sum.inl) ∘ D.labels

theorem common_open :
    Contact.Generic (fun z : RawMarks a b r η → ℂ =>
      LinearIndependent ℂ ((D.space z).mkQ ∘ D.radials z)) := by
  let _ : Fintype D.I := D.finite
  exact generic_pull D.names (moving_open D.old D.capacity D.bound D.witness)

/-- The lists priorVars/labels are clean only for their own owner.
There is no hypothesis comparing the variable sets of different owners. -/
theorem all_owners {J : Type} [Fintype J] (D : J → ActualSchedule a b r η) :
    Contact.Generic (fun z : RawMarks a b r η → ℂ =>
      ∀ j, LinearIndependent ℂ (((D j).space z).mkQ ∘ (D j).radials z)) :=
  Contact.generic_forall fun j => (D j).common_open

theorem actual_correct {J : Type} [Fintype J] (D : J → ActualSchedule a b r η) :
    Contact.Generic (fun z : RawMarks a b r η → ℂ =>
      ∀ (j : J) (F : Pair31 a b →ₗ[ℂ] ℂ) (p : Fin (D j).n → ℂ),
        ∃ G : Pair31 a b →ₗ[ℂ] ℂ,
          (∀ x ∈ (D j).space z, G x = F x) ∧
          (∀ i, G ((D j).radials z i) = p i)) := by
  apply (all_owners D).mono
  intro z hz j F p
  let S := (D j).space z
  let X := (D j).radials z
  have hx : LinearIndependent ℂ (S.mkQ ∘ X) := hz j
  obtain ⟨H,hH⟩ := Layout52.independent_extension52 (S.mkQ ∘ X) hx (fun i => p i - F (X i))
  refine ⟨H.comp S.mkQ + F,?_,?_⟩
  · intro x hx'
    have hq : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx'
    rw [LinearMap.add_apply,LinearMap.comp_apply,hq,map_zero,zero_add]
  · intro i
    change (H.comp S.mkQ + F) (X i) = p i
    have he : H (S.mkQ (X i)) = p i - F (X i) := hH i
    rw [LinearMap.add_apply,LinearMap.comp_apply,he,sub_add_cancel]

#print axioms common_open
#print axioms all_owners
#print axioms actual_correct
end ActualSchedule
end
end RectangularH3.FortyEight.Wide67
