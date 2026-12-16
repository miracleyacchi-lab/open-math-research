import FreeColumns28
import ProperContact28

/-! Along an arbitrary moving choice of at most d second velocities at
    i, expose s additional marks simultaneously, without assuming their
    independence from the velocities. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r s d : ℕ}

abbrev xMark28 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) (k : Fin a) : ℂ :=
  z (.inl (i,.inl k))
abbrev yMark28 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) (j : Fin b) : ℂ :=
  z (.inl (i,.inr j))

def yMatrix28 (r a b c : ℕ) :
    Matrix (Fin b) (Fin r) (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
  Matrix.of fun j i => X (.inl (i,.inr j))

theorem y_spans28 (hr : b ≤ r) : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
    Function.Surjective ((yMatrix28 r a b c).map (eval z)).mulVec) := by
  let e : Fin b ↪ Fin r := Fin.castLEEmb hr
  let z : TripleMarks28 r a b c → ℂ :=
    Sum.elim (fun p => p.2.elim (fun _ => 0) (fun j => if p.1 = e j then 1 else 0)) (fun _ => 0)
  apply Contact.generic_surjective
  refine ⟨z,fun u => ⟨Function.extend e u 0,?_⟩⟩
  funext j
  simpa [yMatrix28,Matrix.mulVec,dotProduct,ite_mul,z] using e.injective.extend_apply u 0 j

def secondSpace28 (y : Fin b → ℂ) (v : Fin d → Fin b → ℂ) :
    Submodule ℂ (Fin b → ℂ) :=
  Submodule.span ℂ (Set.range (Sum.elim (fun _ : Unit => y) v))

theorem second_mem28 (y : Fin b → ℂ) (v : Fin d → Fin b → ℂ) :
    y ∈ secondSpace28 y v ∧ ∀ l, v l ∈ secondSpace28 y v := by
  exact ⟨Submodule.subset_span ⟨.inl (),rfl⟩,fun l => Submodule.subset_span ⟨.inr l,rfl⟩⟩

theorem expose_second28 (hr : b ≤ r) (hb : s+d+1 ≤ b) (i : Fin r)
    (V : Fin d → Fin b → MvPolynomial (TripleMarks28 r a b c) ℂ) :
    ∃ e : Fin s ↪ Fin r, i ∉ Set.range e ∧
      Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
        LinearIndependent ℂ ((secondSpace28 (yMark28 z i) (fun l => eval z ∘ V l)).mkQ ∘
          yMark28 z ∘ e)) := by
  let A : Matrix (Fin b) (Unit ⊕ Fin d) (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
    Matrix.of fun j => Sum.elim (fun _ => X (.inl (i,.inr j))) (fun l => V l j)
  obtain ⟨e,he⟩ := free_columns28 (s := s) A (yMatrix28 r a b c) (y_spans28 hr)
    (by simp; omega)
  have hg : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
        LinearIndependent ℂ ((secondSpace28 (yMark28 z i) (fun l => eval z ∘ V l)).mkQ ∘
          yMark28 z ∘ e)) := by
    apply he.mono
    intro z hz
    have h1 : (A.map (eval z)).col =
        Sum.elim (fun _ : Unit => yMark28 z i) (fun l => eval z ∘ V l) := by
      funext l j
      cases l <;> simp [A,yMark28]
    have h2 : ((yMatrix28 r a b c).map (eval z)).col = yMark28 z := by
      funext l j
      simp [yMatrix28,yMark28]
    rw [Matrix.range_mulVecLin,h1,h2] at hz
    exact hz
  refine ⟨e,?_,hg⟩
  rintro ⟨j,hj⟩
  obtain ⟨z,hz⟩ := hg.nonempty
  apply hz.ne_zero j
  simp only [Function.comp_apply,hj]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (second_mem28 _ _).1

#print axioms y_spans28
#print axioms second_mem28
#print axioms expose_second28
end
end RectangularH3.FortyEight
