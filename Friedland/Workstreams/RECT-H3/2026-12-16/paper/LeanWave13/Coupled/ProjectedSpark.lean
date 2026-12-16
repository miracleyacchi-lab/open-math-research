import ContactOpen
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The full-spark input for sliced-matching case 3. Every chosen
rectangle-sized subset is tested on the SAME original pairs. -/
namespace RectangularH3.Boundary.Projected
open MvPolynomial Matrix
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section
variable {A B U V H : Type*} [Fintype A] [Fintype B]
    [Fintype U] [Fintype V] [Fintype H]

abbrev Params (A B H : Type*) := H × (A ⊕ B)

def productMatrix (P : Matrix U A ℂ) (Q : Matrix V B ℂ) :
    Matrix (U×V) H (MvPolynomial (Params A B H) ℂ) :=
  of fun uv h =>
    (∑ i, C (P uv.1 i)*X (h,.inl i)) *
    (∑ j, C (Q uv.2 j)*X (h,.inr j))

def pairAt (f : Params A B H → ℂ) (h : H) : (A→ℂ) × (B→ℂ) :=
  (fun i => f (h,.inl i),fun j => f (h,.inr j))

theorem actual_product (P : Matrix U A ℂ) (Q : Matrix V B ℂ)
    (f : Params A B H → ℂ) (h : H) (uv : U×V) :
    ((productMatrix P Q).map (eval f)) uv h =
      (P.mulVec (pairAt f h).1) uv.1*(Q.mulVec (pairAt f h).2) uv.2 := by
  simp only [Matrix.map_apply,productMatrix,of_apply,map_mul,map_sum,eval_C,eval_X,
    pairAt,Matrix.mulVec_apply_eq_sum]

/-- An injective list of actual labels can be assigned lifts of the
coordinate products through the two fixed surjective projections. -/
theorem one_square_witness [DecidableEq U] [DecidableEq V] (P : Matrix U A ℂ) (Q : Matrix V B ℂ)
    (hP : Function.Surjective P.mulVec) (hQ : Function.Surjective Q.mulVec)
    (sel : (U×V) ↪ H) :
    ∃ f : Params A B H → ℂ,
      (((productMatrix P Q).submatrix id sel).map (eval f)) = 1 := by
  classical
  choose x hx using fun u : U => hP (fun i => if i=u then 1 else 0)
  choose y hy using fun v : V => hQ (fun j => if j=v then 1 else 0)
  let δ := fun uv : U×V => Sum.elim (x uv.1) (y uv.2)
  let raw := Function.extend sel δ (fun _ _ => 0)
  let f : Params A B H → ℂ := fun s => raw s.1 s.2
  refine ⟨f,?_⟩
  ext uv w
  change eval f (productMatrix P Q uv (sel w)) = _
  have e : raw (sel w)=δ w := sel.injective.extend_apply _ _ _
  have hL : (pairAt f (sel w)).1 = x w.1 := by
    funext i
    change raw (sel w) (.inl i)=_
    rw [e]
    rfl
  have hR : (pairAt f (sel w)).2 = y w.2 := by
    funext j
    change raw (sel w) (.inr j)=_
    rw [e]
    rfl
  change ((productMatrix P Q).map (eval f)) uv (sel w) = _
  rw [actual_product,hL,hR,hx,hy,Matrix.one_apply]
  by_cases hl : uv.1=w.1 <;> by_cases hr : uv.2=w.2 <;>
    simp [hl,hr,Prod.ext_iff]

/-- No compatibility between separate coordinate witnesses is assumed:
intersect all their nonzero determinants on the one affine parameter
space. The result remains usable in a larger common-open proof. -/
theorem all_projected_squares (P : Matrix U A ℂ) (Q : Matrix V B ℂ)
    (hP : Function.Surjective P.mulVec) (hQ : Function.Surjective Q.mulVec) :
    Contact.Generic (fun f : Params A B H → ℂ =>
      ∀ sel : (U×V) ↪ H, Function.Surjective
        (((productMatrix P Q).submatrix id sel).map (eval f)).mulVec) := by
  classical
  letI : Fintype ((U×V) ↪ H) := Fintype.ofFinite _
  apply Contact.generic_forall
  intro sel
  apply Contact.generic_surjective
  obtain ⟨f,hf⟩ := one_square_witness P Q hP hQ sel
  exact ⟨f,by rw [hf]; exact Matrix.mulVec_surjective_iff_isUnit.mpr isUnit_one⟩

#print axioms one_square_witness
#print axioms all_projected_squares
end
end RectangularH3.Boundary.Projected
