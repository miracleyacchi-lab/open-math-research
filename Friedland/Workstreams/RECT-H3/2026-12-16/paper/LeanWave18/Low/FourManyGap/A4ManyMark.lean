import MarkRows
import Mathlib.Algebra.MvPolynomial.Monad

/-!
Long gaps on the four-row axis. An arbitrary positive number of dependent middle labels.
Each mask acts only on middle coordinates; slopes and voices stay shared.
The direct rows in the masked systems can be redundant: injectivity, not
squareness, is the property used to intersect the chart opens.
-/
namespace RectangularH3.OneSided.Many
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {m : ℕ} {P T : Type*} [Fintype P] [Fintype T]

def mask (g : P → Fin m) (d : Fin m) (v : SharedVar P → ℂ) : SharedVar P → ℂ :=
  Sum.elim (fun jp => if g jp.1=d then v (.inl jp) else 0) (fun j => v (.inr j))

def polyMask (g : P → Fin m) (d : Fin m) :
    SharedVar P → MvPolynomial (SharedVar P) ℂ :=
  Sum.elim (fun jp => if g jp.1=d then X (.inl jp) else 0) (fun j => X (.inr j))

omit [Fintype P] in
theorem eval_mask (g : P → Fin m) (d : Fin m) (v : SharedVar P → ℂ)
    (q : MvPolynomial (SharedVar P) ℂ) : eval v (bind₁ (polyMask g d) q) = eval (mask g d v) q := by
  have he : (fun i => eval v (polyMask g d i)) = mask g d v := by
    funext i
    cases i with
    | inl jp => by_cases h : g jp.1=d <;> simp [mask,polyMask,h]
    | inr j => simp [mask,polyMask]
  exact (eval₂Hom_bind₁ (RingHom.id ℂ) v (polyMask g d) q).trans
    (congrArg (fun w => eval w q) he)

def Blocks (g : P → Fin m) (recv : T → Option P) (s : Option P → ℂ)
    (lam : P → ℂ) (v : SharedVar P → ℂ) : Prop :=
  ∀ f : P → ℂ,
    (∀ d i, markFirst (mask g d v) (recv i) f=0) →
    (∀ d i, markSecond (mask g d v) lam (recv i) f=0) →
    (∀ d i, markThird (mask g d v) s (recv i) f=0) → f=0

def multiMatrix (g : P → Fin m) (recv : T → Option P)
    (s : Option P → ℂ) (lam : P → ℂ) :
    Matrix (Fin m × (Fin 3 × T)) P (MvPolynomial (SharedVar P) ℂ) :=
  Matrix.of fun (d,i) p => bind₁ (polyMask g d) (allMarkMatrix recv s lam i p)

omit [Fintype T] in
theorem rows (g : P → Fin m) (recv : T → Option P)
    (s : Option P → ℂ) (lam : P → ℂ) (v : SharedVar P → ℂ)
    (f : P → ℂ) (d : Fin m) (i : T) :
    let a := ((multiMatrix g recv s lam).map (eval v)).mulVec f
    a (d,0,i) = markFirst (mask g d v) (recv i) f ∧
    a (d,1,i) = markSecond (mask g d v) lam (recv i) f ∧
    a (d,2,i) = markThird (mask g d v) s (recv i) f := by
  simpa only [multiMatrix,Matrix.mulVec,dotProduct,Matrix.map_apply,
      Matrix.of_apply,eval_mask] using all_mark_matrix_rows recv s lam (mask g d v) f i

theorem multi_open (g : P → Fin m) (recv : T → Option P) (s : Option P → ℂ)
    (lam : P → ℂ) (h : ∃ v, Blocks g recv s lam v) :
    Contact.Generic (Blocks g recv s lam) := by
  suffices eqrank : ∀ v, Blocks g recv s lam v ↔
      Function.Injective (((multiMatrix g recv s lam).map (eval v)).mulVec) by
    obtain ⟨v,hv⟩ := h
    exact (Contact.generic_injective _ ⟨v,(eqrank v).mp hv⟩).mono
      (fun x hx => (eqrank x).mpr hx)
  intro v
  constructor
  · intro h f q hfq
    have hz : ((multiMatrix g recv s lam).map (eval v)).mulVec (f-q)=0 := by
      rw [Matrix.mulVec_sub,hfq,sub_self]
    apply sub_eq_zero.mp
    exact h (f-q)
      (fun d i => (rows g recv s lam v (f-q) d i).1.symm.trans (congrFun hz (d,0,i)))
      (fun d i => (rows g recv s lam v (f-q) d i).2.1.symm.trans (congrFun hz (d,1,i)))
      (fun d i => (rows g recv s lam v (f-q) d i).2.2.symm.trans (congrFun hz (d,2,i)))
  · intro h f hf₀ hf₁ hf₂
    apply h
    rw [Matrix.mulVec_zero]
    funext ⟨d,j,i⟩
    obtain ⟨a,b,c⟩ := rows g recv s lam v f d i
    fin_cases j
    · exact a.trans (hf₀ d i)
    · exact b.trans (hf₁ d i)
    · exact c.trans (hf₂ d i)

#print axioms multi_open
end
end RectangularH3.OneSided.Many
