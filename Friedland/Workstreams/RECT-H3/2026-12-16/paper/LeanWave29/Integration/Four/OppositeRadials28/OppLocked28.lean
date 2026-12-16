import OppCramer28

/-! Generic injectivity of the genuine radial constraints modulo
first-arm pivot values, on the same variables as the projected tests. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {k s m : ℕ} {P : Type*} [Fintype P]
variable (t : Fin m → ℂ) (π : Fin k → P) (Y : Fin m → P → ℂ)
def liftY (q : Vars P k → ℂ) (i : Fin m) := lift π (project q) (t i) (Y i)
def radial : Matrix (Fin m ⊕ Fin k) (P ⊕ P) (Polys P k) :=
  Matrix.of fun r a => r.elim (fun i =>
    a.elim (lPoly π (t i) (Y i)) (fun p => C (t i) * lPoly π (t i) (Y i) p))
    (fun j => a.elim (fun p => C (axis (π j) p)) (fun _ => 0))

variable (q : Vars P k → ℂ)
theorem radial_eval (v : P ⊕ P → ℂ) (i : Fin m) :
    ((radial t π Y).map (eval q)).mulVec v (.inl i) =
    read (liftY t π Y q i) (fun p => v (.inl p)) +
      t i * read (liftY t π Y q i) (fun p => v (.inr p)) := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  simp only [radial,Matrix.map_apply,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,lift_eval,
    map_mul,eval_C,read,Finset.mul_sum,mul_assoc,liftY]

theorem radial_piv (v : P ⊕ P → ℂ) (j : Fin k) :
    ((radial t π Y).map (eval q)).mulVec v (.inr j) = v (.inl (π j)) := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  simp only [radial,Matrix.map_apply,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,eval_C,
    map_zero,zero_mul,Finset.sum_const_zero,add_zero]
  exact eval_axis (π j) (fun p => v (.inl p))

theorem radial_iff : Locked t π (liftY t π Y q) ↔
    Function.Injective ((radial t π Y).map (eval q)).mulVec := by
  constructor
  · intro H v v' hv
    let w := v-v'
    have hw : ((radial t π Y).map (eval q)).mulVec w=0 := by
      rw [show w=v-v' from rfl,Matrix.mulVec_sub,hv,sub_self]
    have hz := H (fun p => w (.inl p)) (fun p => w (.inr p))
      (fun j => (radial_piv t π Y q w j).symm.trans (congrFun hw _))
      (fun i => (radial_eval t π Y q w i).symm.trans (congrFun hw _))
    apply sub_eq_zero.mp
    funext p
    cases p with
    | inl p => exact congrFun hz.1 p
    | inr p => exact congrFun hz.2 p
  · intro H f g hf h
    have he : Sum.elim f g=0 := by
      apply H
      rw [Matrix.mulVec_zero]
      funext r
      cases r with
      | inl i => exact (radial_eval t π Y q _ i).trans (h i)
      | inr j => exact (radial_piv t π Y q _ j).trans (hf j)
    exact ⟨funext fun p => congrFun he (.inl p),funext fun p => congrFun he (.inr p)⟩

variable (e : Middle k s ≃ P) (d : Labels k s ≃ Fin m)
theorem locked_open (hi : Function.Injective t) :
    Contact.Generic (fun q : Vars P k → ℂ =>
      Locked t (piv e) (liftY t (piv e) (middle0 e d t) q)) := by
  have he : liftY t (piv e) (middle0 e d t) (encode (base e))=middle0 e d t :=
    funext (lift_model e d t)
  refine (Contact.generic_injective (radial t (piv e) (middle0 e d t)) ⟨encode (base e),
    (radial_iff t _ _ _).mp (by rw [he]; exact model_locked e d t hi)⟩).mono ?_
  exact fun x hx => (radial_iff t _ _ x).mpr hx

def pivotMat : Matrix (Fin k) (Fin k) (Polys P k) := Matrix.of fun h j => X (0,j,π h)
omit [Fintype P] in
theorem pivot_open : Contact.Generic (fun q : Vars P k → ℂ =>
    Function.Surjective ((pivotMat (piv e)).map (eval q)).mulVec) := by
  refine Contact.generic_surjective _ ⟨encode (base e),?_⟩
  intro v
  refine ⟨v,?_⟩
  funext i
  simp [Matrix.mulVec,dotProduct,pivotMat,encode,base_axis]

#print axioms locked_open
#print axioms pivot_open
end
end RectangularH3.Four.Bins.Shape.Opposite
