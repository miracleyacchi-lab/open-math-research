import OppCramer28

/-! The projected sampling tests stay injective on a principal open of
the full space of two-arm projections. Here the common nodes, relations
and all middle and quotient vectors are kept fixed. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {k l m J : ℕ} {P : Type*} [Fintype P]
variable (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) (y : Fin m → P → ℂ)
    (w : Fin J → Fin m → ℂ) (u : ℕ)

def observer (k : ℕ) (a : Fin 2) (p : Fin k) (i : Fin m) : Polys P k :=
  ∑ x, C (y i x) * X (a,p,x)

def tests (k : ℕ) : Matrix ((Fin 2 ⊕ Fin J) × Fin m) (Cell k l) (Polys P k) :=
  Matrix.of fun d x => (d.1.elim (fun a => observer y k a x.1 d.2)
    (fun j => ∑ h, C (w j h * diff u (t h) (t d.2)) * observer y k 0 x.1 h)) *
    C (z d.2 x.2)

variable (q : Vars P k → ℂ)
theorem direct (v : Cell k l → ℂ) (a : Fin 2) (i : Fin m) :
    ((tests t z y w u k).map (eval q)).mulVec v (.inl a,i) =
      test (z i) (fun p => read (y i) (project q a p)) v := by
  simp only [tests,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,Sum.elim_inl,
    observer,map_sum,map_mul,eval_C,eval_X,test,read,project,LinearMap.coe_mk,AddHom.coe_mk]

theorem deriv (v : Cell k l → ℂ) (j : Fin J) (i : Fin m) :
    ((tests t z y w u k).map (eval q)).mulVec v (.inr j,i) =
      test (z i) (fun p => ∑ h, w j h*diff u (t h) (t i)*read (y h) (project q 0 p)) v := by
  simp only [tests,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,Sum.elim_inr,
    observer,map_sum,map_mul,eval_C,eval_X,test,read,project,LinearMap.coe_mk,AddHom.coe_mk]

theorem tests_iff :
    Separate t z y w u (project q) ↔ Function.Injective ((tests t z y w u k).map (eval q)).mulVec := by
  constructor
  · intro H v v' hv
    apply sub_eq_zero.mp
    refine H _ (fun a i => ?_) (fun j i => ?_)
    · rw [←direct t z y w u q,Matrix.mulVec_sub,hv,sub_self,Pi.zero_apply]
    · rw [←deriv t z y w u q,Matrix.mulVec_sub,hv,sub_self,Pi.zero_apply]
  · intro H v hv hw
    apply H
    rw [Matrix.mulVec_zero]
    funext ⟨d,i⟩
    cases d with
    | inl a => exact (direct t z y w u q v a i).trans (hv a i)
    | inr j => exact (deriv t z y w u q v j i).trans (hw j i)

theorem separated_open (Q : Projection P k) (h : Separate t z y w u Q) :
    Contact.Generic (fun q : Vars P k → ℂ => Separate t z y w u (project q)) := by
  refine (Contact.generic_injective (tests t z y w u k)
    ⟨encode Q,(tests_iff t z y w u _).mp h⟩).mono ?_
  exact fun x hx => (tests_iff t z y w u x).mpr hx

#print axioms tests_iff
#print axioms separated_open
end
end RectangularH3.Four.Bins.Shape.Opposite
