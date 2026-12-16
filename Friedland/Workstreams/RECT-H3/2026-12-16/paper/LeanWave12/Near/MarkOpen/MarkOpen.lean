import MarkLocal
import ContactColumns

/-! The local mark has full column rank on a nonempty polynomial open
of the original middle vectors and transverse velocities (with a
literal last-label middle relation). -/
namespace RectangularH3.OneSided
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section

variable {T : Type*} [Fintype T] [DecidableEq T]

abbrev MarkVar (T : Type*) := (Coord T × Coord T) ⊕ Option (Coord T)

def polynomialY (j p : Coord T) : MvPolynomial (MarkVar T) ℂ :=
  X (.inl (j,p))

def polynomialRel (j : Option (Coord T)) (p : Coord T) :
    MvPolynomial (MarkVar T) ℂ :=
  j.elim (-(∑ k, polynomialY k p)) (fun k => polynomialY k p)

def polynomialV (j : Option (Coord T)) : MvPolynomial (MarkVar T) ℂ :=
  X (.inr j)

def markMatrix (s : Option (Coord T) → ℂ) (lam : Coord T → ℂ) :
    Matrix (Fin 3 × T) (Coord T) (MvPolynomial (MarkVar T) ℂ) :=
  Matrix.of fun (d,i) p =>
    if d=0 then polynomialY (0,i) p else
    if d=1 then MvPolynomial.C (lam p) * polynomialY (0,i) p else
      ∑ j, (polynomialV j-polynomialV (some (0,i))) *
        MvPolynomial.C ((s j-s (some (0,i)))⁻¹) * polynomialRel j p

def witness (j : MarkVar T) : ℂ :=
  j.elim (fun p => localY p.1 p.2) localVoice

omit [Fintype T] in
@[simp] theorem polyY_spec (j p : Coord T) :
    eval witness (polynomialY j p) = localY j p := by
  simp [polynomialY,witness]

@[simp] theorem polyRel_spec (j : Option (Coord T)) (p : Coord T) :
    eval witness (polynomialRel j p) = sumRel localY j p := by
  cases j <;> simp [polynomialRel,sumRel]

omit [Fintype T] in
@[simp] theorem polyV_spec (j : Option (Coord T)) :
    eval witness (polynomialV j) = localVoice j := by
  simp [polynomialV,witness]

theorem markMatrix_zero (s : Option (Coord T) → ℂ) (lam f : Coord T → ℂ) (i : T) :
    ((markMatrix s lam).map (eval witness)).mulVec f (0,i) =
      rowDot (localY (0,i)) f := by
  simp [markMatrix,Matrix.mulVec,dotProduct,rowDot]

theorem markMatrix_one (s : Option (Coord T) → ℂ) (lam f : Coord T → ℂ) (i : T) :
    ((markMatrix s lam).map (eval witness)).mulVec f (1,i) =
      rowDot (fun j => lam j * localY (0,i) j) f := by
  simp [markMatrix,Matrix.mulVec,dotProduct,rowDot]

theorem markMatrix_two (s : Option (Coord T) → ℂ) (lam f : Coord T → ℂ) (i : T) :
    ((markMatrix s lam).map (eval witness)).mulVec f (2,i) =
      markDeriv s localVoice localY f i := by
  classical
  simp only [markMatrix,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,if_false,
    map_sum,map_mul,map_sub,eval_C,polyV_spec,polyRel_spec,markDeriv,rowDot]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [div_eq_mul_inv]
  ring

theorem mark_zero_generic (s : Option (Coord T) → ℂ) (hs : Function.Injective s)
    (lam : Coord T → ℂ) (hlam : Function.Injective lam) :
    Contact.Generic (fun v : MarkVar T → ℂ =>
      Function.Injective ((markMatrix s lam).map (eval v)).mulVec) := by
  apply Contact.generic_injective
  refine ⟨witness,?_⟩
  intro f g h
  have hz : ((markMatrix s lam).map (eval witness)).mulVec (f-g)=0 := by
    rw [Matrix.mulVec_sub,h,sub_self]
  apply sub_eq_zero.mp
  exact local_mark_kernel s hs lam (f-g) hlam
    (fun i => (markMatrix_zero s lam (f-g) i).symm.trans (congrFun hz (0,i)))
    (fun i => (markMatrix_one s lam (f-g) i).symm.trans (congrFun hz (1,i)))
    (fun i => (markMatrix_two s lam (f-g) i).symm.trans (congrFun hz (2,i)))

#print axioms mark_zero_generic
end
end RectangularH3.OneSided
