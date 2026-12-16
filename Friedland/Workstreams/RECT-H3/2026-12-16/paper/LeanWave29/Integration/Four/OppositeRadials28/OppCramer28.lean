import OppChain28

/-! Polynomial Cramer deformation of the opposite middle vectors. All
claimed column vanishings hold before imposing any pivot-open condition. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {k s m : ℕ} {P : Type*} [Fintype P]

abbrev Vars (P : Type*) (k : ℕ) := Fin 2 × Fin k × P
def project (q : Vars P k → ℂ) : Projection P k := fun a j p => q (a,j,p)
def encode (Q : Projection P k) : Vars P k → ℂ := fun x => Q x.1 x.2.1 x.2.2

variable (π : Fin k → P) (Q : Projection P k) (x : ℂ) (y : P → ℂ)
def rhs (j : Fin k) := read y (column Q x j)
def lift (p : P) := (block π Q x).det * y p -
  ∑ h, (block π Q x).cramer (rhs Q x y) h * axis (π h) p

theorem corr (c : Fin k → ℂ) (v : P → ℂ) :
    read (fun p => ∑ h, c h * axis (π h) p) v = ∑ h, c h*v (π h) := by
  simp only [read,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [←eval_axis (π h) v,read,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]

theorem lift_ann (j : Fin k) : read (lift π Q x y) (column Q x j)=0 := by
  let A := block π Q x
  let b := rhs Q x y
  have he := congrFun (Matrix.mulVec_cramer A b) j
  change (∑ h, A j h * A.cramer b h) = A.det * b j at he
  have hs (v : P → ℂ) : read (lift π Q x y) v =
      A.det * read y v - read (fun p => ∑ h, A.cramer b h * axis (π h) p) v := by
    simp only [read,lift,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,A,b,mul_assoc]
  rw [hs,corr,sub_eq_zero]
  refine he.symm.trans (Finset.sum_congr rfl ?_)
  exact fun h _ => mul_comm _ _

theorem lift_model (e : Middle k s ≃ P) (d : Labels k s ≃ Fin m) (t : Fin m → ℂ) (i : Fin m) :
    lift (piv e) (base e) (t i) (middle0 e d t i) = middle0 e d t i := by
  have hr : rhs (base e) (t i) (middle0 e d t i) = 0 := funext (middle_ann e d t i)
  funext p
  simp [lift,base_det,hr]

abbrev Polys (P : Type*) (k : ℕ) := MvPolynomial (Vars P k) ℂ
def cPoly (k : ℕ) (x : ℂ) (j : Fin k) (p : P) : Polys P k :=
  X (0,j,p) + C x * X (1,j,p)
def bPoly : Matrix (Fin k) (Fin k) (Polys P k) :=
  Matrix.of fun j h => cPoly k x j (π h)
def rPoly (k : ℕ) (x : ℂ) (y : P → ℂ) (j : Fin k) : Polys P k :=
  ∑ p, C (y p) * cPoly k x j p
def lPoly (p : P) : Polys P k :=
  (bPoly π x).det * C (y p) -
    ∑ h, (bPoly π x).cramer (rPoly k x y) h * C (axis (π h) p)

theorem lift_eval (q : Vars P k → ℂ) (p : P) :
    eval q (lPoly π x y p)=lift π (project q) x y p := by
  have hm : (bPoly π x).map (eval q) = block π (project q) x := by
    ext j h
    simp [bPoly,block,cPoly,project,column]
  have hr : (eval q) ∘ (rPoly k x y) = rhs (project q) x y := by
    funext j
    simp [rPoly,cPoly,project,rhs,read,column]
  simp only [lPoly,lift,map_sub,map_sum,map_mul,eval_C,Matrix.cramer_apply,
    RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_updateCol,hm,hr]

#print axioms lift_ann
#print axioms lift_model
#print axioms lift_eval
end
end RectangularH3.Four.Bins.Shape.Opposite
