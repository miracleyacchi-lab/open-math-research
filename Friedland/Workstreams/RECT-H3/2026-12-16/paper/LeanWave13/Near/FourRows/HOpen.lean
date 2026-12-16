import SharedMiddle

namespace RectangularH3.OneSided
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {P : Type*} [Fintype P]

abbrev HCols (P : Type*) := Fin 2 × P × Fin 2
abbrev HRows (P : Type*) := (P × Fin 2) ⊕ (Option P × Fin 2)

private def hPolyY (j p : P) : MvPolynomial (SharedVar P) ℂ :=
  X (.inl (j,p))

private def hPolyRel (j : Option P) (p : P) : MvPolynomial (SharedVar P) ℂ :=
  j.elim (-(∑ k, hPolyY k p)) (fun k => hPolyY k p)

def hMatrix [DecidableEq P] (color : P → Fin 2) (s : Option P → ℂ) :
    Matrix (HRows P) (HCols P) (MvPolynomial (SharedVar P) ℂ) :=
  Matrix.of fun r (u,p,d) =>
    match r with
    | .inl (p',u') => if u=u' then if p=p' then if d=color p' then 1 else 0 else 0 else 0
    | .inr (j,d') => if d=d' then
        C (if u=0 then 1 else s j) * hPolyRel j p else 0

private theorem h_polyRel (x : SharedVar P → ℂ) (j : Option P) (p : P) :
    eval x (hPolyRel j p) = sharedRel x j p := by
  cases j <;> simp [hPolyRel,hPolyY,sharedRel,sharedY]

def HKills (color : P → Fin 2) (s : Option P → ℂ) (x : SharedVar P → ℂ) : Prop :=
  ∀ h : HCols P → ℂ,
    (∀ p u, h (u,p,color p)=0) →
    (∀ (j : Option P) (d : Fin 2),
      sharedDot (sharedRel x j) (fun p => h (0,p,d)) +
        s j * sharedDot (sharedRel x j) (fun p => h (1,p,d)) = 0) →
    h=0

theorem hMatrix_direct [DecidableEq P] (color : P → Fin 2) (s : Option P → ℂ)
    (x : SharedVar P → ℂ) (h : HCols P → ℂ) (p : P) (u : Fin 2) :
    ((hMatrix color s).map (eval x)).mulVec h (.inl (p,u)) =
      h (u,p,color p) := by
  classical
  simp [hMatrix,Matrix.mulVec,dotProduct,apply_ite,ite_mul,Fintype.sum_prod_type,
    Finset.sum_ite_eq',Finset.sum_const_zero]

theorem hMatrix_radial [DecidableEq P] (color : P → Fin 2) (s : Option P → ℂ)
    (x : SharedVar P → ℂ) (h : HCols P → ℂ) (j : Option P) (d : Fin 2) :
    ((hMatrix color s).map (eval x)).mulVec h (.inr (j,d)) =
      sharedDot (sharedRel x j) (fun p => h (0,p,d)) +
        s j * sharedDot (sharedRel x j) (fun p => h (1,p,d)) := by
  classical
  simp [hMatrix,Matrix.mulVec,dotProduct,apply_ite,ite_mul,Fintype.sum_prod_type,
    Finset.sum_ite_eq',Fin.sum_univ_two,h_polyRel,sharedDot,
    Finset.mul_sum,mul_assoc]

theorem h_open [DecidableEq P] (color : P → Fin 2) (s : Option P → ℂ)
    (h : ∃ x, HKills color s x) : Contact.Generic (HKills color s) := by
  suffices iff_test : ∀ x, HKills color s x ↔
      Function.Injective (((hMatrix color s).map (eval x)).mulVec) by
    apply (Contact.generic_injective (hMatrix color s) ?_).mono
    · intro x hx
      exact (iff_test x).mpr hx
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,(iff_test x).mp hx⟩
  intro x
  constructor
  · intro hx f g hfg
    have hz : ((hMatrix color s).map (eval x)).mulVec (f-g) = 0 := by
      rw [Matrix.mulVec_sub,hfg,sub_self]
    apply sub_eq_zero.mp
    exact hx (f-g)
      (fun p u => (hMatrix_direct color s x (f-g) p u).symm.trans (congrFun hz (.inl (p,u))))
      (fun j d => (hMatrix_radial color s x (f-g) j d).symm.trans (congrFun hz (.inr (j,d))))
  · intro hi f hd hr
    apply hi
    rw [Matrix.mulVec_zero]
    funext r
    rcases r with ⟨p,u⟩ | ⟨j,d⟩
    · exact (hMatrix_direct color s x f p u).trans (hd p u)
    · exact (hMatrix_radial color s x f j d).trans (hr j d)

#print axioms h_open
end
end RectangularH3.OneSided
