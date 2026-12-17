import FourierIntegralLocal130
import Mathlib.Algebra.CharZero.Infinite

/-! Assemble the integral-load coordinate slices on the same physical pair
marks. The final column list contains all r radials in every one of c
coordinates and exactly q*c actual selected pure second arms, off pivot. -/
namespace RectangularH3.FortyEight.Mixed.Integral130
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section
variable {a b c r q : ℕ}

def fiber (sel : Fin c × Fin q ↪ Fin r) (k : Fin c) : Fin q ↪ Fin r :=
  ⟨fun j => sel (k,j),fun _ _ h => congrArg Prod.snd (sel.injective h)⟩

def integralMarks (sel : Fin c × Fin q ↪ Fin r)
    (z : Marks r a b c → ℂ) : Marks r a b c → ℂ := by
  classical
  exact fun m => match m with
  | .inl v => z (.inl v)
  | .inr (t,k) => if t ∈ Set.range (fiber sel k) then 1 else 0

theorem code_at (sel : Fin c × Fin q ↪ Fin r) (z : Marks r a b c → ℂ)
    (k l : Fin c) (i : Fin q) :
    integralMarks sel z (.inr (sel (l,i),k)) = if l=k then 1 else 0 := by
  classical
  have he : sel (l,i) ∈ Set.range (fiber sel k) ↔ l=k := by
    constructor
    · rintro ⟨j,hj⟩
      exact (congrArg Prod.fst (sel.injective hj)).symm
    · intro h
      subst l
      exact ⟨i,rfl⟩
  simp [integralMarks,he]

abbrev IntegralIndex (c r q : ℕ) (d : Fin b) :=
  ((Fin c × Fin r) ⊕ ((Fin c × Fin q) × Free d))

def literalIntegral (sel : Fin c × Fin q ↪ Fin r) (d : Fin b)
    (z : Marks r a b c → ℂ) : IntegralIndex c r q d → (Fin c → PairSpace a b)
  | .inl p => augmentedColumn (integralMarks sel z) (fun _=>d) (.inl p)
  | .inr (p,j) => augmentedColumn (integralMarks sel z) (fun _=>d) (.inr ⟨sel p,j⟩)

theorem local_generic (g : Fin q ↪ Fin r) (d : Fin b) (hq : q≤a)
    (hr : r ≤ (a-q)*b) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      Function.Injective ((localPolynomial g d c).map (eval z)).mulVec) :=
  Contact.generic_injective _ (local_integral_witness g d hq hr)

theorem local_agrees_radial (sel : Fin c × Fin q ↪ Fin r) (d : Fin b)
    (z : Marks r a b c → ℂ) (k l : Fin c) (row : PairRow a b) (t : Fin r) :
    literalIntegral sel d z (.inl (l,t)) k row.1 row.2 =
      if l=k then ((localPolynomial (fiber sel k) d c).map (eval z)) row (.inl t)
        else 0 := by
  rcases row with ⟨j,i⟩
  by_cases hk : l=k
  · subst l
    simp [literalIntegral,augmentedColumn,radial,integralMarks,localPolynomial,xAt,yAt]
  · simp [literalIntegral,augmentedColumn,hk,Ne.symm hk]

theorem local_agrees_arm (sel : Fin c × Fin q ↪ Fin r) (d : Fin b)
    (z : Marks r a b c → ℂ) (k l : Fin c) (row : PairRow a b)
    (u : Fin q) (f : Free d) :
    literalIntegral sel d z (.inr ((l,u),f)) k row.1 row.2 =
      if l=k then ((localPolynomial (fiber sel k) d c).map (eval z)) row (.inr (u,f))
        else 0 := by
  rcases row with ⟨j,i⟩
  by_cases hk : l=k
  · subst l
    simp only [literalIntegral,augmentedColumn,Pi.smul_apply,code_at]
    by_cases h : j=f.val
    · simp [pureSecondMap,basisSecond,localPolynomial,fiber,xAt,integralMarks,h]
      rfl
    · simp [pureSecondMap,basisSecond,localPolynomial,h]
  · simp only [literalIntegral,augmentedColumn,Pi.smul_apply,code_at,if_neg hk,zero_smul]

def sliceCoeff {d : Fin b} (F : IntegralIndex c r q d → ℂ) (k : Fin c) :
    LocalIndex r q d → ℂ :=
  Sum.elim (fun t => F (.inl (k,t))) (fun p => F (.inr ((k,p.1),p.2)))

theorem slice_eval (sel : Fin c × Fin q ↪ Fin r) (d : Fin b)
    (z : Marks r a b c → ℂ) (F : IntegralIndex c r q d → ℂ) (k : Fin c) (row : PairRow a b) :
    (∑ p, F p • literalIntegral sel d z p) k row.1 row.2 =
      ((localPolynomial (fiber sel k) d c).map (eval z)).mulVec (sliceCoeff F k) row := by
  classical
  rcases row with ⟨j,i⟩
  rw [Fintype.sum_sum_type]
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  simp_rw [local_agrees_radial sel d z k _ (j,i),local_agrees_arm sel d z k _ (j,i)]
  let LP := (localPolynomial (fiber sel k) d c).map (eval z)
  have hr : (∑ x : Fin c × Fin r, F (.inl x) *
      (if x.1=k then LP (j,i) (.inl x.2) else 0))
      = ∑ t : Fin r, LP (j,i) (.inl t) * F (.inl (k,t)) := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [if_pos rfl,mul_comm]
    · intro l _ hl
      exact Finset.sum_eq_zero fun t _ => by rw [if_neg hl,mul_zero]
    · simp
  let vol (x : (Fin c × Fin q) × Free d) :=
    F (.inr x) * (if x.1.1=k then LP (j,i) (.inr (x.1.2,x.2)) else 0)
  let re := Equiv.prodAssoc (Fin c) (Fin q) (Free d)
  have hu : (∑ x : (Fin c × Fin q) × Free d, vol x) =
      ∑ u : Fin q × Free d, LP (j,i) (.inr u) * F (.inr ((k,u.1),u.2)) := by
    calc
      _ = ∑ x : Fin c × (Fin q × Free d), vol (re.symm x) :=
        Fintype.sum_equiv re _ _ (fun x => by rw [re.symm_apply_apply])
      _ = _ := by
        rw [Fintype.sum_prod_type,Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun t _ => ?_
          change F (.inr ((k,t.1),t.2)) * (if k=k then LP (j,i) (.inr t) else 0) = _
          rw [if_pos rfl,mul_comm]
        · intro l _ hl
          refine Finset.sum_eq_zero fun t _ => ?_
          change F (.inr ((l,t.1),t.2)) * (if l=k then LP (j,i) (.inr t) else 0) = 0
          rw [if_neg hl,mul_zero]
        · simp
  change (∑ x : Fin c × Fin r, F (.inl x) *
      (if x.1=k then LP (j,i) (.inl x.2) else 0)) +
      (∑ x : (Fin c × Fin q) × Free d, vol x) =
      LP.mulVec (sliceCoeff F k) (j,i)
  rw [hr,hu]
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sum_type]
  rfl

theorem integral_independent_of_local (sel : Fin c × Fin q ↪ Fin r) (d : Fin b)
    (z : Marks r a b c → ℂ) (hl : ∀ k,
      Function.Injective ((localPolynomial (fiber sel k) d c).map (eval z)).mulVec) :
    LinearIndependent ℂ (literalIntegral sel d z) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro F hF
  have sliceZero (k : Fin c) : sliceCoeff F k=0 := by
    apply hl k
    rw [Matrix.mulVec_zero]
    funext row
    rw [←slice_eval, hF]
    rfl
  intro p
  rcases p with ⟨k,t⟩|⟨⟨k,u⟩,j⟩
  · exact congrFun (sliceZero k) (.inl t)
  · exact congrFun (sliceZero k) (.inr (u,j))

/-- Genuine physical full-column witness for the integral branch. Every
radial label is shared between all coordinate slices. No geometric
genericity assumption is needed: the common pair marks come from the
product of finitely many nonzero polynomial minors of the actual lists. -/
theorem integral_coded_augmented_witness130 (sel : Fin c × Fin q ↪ Fin r)
    (d : Fin b) (hq : q≤a) (hr : r ≤ (a-q)*b) :
    ∃ z : Marks r a b c → ℂ,
      (∀ t, yAt (integralMarks sel z) t d ≠ 0) ∧
      LinearIndependent ℂ (literalIntegral sel d z) := by
  classical
  have hL : Contact.Generic (fun z : Marks r a b c → ℂ => ∀ k,
      Function.Injective ((localPolynomial (fiber sel k) d c).map (eval z)).mulVec) :=
    Contact.generic_forall (fun k => local_generic (fiber sel k) d hq hr)
  have hY : Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∀ t, yAt (integralMarks sel z) t d ≠ 0) := by
    apply Contact.generic_forall
    intro t
    refine ⟨X (.inl (t,.inr d)),X_ne_zero _,?_⟩
    intro z hz
    simpa [integralMarks,yAt] using hz
  obtain ⟨z,hy,hl⟩ := (hY.and hL).nonempty
  exact ⟨z,hy,integral_independent_of_local sel d z hl⟩

#print axioms integral_independent_of_local
#print axioms integral_coded_augmented_witness130
end
end RectangularH3.FortyEight.Mixed.Integral130
