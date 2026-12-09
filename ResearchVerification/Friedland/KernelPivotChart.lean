import ResearchVerification.Friedland.ScalarRadialIncidence
import ResearchVerification.Friedland.TensorBorderGlue

/-! Polynomial pivot charts for actual kernels of rectangular matrices.
For an invertible selected k by k minor, the retained coordinates
outside its selected columns are the only new variables. The other
coordinates are Cramer numerators over one common determinant.
This is a reusable algebraic component of the multi-radial
incidence proof; selection of rank strata and sequential budgets
remain separate obligations. -/

namespace ResearchVerification.Friedland.KernelPivotChart

open MvPolynomial RationalIncidence ScalarRadialIncidence
open scoped BigOperators

variable {I J P : Type}

abbrev Outside {k : ℕ} (e : Fin k ↪ J) :=
  {j : J // j ∉ Set.range e}

abbrev Param (P : Type) {k : ℕ} (e : Fin k ↪ J) :=
  P ⊕ Outside e

noncomputable def pack {k : ℕ} (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) : Param P e → ℂ :=
  Sum.elim x (fun j => v j.val)

noncomputable def freeVar {k : ℕ} (e : Fin k ↪ J) (j : J) :
    MvPolynomial (Param P e) ℂ := by
  classical
  exact if h : j ∉ Set.range e then X (.inr ⟨j,h⟩) else 0

noncomputable def freeVec {k : ℕ} (e : Fin k ↪ J)
    (v : J → ℂ) (j : J) : ℂ := by
  classical
  exact if j ∈ Set.range e then 0 else v j

theorem eval_free {k : ℕ} (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) (j : J) :
    eval (pack e x v) (freeVar e j)=freeVec e v j := by
  classical
  by_cases h : j ∈ Set.range e <;> simp [freeVar,freeVec,pack,h]

noncomputable def pivot {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Param P e) ℂ) :=
  fun i j => rename Sum.inl (A (r i) (e j))

noncomputable def rhs [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (i : Fin k) :
    MvPolynomial (Param P e) ℂ :=
  -∑ j,rename Sum.inl (A (r i) j)*freeVar e j

noncomputable def den {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) :
    MvPolynomial (Param P e) ℂ := (pivot A r e).det

noncomputable def numerator [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (j : J) :
    MvPolynomial (Param P e) ℂ := by
  classical
  exact if h : j ∈ Set.range e then
    Matrix.cramer (pivot A r e) (rhs A r e) (Classical.choose h)
  else den A r e*freeVar e j

noncomputable def chart [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (j : J) :
    Localization.Away (den A r e) :=
  algebraMap (MvPolynomial (Param P e) ℂ) (Localization.Away (den A r e))
    (numerator A r e j)*IsLocalization.Away.invSelf (den A r e)

theorem eval_pivot {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) :
    (pivot A r e).map (eval (pack e x v)) =
      (fun i j => eval x (A (r i) (e j)) :
        Matrix (Fin k) (Fin k) ℂ) := by
  ext i j
  simp only [Matrix.map_apply,pivot,eval_rename]
  rfl

theorem eval_rhs [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) (i : Fin k) :
    eval (pack e x v) (rhs A r e i) =
      -∑ j,eval x (A (r i) j)*freeVec e v j := by
  have H : pack e x v ∘ Sum.inl=x := rfl
  simp only [rhs,map_neg,map_sum,map_mul,eval_rename,H,eval_free]

theorem eval_den {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) :
    eval (pack e x v) (den A r e)=
      Matrix.det (fun i j : Fin k => eval x (A (r i) (e j))) := by
  rw [den,RingHom.map_det,RingHom.mapMatrix_apply,eval_pivot]

/-- The ordinary Cramer identity, written without division. -/
theorem cramer_of_solution {k : ℕ}
    (B : Matrix (Fin k) (Fin k) ℂ) (u b : Fin k → ℂ)
    (h : B.mulVec u=b) (i : Fin k) :
    Matrix.cramer B b i=B.det*u i := by
  rw [← h,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,
    Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

theorem eval_cramer {k : ℕ} {Q : Type}
    (B : Matrix (Fin k) (Fin k) (MvPolynomial Q ℂ))
    (b : Fin k → MvPolynomial Q ℂ) (w : Q → ℂ) (i : Fin k) :
    eval w (Matrix.cramer B b i)=
      Matrix.cramer (B.map (eval w)) (fun j => eval w (b j)) i := by
  rw [Matrix.cramer_apply,Matrix.cramer_apply,RingHom.map_det,
    RingHom.mapMatrix_apply]
  congr 1
  ext j l
  by_cases h : l=i
  · subst l
    simp [Matrix.map_apply,Matrix.updateCol]
  · simp [Matrix.map_apply,Matrix.updateCol,h]

open scoped Classical in
/-- Split a genuine vector into its retained coordinates and its
selected coordinates. This is not a new independent row space. -/
theorem free_split {k : ℕ} (e : Fin k ↪ J) (v : J → ℂ) :
    v=freeVec e v+(fun j => ∑ i : Fin k,if e i=j then v (e i) else 0) := by
  classical
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,hi⟩ := hj
    subst j
    have H : (∑ l : Fin k,if e l=e i then v (e l) else 0)=v (e i) := by
      simp [e.injective.eq_iff]
    change v (e i)=freeVec e v (e i)+(∑ l : Fin k,if e l=e i then v (e l) else 0)
    rw [H]
    simp [freeVec,Set.mem_range_self]
  · have H : (∑ l : Fin k,if e l=j then v (e l) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro l _
      exact if_neg (fun h => hj ⟨l,h⟩)
    change v j=freeVec e v j+(∑ l : Fin k,if e l=j then v (e l) else 0)
    rw [H]
    simp [freeVec,hj]

/-- The selected coordinates satisfy precisely the selected square
system, with the right-hand side formed from the actual free vector. -/
theorem pivot_system [Fintype J] {k : ℕ}
    (M : Matrix I J ℂ) (r : Fin k ↪ I) (e : Fin k ↪ J)
    (v : J → ℂ) (hv : M.mulVec v=0) :
    (M.submatrix r e).mulVec (fun i => v (e i)) =
      fun i => -∑ j,M (r i) j*freeVec e v j := by
  classical
  let z : J → ℂ := fun j => ∑ i : Fin k,if e i=j then v (e i) else 0
  have hsplit : v=freeVec e v+z := free_split e v
  funext i
  have hzero := congrFun hv (r i)
  change M.mulVec v (r i)=0 at hzero
  have hh : M.mulVec v (r i)=
      M.mulVec (freeVec e v) (r i)+M.mulVec z (r i) := by
    calc
      _ = M.mulVec (freeVec e v+z) (r i) :=
        congrArg (fun u : J → ℂ => M.mulVec u (r i)) hsplit
      _ = _ := by
        simp only [Matrix.mulVec,dotProduct,Pi.add_apply,mul_add,
          Finset.sum_add_distrib]
  have hz : M.mulVec z (r i)=
      (M.submatrix r e).mulVec (fun i => v (e i)) i :=
    TensorBorderGlue.mulVec_column_extension M e (fun i => v (e i)) (r i)
  rw [hh,hz] at hzero
  change (∑ j,M (r i) j*freeVec e v j)+
      (M.submatrix r e).mulVec (fun i => v (e i)) i=0 at hzero
  linear_combination hzero

/-- Every actual kernel vector with a nonzero selected determinant
is recovered on the chart, including empty pivot systems. -/
theorem recovers [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ)
    (hv : Matrix.mulVec (fun i j => eval x (A i j)) v=0)
    (hd : Matrix.det (fun i j : Fin k => eval x (A (r i) (e j))) ≠ 0) :
    ∃ h : eval (pack e x v) (den A r e) ≠ 0,
      ∀ j,specialize (den A r e) (pack e x v) h (chart A r e j)=v j := by
  classical
  let w := pack e x v
  let D := den A r e
  have hD : eval w D ≠ 0 := by
    change eval (pack e x v) (den A r e) ≠ 0
    rw [eval_den]
    exact hd
  let B : Matrix (Fin k) (Fin k) ℂ := fun i j => eval x (A (r i) (e j))
  let b (i : Fin k) : ℂ := -∑ j,eval x (A (r i) j)*freeVec e v j
  have hsys : B.mulVec (fun i => v (e i))=b :=
    pivot_system (fun i j => eval x (A i j)) r e v hv
  have hp (j : J) : eval w (numerator A r e j)=eval w D*v j := by
    by_cases hj : j ∈ Set.range e
    · simp only [numerator,dif_pos hj]
      rw [eval_cramer]
      have hb : (fun i => eval w (rhs A r e i))=b := by
        funext i
        exact eval_rhs A r e x v i
      have hB : (pivot A r e).map (eval w)=B := eval_pivot A r e x v
      have hDet : eval w D=B.det := eval_den A r e x v
      rw [hB,hb,cramer_of_solution B (fun i => v (e i)) b hsys,
        Classical.choose_spec hj,hDet]
    · simp [numerator,hj,w,D,map_mul,eval_free,freeVec]
  refine ⟨hD,?_⟩
  intro j
  have hi := congrArg (specialize D w hD)
    (IsLocalization.Away.mul_invSelf (S:=Localization.Away D) D)
  rw [map_mul,specialize_poly,map_one] at hi
  simp only [chart,map_mul,specialize_poly]
  rw [hp]
  calc
    _ = v j*(eval w D*specialize D w hD (IsLocalization.Away.invSelf D)) := by ring
    _ = _ := by rw [hi,mul_one]

/-- Polynomial numerator recovery at a genuine kernel solution.
This retains the actual common determinant for the next elimination
stage, so that no inverse is introduced as an independent parameter. -/
theorem numerator_recovers [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ)
    (hv : Matrix.mulVec (fun i j => eval x (A i j)) v=0)
    (hd : Matrix.det (fun i j : Fin k => eval x (A (r i) (e j))) ≠ 0) :
    eval (pack e x v) (den A r e) ≠ 0 ∧
      ∀ j,eval (pack e x v) (numerator A r e j)=
        eval (pack e x v) (den A r e)*v j := by
  obtain ⟨h,hrec⟩ := recovers A r e x v hv hd
  refine ⟨h,?_⟩
  intro j
  let w := pack e x v
  let D := den A r e
  have hi := congrArg (specialize D w h)
    (IsLocalization.Away.mul_invSelf (S:=Localization.Away D) D)
  rw [map_mul,specialize_poly,map_one] at hi
  have H := hrec j
  simp only [chart,map_mul,specialize_poly] at H
  change eval w (numerator A r e j)=eval w D*v j
  calc
    _ = eval w (numerator A r e j)*(eval w D*
        specialize D w h (IsLocalization.Away.invSelf D)) := by rw [hi,mul_one]
    _ = eval w D*(eval w (numerator A r e j)*
        specialize D w h (IsLocalization.Away.invSelf D)) := by ring
    _ = _ := by rw [H]

open scoped Classical in
theorem card_param [Fintype P] [Fintype J] {k : ℕ} (e : Fin k ↪ J) :
    Fintype.card (Param P e)=Fintype.card P+(Fintype.card J-k) := by
  have h : Fintype.card (Outside e)=Fintype.card J-k := by
    rw [Fintype.card_subtype_compl (fun j : J => j ∈ Set.range e)]
    have H := Fintype.card_congr (Equiv.ofInjective e e.injective)
    rw [Fintype.card_fin] at H
    rw [← H]
  rw [Fintype.card_sum,h]

#print axioms cramer_of_solution
#print axioms pivot_system
#print axioms recovers
#print axioms card_param

end ResearchVerification.Friedland.KernelPivotChart
