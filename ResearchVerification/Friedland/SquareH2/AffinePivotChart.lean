import ResearchVerification.Friedland.RankPivotSelection

/-! Nonhomogeneous extension of the verified kernel pivot chart.
The target vector is polynomial in the OLD parameters; it is not
counted as a new independent vector. This is needed for actual
nonbasis y labels in the sharp pair group incidence proof. -/

namespace ResearchVerification.Friedland.SquareH2.AffinePivotChart

open MvPolynomial KernelPivotChart
open scoped BigOperators

variable {I J P : Type}

noncomputable def rhs [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ) (b : I → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (i : Fin k) :
    MvPolynomial (Param P e) ℂ :=
  rename Sum.inl (b (r i))+KernelPivotChart.rhs A r e i

noncomputable def numerator [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ) (b : I → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (j : J) :
    MvPolynomial (Param P e) ℂ := by
  classical
  exact if h : j ∈ Set.range e then
    Matrix.cramer (pivot A r e) (rhs A b r e) (Classical.choose h)
  else den A r e*freeVar e j

theorem eval_rhs [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ) (b : I → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (x : P → ℂ) (v : J → ℂ) (i : Fin k) :
    eval (pack e x v) (rhs A b r e i)=
      eval x (b (r i))-(∑ j,eval x (A (r i) j)*freeVec e v j) := by
  have H : pack e x v ∘ Sum.inl=x := rfl
  rw [rhs,map_add,eval_rename,H,KernelPivotChart.eval_rhs,sub_eq_add_neg]

/-- Select the actual original square subsystem. The remaining
coordinates enter its right-hand side with the correct sign. -/
theorem pivot_system [Fintype J] {k : ℕ}
    (M : Matrix I J ℂ) (b : I → ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J)
    (v : J → ℂ) (hv : M.mulVec v=b) :
    (M.submatrix r e).mulVec (fun i => v (e i)) =
      fun i => b (r i)-(∑ j,M (r i) j*freeVec e v j) := by
  classical
  let z : J → ℂ := fun j => ∑ i : Fin k,if e i=j then v (e i) else 0
  have hsplit : v=freeVec e v+z := free_split e v
  funext i
  have hb := congrFun hv (r i)
  change M.mulVec v (r i)=b (r i) at hb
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
  rw [hh,hz] at hb
  change (∑ j,M (r i) j*freeVec e v j)+
      (M.submatrix r e).mulVec (fun i => v (e i)) i=b (r i) at hb
  linear_combination hb

/-- All original solution coordinates are recovered with the
same nonzero determinant, including the rank-zero pivot. -/
theorem numerator_recovers [Fintype J] {k : ℕ}
    (A : I → J → MvPolynomial P ℂ) (b : I → MvPolynomial P ℂ)
    (r : Fin k ↪ I) (e : Fin k ↪ J) (x : P → ℂ) (v : J → ℂ)
    (hv : Matrix.mulVec (fun i j => eval x (A i j)) v=fun i => eval x (b i))
    (hd : Matrix.det (fun i j : Fin k => eval x (A (r i) (e j))) ≠ 0) :
    eval (pack e x v) (den A r e) ≠ 0 ∧
      ∀ j,eval (pack e x v) (numerator A b r e j)=
        eval (pack e x v) (den A r e)*v j := by
  classical
  let w := pack e x v
  let D := den A r e
  have hD : eval w D ≠ 0 := by
    change eval (pack e x v) (den A r e) ≠ 0
    rw [eval_den]
    exact hd
  let B : Matrix (Fin k) (Fin k) ℂ := fun i j => eval x (A (r i) (e j))
  let b₀ (i : Fin k) : ℂ :=
    eval x (b (r i))-(∑ j,eval x (A (r i) j)*freeVec e v j)
  have hsys : B.mulVec (fun i => v (e i))=b₀ :=
    pivot_system (fun i j => eval x (A i j)) (fun i => eval x (b i)) r e v hv
  refine ⟨hD,?_⟩
  intro j
  change eval w (numerator A b r e j)=eval w D*v j
  by_cases hj : j ∈ Set.range e
  · simp only [numerator,dif_pos hj]
    rw [eval_cramer]
    have hb : (fun i => eval w (rhs A b r e i))=b₀ := by
      funext i
      exact eval_rhs A b r e x v i
    have hB : (pivot A r e).map (eval w)=B := eval_pivot A r e x v
    have hDet : eval w D=B.det := eval_den A r e x v
    rw [hB,hb,cramer_of_solution B (fun i => v (e i)) b₀ hsys,
      Classical.choose_spec hj,hDet]
  · simp [numerator,hj,w,D,map_mul,eval_free,freeVec]

/-- The rank hypothesis supplies a genuine selected pivot, without
any new variables other than the unselected solution coordinates. -/
theorem recover_of_rank [Fintype I] [Fintype J]
    (A : I → J → MvPolynomial P ℂ) (b : I → MvPolynomial P ℂ)
    (x : P → ℂ) (v : J → ℂ)
    (hv : Matrix.mulVec (fun i j => eval x (A i j)) v=fun i => eval x (b i))
    (k : ℕ) (hk : k ≤ Matrix.rank (fun i j => eval x (A i j))) :
    ∃ (r : Fin k ↪ I) (e : Fin k ↪ J),
      eval (pack e x v) (den A r e) ≠ 0 ∧
        ∀ j,eval (pack e x v) (numerator A b r e j)=
          eval (pack e x v) (den A r e)*v j := by
  let M : Matrix I J ℂ := fun i j => eval x (A i j)
  obtain ⟨r,e,h⟩ := RankPivotSelection.exists_minor M k hk
  obtain ⟨hD,hN⟩ := numerator_recovers A b r e x v hv h
  exact ⟨r,e,hD,hN⟩

#print axioms pivot_system
#print axioms numerator_recovers
#print axioms recover_of_rank

end ResearchVerification.Friedland.SquareH2.AffinePivotChart
