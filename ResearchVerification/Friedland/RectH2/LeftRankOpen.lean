import ResearchVerification.Friedland.RectH2.LeftKernel
import ResearchVerification.Friedland.RectH2.SharedWeightOpen

/-! Original 206ad431 §3.1–3.2. The already proved disjoint-support
left-stack witness works at EVERY fixed distinct nonzero node tuple.
Clear the inverse determinant using the same actual alpha weights;
then obtain a nonzero polynomial enforcing both invertibility and
full left stacked rank. The label equivalence only orders the
left chart; the polynomial variables remain the original weights. -/
namespace ResearchVerification.Friedland.RectH2.LeftRankOpen

open Matrix Module MvPolynomial WeightedMoments
open scoped BigOperators
variable {G I J : Type} [Fintype G] [DecidableEq G]

abbrev AParam (I J G : Type) := SharedWeightOpen.Alpha I J G

noncomputable def leftEvalPoly (s : G → ℕ) (e : I ⊕ J ≃ Index s 1)
    (x : I ⊕ J → ℂ) :
    Matrix (Index s 1) (Index s 1) (MvPolynomial (AParam I J G) ℂ) :=
  fun i j => MvPolynomial.X (e.symm i,j.1) *
    MvPolynomial.C ((x (e.symm i))⁻¹*(x (e.symm i))^j.2.val)

noncomputable def leftAlpha (s : G → ℕ) (e : I ⊕ J ≃ Index s 1)
    (a : AParam I J G → ℂ) : Index s 1 → G → ℂ :=
  fun i g => a (e.symm i,g)

omit [Fintype G] [DecidableEq G] in
theorem eval_leftEvalPoly (s : G → ℕ) (e : I ⊕ J ≃ Index s 1)
    (x : I ⊕ J → ℂ) (a : AParam I J G → ℂ) :
    (leftEvalPoly s e x).map (eval a) =
      evaluation s 1 (x ∘ e.symm) (leftAlpha s e a) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,leftEvalPoly,map_mul,eval_X,eval_C,
    evaluation,Function.comp_apply,leftAlpha]
  ring

noncomputable def leftDet (s : G → ℕ) (e : I ⊕ J ≃ Index s 1)
    (x : I ⊕ J → ℂ) : MvPolynomial (AParam I J G) ℂ :=
  (leftEvalPoly s e x).det

theorem eval_leftDet (s : G → ℕ) (e : I ⊕ J ≃ Index s 1)
    (x : I ⊕ J → ℂ) (a : AParam I J G → ℂ) :
    eval a (leftDet s e x) =
      (evaluation s 1 (x ∘ e.symm) (leftAlpha s e a)).det := by
  unfold leftDet
  rw [RingHom.map_det,RingHom.mapMatrix_apply,eval_leftEvalPoly]

/-- Clear the common determinant in the actual stacked projection. -/
noncomputable def leftStackPoly (s : G → ℕ)
    (e : I ⊕ J ≃ Index s 1) (x : I ⊕ J → ℂ) :
    Matrix (Output s ⊕ Output s) (Index s 1)
      (MvPolynomial (AParam I J G) ℂ) :=
  let P := (leftEvalPoly s e x).adjugate.submatrix (rowIndex s 1) id
  FiniteDeformation.stack P
    (P * diagonal (fun i => MvPolynomial.C (x (e.symm i))))

private theorem adj_of_left_inverse {N : Type} [Fintype N] [DecidableEq N]
    (E V : Matrix N N ℂ) (hV : V*E=1) : E.adjugate=E.det • V := by
  have hEV : E*V=1 := mul_eq_one_comm.mp hV
  calc
    E.adjugate = E.adjugate*(E*V) := by rw [hEV,Matrix.mul_one]
    _ = (E.adjugate*E)*V := by rw [Matrix.mul_assoc]
    _ = E.det • V := by rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

theorem eval_leftStackPoly (s : G → ℕ)
    (e : I ⊕ J ≃ Index s 1) (x : I ⊕ J → ℂ)
    (a : AParam I J G → ℂ) (V : Matrix (Index s 1) (Index s 1) ℂ)
    (hV : V*evaluation s 1 (x ∘ e.symm) (leftAlpha s e a)=1) :
    (leftStackPoly s e x).map (eval a) =
      eval a (leftDet s e x) • LeftStackedRank.leftStack s (x ∘ e.symm) V := by
  classical
  let P : Matrix (Output s) (Index s 1) (MvPolynomial (AParam I J G) ℂ) :=
    (leftEvalPoly s e x).adjugate.submatrix (rowIndex s 1) id
  let D : Matrix (Index s 1) (Index s 1) (MvPolynomial (AParam I J G) ℂ) :=
    diagonal (fun i => MvPolynomial.C (x (e.symm i)))
  have hadj : (leftEvalPoly s e x).adjugate.map (eval a) =
      eval a (leftDet s e x) • V := by
    have hm := (eval a).map_adjugate (leftEvalPoly s e x)
    simp only [RingHom.mapMatrix_apply] at hm
    rw [hm,eval_leftEvalPoly,eval_leftDet]
    exact adj_of_left_inverse _ V hV
  have hP : P.map (eval a) = eval a (leftDet s e x) • projection s 1 V := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun M : Matrix (Index s 1) (Index s 1) ℂ =>
      M (rowIndex s 1 i) j) hadj
  have hD : D.map (eval a) = diagonal (x ∘ e.symm) := by
    ext i j
    by_cases hij : i=j <;> simp [D,hij]
  have hPD : (P*D).map (eval a) =
      eval a (leftDet s e x) • (projection s 1 V * diagonal (x ∘ e.symm)) := by
    have hm := Matrix.map_mul (L:=P) (M:=D) (f:=eval a)
    rw [hm,hP,hD,Matrix.smul_mul]
  apply Matrix.ext
  intro i j
  cases i with
  | inl i => exact congrArg (fun M : Matrix (Output s) (Index s 1) ℂ => M i j) hP
  | inr i => exact congrArg (fun M : Matrix (Output s) (Index s 1) ℂ => M i j) hPD

/-- The actual witness is available at ANY fixed distinct nonzero nodes.
The resulting polynomial uses only the original alpha variables. -/
theorem exists_left_rank_open (s : G → ℕ) (e : I ⊕ J ≃ Index s 1)
    (x : I ⊕ J → ℂ) (hx : Function.Injective x) (hn : ∀ i,x i≠0) :
    ∃ Q : MvPolynomial (AParam I J G) ℂ, Q≠0 ∧
      ∀ a : AParam I J G → ℂ, eval a Q≠0 →
        ∃ V : Matrix (Index s 1) (Index s 1) ℂ,
          V*evaluation s 1 (x ∘ e.symm) (leftAlpha s e a)=1 ∧
          (LeftStackedRank.leftStack s (x ∘ e.symm) V).rank =
            2*Fintype.card (Output s) := by
  classical
  let z := x ∘ e.symm
  let a₀ : AParam I J G → ℂ := fun q =>
    EvaluationChart.supportWeights s 1 (Equiv.refl (Index s 1)) (e q.1) q.2
  have ha₀ : leftAlpha s e a₀ =
      EvaluationChart.supportWeights s 1 (Equiv.refl (Index s 1)) := by
    funext i g
    simp [leftAlpha,a₀]
  obtain ⟨V₀,hV₀⟩ := EvaluationChart.support_left_inverse s 1
    (Equiv.refl (Index s 1)) z (hx.comp e.symm.injective) (fun i => hn (e.symm i))
  have hV₀' : V₀*evaluation s 1 z (leftAlpha s e a₀)=1 := by
    rw [ha₀]
    exact hV₀
  have hdet₀ : eval a₀ (leftDet s e x)≠0 := by
    rw [eval_leftDet]
    exact Matrix.det_ne_zero_of_left_inverse hV₀'
  have hdet : leftDet s e x≠0 := by
    intro hz
    exact hdet₀ (by rw [hz,map_zero])
  have hr₀ : ((leftStackPoly s e x).map (eval a₀)).rank =
      2*Fintype.card (Output s) := by
    rw [eval_leftStackPoly s e x a₀ V₀ hV₀',
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hdet₀)]
    exact LeftStackedRank.left_stack_full_rank s (Equiv.refl (Index s 1))
      z (fun i => hn (e.symm i)) V₀ hV₀
  obtain ⟨D,hD,hbound⟩ := GenericRankOpen.rank_bound_polynomial
    (leftStackPoly s e x) a₀
  refine ⟨leftDet s e x*D,mul_ne_zero hdet hD,?_⟩
  intro a ha
  rw [map_mul] at ha
  have hdet' := (mul_ne_zero_iff.mp ha).1
  let E := evaluation s 1 z (leftAlpha s e a)
  have hE : E.det≠0 := by
    rw [← eval_leftDet s e x a]
    exact hdet'
  let V := E⁻¹
  have hV : V*E=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE)
  refine ⟨V,hV,?_⟩
  have hr := hbound a (mul_ne_zero_iff.mp ha).2
  rw [hr₀,eval_leftStackPoly s e x a V hV,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hdet')] at hr
  apply le_antisymm _ hr
  simpa only [Fintype.card_sum,two_mul] using
    (Matrix.rank_le_card_height (LeftStackedRank.leftStack s z V))

/-- Once the generic left stack has full rank, the same selected
columns give its exact kernel, not only at the disjoint witness. -/
theorem exact_generic_left_kernel (s : G → ℕ) (x : Index s 1 → ℂ)
    (alpha : Index s 1 → G → ℂ) (V : Matrix (Index s 1) (Index s 1) ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (hr : (LeftStackedRank.leftStack s x V).rank=2*Fintype.card (Output s)) :
    LinearMap.ker (LeftStackedRank.leftStack s x V).mulVecLin =
      LinearMap.range (columns s 1 x alpha).mulVecLin := by
  classical
  let A := (LeftStackedRank.leftStack s x V).mulVecLin
  let B := (columns s 1 x alpha).mulVecLin
  have hsub : LinearMap.range B ≤ LinearMap.ker A := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (LeftStackedRank.leftStack s x V).mulVec ((columns s 1 x alpha).mulVec v)=0
    rw [Matrix.mulVec_mulVec,LeftKernel.annihilates_columns s x alpha V hV,Matrix.zero_mulVec]
  have hA : finrank ℂ (LinearMap.range A)=2*Fintype.card (Output s) := hr
  have hB : finrank ℂ (LinearMap.range B)=Fintype.card (Input s) := by
    have hi : Function.Injective B := LeftKernel.columns_injective s 1 x alpha V hV
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card]
  have H := A.finrank_range_add_finrank_ker
  rw [hA,Module.finrank_fintype_fun_eq_card,LeftKernel.left_cardinality] at H
  exact (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm

section PrescribedRepair

variable {N O B L : Type}
  [Fintype N] [Fintype O] [Fintype B] [Fintype L]
  [DecidableEq N] [DecidableEq B] [DecidableEq L]

/-- Original f1228468 §2: solve the chosen free coefficients while
holding the prescribed repair matrix fixed. Multiplying by the
determinant of the selected pole block clears the denominator.
S is the original selector, J inserts the low rows, T extracts
them, H selects the high terminal columns, W is the pole chart
with its inverse determinant cleared, and d is that determinant. -/
noncomputable def repairNumerator {R : Type} [CommRing R]
    (S : Matrix O N R) (J : Matrix O L R) (T : Matrix L O R)
    (H : Matrix B N R) (W : Matrix N B R) (M : Matrix L B R) (d : R) :
    Matrix O N R :=
  (H*W).det • S + J*((d • M-T*S*W)*(H*W).adjugate)*H

omit [DecidableEq N] in
/-- Literal adjugate identity, before any specialization. No
assumption of independent entries of the normal matrix is needed. -/
theorem repairNumerator_target {R : Type} [CommRing R]
    (S : Matrix O N R) (J : Matrix O L R) (T : Matrix L O R)
    (H : Matrix B N R) (W : Matrix N B R) (M : Matrix L B R) (d : R)
    (hTJ : T*J=1) :
    T*repairNumerator S J T H W M d*W=(H*W).det • (d • M) := by
  classical
  let K := H*W
  let X := d • M-T*S*W
  have hX : (X*K.adjugate)*K=K.det • X := by
    rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  change T*(K.det • S+J*(X*K.adjugate)*H)*W=K.det • (d • M)
  calc
    _ = K.det • (T*S*W)+(T*J)*((X*K.adjugate)*K) := by
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.mul_assoc,K]
    _ = K.det • (T*S*W)+K.det • X := by rw [hTJ,Matrix.one_mul,hX]
    _ = _ := by rw [← smul_add]; simp only [X]; abel

omit [DecidableEq N] [DecidableEq L] in
/-- No selected or forbidden coefficient is altered by the cleared
correction if its insertion row or selector column vanishes. -/
theorem repairNumerator_entry {R : Type} [CommRing R]
    (S : Matrix O N R) (J : Matrix O L R) (T : Matrix L O R)
    (H : Matrix B N R) (W : Matrix N B R) (M : Matrix L B R) (d : R)
    (o : O) (n : N) (h : (∀ l,J o l=0) ∨ (∀ b,H b n=0)) :
    repairNumerator S J T H W M d o n=(H*W).det*S o n := by
  classical
  unfold repairNumerator
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hz : (J*((d • M-T*S*W)*(H*W).adjugate)*H) o n=0 := by
    rcases h with hJ|hH
    · rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp only [hJ,zero_mul,Finset.sum_const_zero]
    · rw [Matrix.mul_apply]
      simp only [hH,mul_zero,Finset.sum_const_zero]
  rw [hz,add_zero]

end PrescribedRepair

section PolynomialPrescription

variable {N O B L P : Type}
  [Fintype N] [Fintype O] [Fintype B] [Fintype L]
  [DecidableEq N] [DecidableEq B] [DecidableEq L]

private theorem eval_scalar_matrix {U V : Type}
    (x : P → ℂ) (a : MvPolynomial P ℂ)
    (M : Matrix U V (MvPolynomial P ℂ)) :
    (a • M).map (eval x)=eval x a • M.map (eval x) := by
  ext i j
  simp [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

/-- Clear both inverse determinants in the two actual stacked
maps. The same polynomial parameters determine the repair and
the admissibility condition. -/
noncomputable def prescribedStackPoly
    (E : Matrix N N (MvPolynomial P ℂ))
    (F : Matrix O N (MvPolynomial P ℂ)) (z : N → ℂ) :
    Matrix (O ⊕ O) N (MvPolynomial P ℂ) :=
  let U := F*E.adjugate
  FiniteDeformation.stack U
    (U*diagonal (fun n => MvPolynomial.C (z n)))

omit [Fintype O] in
/-- Evaluate the cleared stack using the actual evaluation inverse. -/
theorem eval_prescribedStackPoly
    (E : Matrix N N (MvPolynomial P ℂ))
    (F : Matrix O N (MvPolynomial P ℂ)) (z : N → ℂ)
    (x : P → ℂ) (V : Matrix N N ℂ)
    (hV : V*E.map (eval x)=1) :
    (prescribedStackPoly E F z).map (eval x)=
      eval x E.det • FiniteDeformation.stack
        (F.map (eval x)*V) (F.map (eval x)*V*diagonal z) := by
  classical
  have hadj : E.adjugate.map (eval x)=eval x E.det • V := by
    have hd : eval x E.det=(E.map (eval x)).det := by
      rw [RingHom.map_det,RingHom.mapMatrix_apply]
    have hm := (eval x).map_adjugate E
    simp only [RingHom.mapMatrix_apply] at hm
    rw [hm,hd]
    exact adj_of_left_inverse _ V hV
  let U := F*E.adjugate
  have hU : U.map (eval x)=eval x E.det • (F.map (eval x)*V) := by
    rw [show U=F*E.adjugate from rfl,Matrix.map_mul,hadj,Matrix.mul_smul]
  have hD : (diagonal (fun n => MvPolynomial.C (z n))).map (eval x)=diagonal z := by
    ext i j
    by_cases h : i=j <;> simp [h]
  have hUD : (U*diagonal (fun n => MvPolynomial.C (z n))).map (eval x)=
      eval x E.det • (F.map (eval x)*V*diagonal z) := by
    have hprod := Matrix.map_mul (L:=U)
      (M:=diagonal (fun n => (MvPolynomial.C (z n) : MvPolynomial P ℂ))) (f:=eval x)
    exact hprod.trans (by rw [hU,hD,Matrix.smul_mul])
  apply Matrix.ext
  intro i j
  cases i with
  | inl i => exact congrArg (fun M : Matrix O N ℂ => M i j) hU
  | inr i => exact congrArg (fun M : Matrix O N ℂ => M i j) hUD

/-- The exact fixed-matrix rank-open step of the paper. A witness
where the two determinants and the cleared stack are regular
gives a nonzero polynomial on the SAME left parameter space.
For every point in that open we obtain the actual inverse,
the prescribed pole equation, the original fixed coefficients
and full rank. The concrete disjoint-support witness is supplied
by free_left_stack_full_rank, not assumed to hold generically. -/
theorem exists_prescribed_rank_open
    (E : Matrix N N (MvPolynomial P ℂ))
    (S : Matrix O N (MvPolynomial P ℂ))
    (J : Matrix O L (MvPolynomial P ℂ))
    (T : Matrix L O (MvPolynomial P ℂ))
    (H : Matrix B N (MvPolynomial P ℂ))
    (W : Matrix N B (MvPolynomial P ℂ))
    (M : Matrix L B (MvPolynomial P ℂ))
    (hTJ : T*J=1) (z : N → ℂ) (x₀ : P → ℂ)
    (he₀ : eval x₀ E.det≠0) (hk₀ : eval x₀ (H*W).det≠0)
    (hr₀ : ((prescribedStackPoly E
      (repairNumerator S J T H W M E.det) z).map (eval x₀)).rank=
        2*Fintype.card O) :
    ∃ Q : MvPolynomial P ℂ,Q≠0 ∧ ∀ x : P → ℂ,eval x Q≠0 →
      ∃ V : Matrix N N ℂ, ∃ F : Matrix O N ℂ,
        V*E.map (eval x)=1 ∧
        T.map (eval x)*F*W.map (eval x)=eval x E.det • M.map (eval x) ∧
        (∀ o n, (∀ l,J o l=0) ∨ (∀ b,H b n=0) →
          F o n=eval x (S o n)) ∧
        (FiniteDeformation.stack (F*V) (F*V*diagonal z)).rank=
          2*Fintype.card O := by
  classical
  let K := H*W
  let Fnum := repairNumerator S J T H W M E.det
  let A := prescribedStackPoly E Fnum z
  have he : E.det≠0 := by
    intro h
    exact he₀ (by rw [h,map_zero])
  have hk : K.det≠0 := by
    intro h
    exact hk₀ (by change eval x₀ K.det=0; rw [h,map_zero])
  obtain ⟨Q,hQ,hbound⟩ := GenericRankOpen.rank_bound_polynomial A x₀
  refine ⟨E.det*K.det*Q,mul_ne_zero (mul_ne_zero he hk) hQ,?_⟩
  intro x hx
  rw [map_mul,map_mul] at hx
  obtain ⟨hdet,hkdet⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1
  have hq := (mul_ne_zero_iff.mp hx).2
  have hE : (E.map (eval x)).det≠0 := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact hdet
  let V := (E.map (eval x))⁻¹
  have hV : V*E.map (eval x)=1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE)
  let F : Matrix O N ℂ := (eval x K.det)⁻¹ • Fnum.map (eval x)
  have hnum : Fnum.map (eval x)=eval x K.det • F := by
    unfold F
    rw [smul_smul,mul_inv_cancel₀ hkdet,one_smul]
  refine ⟨V,F,hV,?_,?_,?_⟩
  · have htarget := congrArg (fun Z : Matrix L B (MvPolynomial P ℂ) =>
      Z.map (eval x)) (repairNumerator_target S J T H W M E.det hTJ)
    simp only [Matrix.map_mul,eval_scalar_matrix] at htarget
    change T.map (eval x)*Fnum.map (eval x)*W.map (eval x)=
      eval x K.det • (eval x E.det • M.map (eval x)) at htarget
    rw [hnum,Matrix.mul_smul,Matrix.smul_mul] at htarget
    ext i j
    have H' := congrArg (fun Z : Matrix L B ℂ => Z i j) htarget
    simp only [Matrix.smul_apply,smul_eq_mul] at H'
    exact mul_left_cancel₀ hkdet H'
  · intro o n hz
    have H' := congrArg (eval x)
      (repairNumerator_entry S J T H W M E.det o n hz)
    change eval x (Fnum o n)=eval x (K.det*S o n) at H'
    rw [map_mul] at H'
    have heq := congrArg (fun Z : Matrix O N ℂ => Z o n) hnum
    change eval x (Fnum o n)=eval x K.det*F o n at heq
    rw [heq] at H'
    exact mul_left_cancel₀ hkdet H'
  · have hr := hbound x hq
    change (A.map (eval x₀)).rank=2*Fintype.card O at hr₀
    rw [hr₀] at hr
    have hstack : A.map (eval x)=
        (eval x E.det*eval x K.det) •
          FiniteDeformation.stack (F*V) (F*V*diagonal z) := by
      change (prescribedStackPoly E Fnum z).map (eval x)=_
      rw [eval_prescribedStackPoly E Fnum z x V hV,hnum,
        Matrix.smul_mul (eval x K.det) F V,
        Matrix.smul_mul (eval x K.det) (F*V) (diagonal z)]
      have hS : FiniteDeformation.stack (eval x K.det • (F*V))
          (eval x K.det • (F*V*diagonal z)) =
          eval x K.det • FiniteDeformation.stack (F*V) (F*V*diagonal z) := by
        ext i j
        cases i <;> rfl
      rw [hS,smul_smul]
    rw [hstack,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hdet hkdet))] at hr
    apply le_antisymm _ hr
    simpa only [Fintype.card_sum,two_mul] using
      (Matrix.rank_le_card_height
        (FiniteDeformation.stack (F*V) (F*V*diagonal z)))

end PolynomialPrescription

#print axioms repairNumerator_target
#print axioms repairNumerator_entry
#print axioms eval_prescribedStackPoly
#print axioms exists_prescribed_rank_open
#print axioms eval_leftEvalPoly
#print axioms eval_leftDet
#print axioms eval_leftStackPoly
#print axioms exists_left_rank_open
#print axioms exact_generic_left_kernel
end ResearchVerification.Friedland.RectH2.LeftRankOpen
