import ResearchVerification.Friedland.RectH2.EvaluationChart
import ResearchVerification.Friedland.RectH2.RightStackedRank

/-! RECT-H2, pinned 206ad431 §3.1: the extra left exponent and the
nodal polynomial. The left exponent range is -1,...,3s. At a
disjoint-support chart, the highest shifted exponent reduces via the
actual monic nodal polynomial in the same group. -/
namespace ResearchVerification.Friedland.RectH2.LeftStackedRank

open Matrix Module WeightedMoments
open scoped BigOperators
variable {G N : Type}

def lastIndex (s : G → ℕ) (g : G) : Index s 1 :=
  ⟨g,⟨3*s g+1,by omega⟩⟩

def firstRow (s : G → ℕ) (g : G) : Output s :=
  ⟨g,⟨0,by omega⟩⟩

def predecessor (s : G → ℕ) (o : Output s) (h : 0<o.2.val) : Index s 1 :=
  ⟨o.1,⟨3*o.2.val-1,by have H := o.2.isLt; omega⟩⟩

/-- The constant coefficient of the original nodal polynomial is
nonzero, since every one of the nodes is nonzero. -/
theorem nodal_constant {m : ℕ} (x : Fin m → ℂ) (hx : ∀ i,x i≠0) :
    (Lagrange.nodal Finset.univ x).coeff 0≠0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  apply Lagrange.eval_nodal_not_at_node
  intro i _
  exact Ne.symm (hx i)

/-- Exact reduction of the highest power modulo the node polynomial.
No extra free evaluation coordinates are assumed. -/
theorem nodal_reduce {m : ℕ} (x : Fin m → ℂ) (i : Fin m) :
    (∑ k : Fin m, (x i)^k.val * (-(Lagrange.nodal Finset.univ x).coeff k.val)) =
      (x i)^m := by
  let p := Lagrange.nodal Finset.univ x
  have hd : p.natDegree=m := by simp [p]
  have hm : p.Monic := Lagrange.nodal_monic
  have htop : p.coeff m=1 := by
    rw [← hd]
    exact hm
  have H : p.eval (x i)=0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
  rw [Polynomial.eval_eq_sum_range,hd,Finset.sum_range_succ,htop,one_mul] at H
  change (∑ k : Fin m, (x i)^k.val * (-p.coeff k.val))=(x i)^m
  simp_rw [mul_neg,mul_comm ((x i)^_)]
  rw [Finset.sum_neg_distrib,Finset.sum_fin_eq_sum_range]
  have hs : (∑ k ∈ Finset.range m, if hk : k < m then p.coeff k * x i ^ k else 0) =
      ∑ k ∈ Finset.range m, p.coeff k * x i ^ k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  rw [hs]
  linear_combination -H

section Chart
variable [Fintype G] [Fintype N] [DecidableEq G] [DecidableEq N]

omit [Fintype G] [DecidableEq N] in
/-- The first half of the stacked projection is the literal inverse
row selector in the common evaluation coordinates. -/
theorem first_entry (s : G → ℕ) (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s 1) N ℂ) (hV : V*evaluation s 1 x alpha=1)
    (o : Output s) (j : Index s 1) :
    (projection s 1 V * evaluation s 1 x alpha) o j =
      if rowIndex s 1 o=j then 1 else 0 := by
  change (V*evaluation s 1 x alpha) (rowIndex s 1 o) j=_
  rw [hV,Matrix.one_apply]

omit [Fintype G] in
/-- Every nonfinal evaluation column shifts to the next actual column. -/
theorem second_entry (s : G → ℕ) (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s 1) N ℂ) (hV : V*evaluation s 1 x alpha=1)
    (o : Output s) (g : G) (j : Fin (3*s g+1+1))
    (hj : j.val+1<3*s g+1+1) :
    (projection s 1 V*diagonal x*evaluation s 1 x alpha) o ⟨g,j⟩ =
      if rowIndex s 1 o=⟨g,⟨j.val+1,hj⟩⟩ then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,projection,Matrix.submatrix_apply,id_eq]
  calc
    _ = ∑ n, V (rowIndex s 1 o) n *
        evaluation s 1 x alpha n ⟨g,⟨j.val+1,hj⟩⟩ := by
      apply Finset.sum_congr rfl
      intro n _
      change V (rowIndex s 1 o) n*x n*
          (alpha n g*(x n)⁻¹*(x n)^j.val) =
        V (rowIndex s 1 o) n*
          (alpha n g*(x n)⁻¹*(x n)^(j.val+1))
      rw [pow_succ]
      ring
    _ = _ := by
      change (V*evaluation s 1 x alpha) (rowIndex s 1 o) ⟨g,⟨j.val+1,hj⟩⟩=_
      rw [hV,Matrix.one_apply]

noncomputable def nodePoly (s : G → ℕ) (e : N ≃ Index s 1)
    (x : N → ℂ) (g : G) : Polynomial ℂ :=
  Lagrange.nodal Finset.univ (fun j : Fin (3*s g+1+1) => x (e.symm ⟨g,j⟩))

noncomputable def finalCoeff (s : G → ℕ) (e : N ≃ Index s 1)
    (x : N → ℂ) (g : G) : Index s 1 → ℂ :=
  fun j => if j.1=g then -(nodePoly s e x g).coeff j.2.val else 0

omit [Fintype N] [DecidableEq N] in
/-- Actual reduction of the last column in the disjoint-support
weighted chart. The coefficient vector has support in that SAME group. -/
theorem actual_final_column (s : G → ℕ) (e : N ≃ Index s 1)
    (x : N → ℂ) (g : G) (_hnz : ∀ n,x n≠0) :
    (evaluation s 1 x (EvaluationChart.supportWeights s 1 e)).mulVec
      (finalCoeff s e x g) =
      fun n => x n*evaluation s 1 x (EvaluationChart.supportWeights s 1 e) n (lastIndex s g) := by
  classical
  funext n
  change (∑ j : Index s 1,
    evaluation s 1 x (EvaluationChart.supportWeights s 1 e) n j*finalCoeff s e x g j)=_
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single g]
  · rcases he : e n with ⟨h,a⟩
    by_cases hh : h=g
    · subst h
      have hn : e.symm ⟨g,a⟩=n := by
        rw [← he,Equiv.symm_apply_apply]
      have H := nodal_reduce (fun j : Fin (3*s g+1+1) => x (e.symm ⟨g,j⟩)) a
      change (∑ k : Fin (3*s g+1+1),
        (x (e.symm ⟨g,a⟩))^k.val * (-(nodePoly s e x g).coeff k.val)) =
          (x (e.symm ⟨g,a⟩))^(3*s g+1+1) at H
      rw [hn] at H
      have Hcol (j : Fin (3*s g+1+1)) :
          evaluation s 1 x (EvaluationChart.supportWeights s 1 e) n ⟨g,j⟩ =
            (x n)⁻¹*(x n)^j.val := by
        change (if (e n).1=g then (1:ℂ) else 0)*(x n)⁻¹*(x n)^j.val=_
        rw [he]
        simp
      have Hcoeff (j : Fin (3*s g+1+1)) :
          finalCoeff s e x g ⟨g,j⟩ = -(nodePoly s e x g).coeff j.val := by
        change (if g=g then -(nodePoly s e x g).coeff j.val else 0)=_
        rw [if_pos rfl]
      simp_rw [Hcol,Hcoeff,mul_assoc]
      rw [← Finset.mul_sum,H]
      rw [show lastIndex s g = ⟨g,⟨3*s g+1,by omega⟩⟩ from rfl,Hcol]
      change (x n)⁻¹*(x n)^(3*s g+1+1) =
        x n*((x n)⁻¹*(x n)^(3*s g+1))
      rw [pow_succ (x n) (3*s g+1)]
      ring
    · have Hcol (j : Fin (3*s g+1+1)) :
          evaluation s 1 x (EvaluationChart.supportWeights s 1 e) n ⟨g,j⟩=0 := by
        change (if (e n).1=g then (1:ℂ) else 0)*(x n)⁻¹*(x n)^j.val=0
        rw [he]
        simp [hh]
      simp [Hcol,lastIndex]
  · intro h _ hh
    simp [finalCoeff,hh]
  · simp

/-- The actual coefficient at the first inverse row is nonzero; all
other groups' first rows are zero. This is the missing left pivot. -/
theorem final_column_entry (s : G → ℕ) (e : N ≃ Index s 1)
    (x : N → ℂ) (g : G) (hnz : ∀ n,x n≠0)
    (V : Matrix (Index s 1) N ℂ)
    (hV : V*evaluation s 1 x (EvaluationChart.supportWeights s 1 e)=1)
    (o : Output s) :
    (projection s 1 V*diagonal x*
      evaluation s 1 x (EvaluationChart.supportWeights s 1 e)) o (lastIndex s g) =
        finalCoeff s e x g (rowIndex s 1 o) := by
  let E := evaluation s 1 x (EvaluationChart.supportWeights s 1 e)
  let c := finalCoeff s e x g
  have H := congrArg (fun v : N → ℂ => V.mulVec v) (actual_final_column s e x g hnz)
  change V.mulVec (E.mulVec c)=V.mulVec (fun n => x n*E n (lastIndex s g)) at H
  rw [Matrix.mulVec_mulVec,hV,Matrix.one_mulVec] at H
  have h := congrFun H (rowIndex s 1 o)
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,projection,Matrix.submatrix_apply,id_eq]
  change (∑ n, V (rowIndex s 1 o) n*x n*E n (lastIndex s g))=c (rowIndex s 1 o)
  simp_rw [mul_assoc]
  exact h.symm

omit [Fintype G] [Fintype N] [DecidableEq N] in
theorem first_final_nonzero (s : G → ℕ) (e : N ≃ Index s 1)
    (x : N → ℂ) (g : G) (hnz : ∀ n,x n≠0) :
    finalCoeff s e x g (rowIndex s 1 (firstRow s g))≠0 := by
  change (if g=g then -(nodePoly s e x g).coeff 0 else 0)≠0
  rw [if_pos rfl,neg_ne_zero]
  exact nodal_constant _ (fun j => hnz (e.symm ⟨g,j⟩))

/-- A literal row dependence in the original left stack vanishes:
evaluate it on the selected actual columns, then on the highest
column in each group. Thus no independent-entry assumption is used. -/
noncomputable def leftStack (s : G → ℕ) (x : N → ℂ)
    (V : Matrix (Index s 1) N ℂ) : Matrix (Output s ⊕ Output s) N ℂ :=
  FiniteDeformation.stack (projection s 1 V) (projection s 1 V*diagonal x)

theorem left_stack_independent (s : G → ℕ) (e : N ≃ Index s 1)
    (x : N → ℂ) (hnz : ∀ n,x n≠0) (V : Matrix (Index s 1) N ℂ)
    (hV : V*evaluation s 1 x (EvaluationChart.supportWeights s 1 e)=1) :
    Function.Injective (leftStack s x V).transpose.mulVec := by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  let alpha := EvaluationChart.supportWeights s 1 e
  let E := evaluation s 1 x alpha
  let P := projection s 1 V
  have H : ((leftStack s x V)*E).transpose.mulVec v=0 := by
    rw [Matrix.transpose_mul,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
  have hrow (j : Index s 1) :
      (∑ o : Output s, (P*E) o j*v (.inl o))+
      (∑ o : Output s, (P*diagonal x*E) o j*v (.inr o))=0 := by
    have Hj := congrFun H j
    change (∑ i : Output s ⊕ Output s,
      (leftStack s x V*E) i j*v i)=0 at Hj
    rw [Fintype.sum_sum_type] at Hj
    exact Hj
  have hfirst (o : Output s) : v (.inl o)=0 := by
    obtain ⟨g,a⟩ := o
    let o₀ : Output s := ⟨g,a⟩
    have hb : 3*a.val+1<3*s g+1+1 := by have H := a.isLt; omega
    have H0 := hrow (rowIndex s 1 o₀)
    change (∑ o : Output s, (P*E) o (rowIndex s 1 o₀)*v (.inl o))+
      (∑ o : Output s, (P*diagonal x*E) o ⟨g,⟨3*a.val,by omega⟩⟩*v (.inr o))=0 at H0
    have Hzero : (∑ o : Output s,
        (P*diagonal x*E) o ⟨g,⟨3*a.val,by omega⟩⟩*v (.inr o))=0 := by
      apply Finset.sum_eq_zero
      intro o _
      rw [second_entry s x alpha V hV o g ⟨3*a.val,by omega⟩ hb]
      have hne : rowIndex s 1 o ≠ ⟨g,⟨3*a.val+1,hb⟩⟩ := by
        intro h
        have hh := congrArg (fun q : Index s 1 => q.2.val) h
        change 3*o.2.val=3*a.val+1 at hh
        omega
      rw [if_neg hne,zero_mul]
    rw [Hzero,add_zero] at H0
    have hsum : (∑ o : Output s, (P*E) o (rowIndex s 1 o₀)*v (.inl o)) =
        v (.inl o₀) := by
      rw [Finset.sum_eq_single o₀]
      · change (projection s 1 V * evaluation s 1 x alpha) o₀ (rowIndex s 1 o₀) *
          v (.inl o₀) = _
        rw [first_entry s x alpha V hV]
        simp
      · intro o _ hne
        change (projection s 1 V * evaluation s 1 x alpha) o (rowIndex s 1 o₀) *
          v (.inl o) = 0
        rw [first_entry s x alpha V hV]
        simp [(row_injective s 1).eq_iff,hne]
      · simp
    rw [hsum] at H0
    exact H0
  have hsecond (o : Output s) (ho : 0<o.2.val) : v (.inr o)=0 := by
    obtain ⟨g,a⟩ := o
    change 0<a.val at ho
    let o₀ : Output s := ⟨g,a⟩
    let j : Fin (3*s g+1+1) := ⟨3*a.val-1,by have H := a.isLt; omega⟩
    have hj : j.val+1<3*s g+1+1 := by dsimp [j]; have H := a.isLt; omega
    have hEq : (⟨g,⟨j.val+1,hj⟩⟩ : Index s 1)=rowIndex s 1 o₀ := by
      congr 1
      apply Fin.ext
      change 3*a.val-1+1=3*a.val
      omega
    have H0 := hrow ⟨g,j⟩
    simp only [hfirst,mul_zero,Finset.sum_const_zero,zero_add] at H0
    have hsum : (∑ o : Output s, (P*diagonal x*E) o ⟨g,j⟩*v (.inr o)) =
        v (.inr o₀) := by
      rw [Finset.sum_eq_single o₀]
      · change (projection s 1 V * diagonal x * evaluation s 1 x alpha) o₀ ⟨g,j⟩ *
          v (.inr o₀) = _
        rw [second_entry s x alpha V hV o₀ g j hj,hEq]
        simp
      · intro o _ hne
        change (projection s 1 V * diagonal x * evaluation s 1 x alpha) o ⟨g,j⟩ *
          v (.inr o) = 0
        rw [second_entry s x alpha V hV o g j hj,hEq]
        simp [(row_injective s 1).eq_iff,hne]
      · simp
    rw [hsum] at H0
    exact H0
  have hlast (g : G) : v (.inr (firstRow s g))=0 := by
    have H0 := hrow (lastIndex s g)
    simp only [hfirst,mul_zero,Finset.sum_const_zero,zero_add] at H0
    have hterm (o : Output s) :
        (P*diagonal x*E) o (lastIndex s g)*v (.inr o) =
          if o=firstRow s g then
            finalCoeff s e x g (rowIndex s 1 o)*v (.inr o) else 0 := by
      rw [final_column_entry s e x g hnz V hV]
      by_cases he : o=firstRow s g
      · rw [if_pos he]
      · rw [if_neg he]
        by_cases ho : 0<o.2.val
        · rw [hsecond o ho,mul_zero]
        · have hne : o.1≠g := by
            intro hg
            apply he
            rcases o with ⟨h,a⟩
            change h=g at hg
            subst h
            change ¬ 0<a.val at ho
            have ha : a=0 := Fin.ext (by change a.val=0; omega)
            subst a
            rfl
          change (if o.1=g then -(nodePoly s e x g).coeff (3*o.2.val) else 0)*v (.inr o)=0
          rw [if_neg hne,zero_mul]
    simp_rw [hterm] at H0
    have hzero : finalCoeff s e x g (rowIndex s 1 (firstRow s g))*
        v (.inr (firstRow s g))=0 := by simpa using H0
    exact (mul_eq_zero.mp hzero).resolve_left (first_final_nonzero s e x g hnz)
  funext i
  cases i with
  | inl o => exact hfirst o
  | inr o =>
    by_cases ho : 0<o.2.val
    · exact hsecond o ho
    · rcases o with ⟨g,a⟩
      change ¬ 0<a.val at ho
      have ha : a=0 := Fin.ext (by change a.val=0; omega)
      subst a
      exact hlast g

/-- Exact maximum rank at the original disjoint-support left chart. -/
theorem left_stack_full_rank (s : G → ℕ) (e : N ≃ Index s 1)
    (x : N → ℂ) (hnz : ∀ n,x n≠0) (V : Matrix (Index s 1) N ℂ)
    (hV : V*evaluation s 1 x (EvaluationChart.supportWeights s 1 e)=1) :
    (leftStack s x V).rank=2*Fintype.card (Output s) := by
  rw [← Matrix.rank_transpose]
  change finrank ℂ (LinearMap.range (leftStack s x V).transpose.mulVecLin)=_
  rw [LinearMap.finrank_range_of_inj (left_stack_independent s e x hnz V hV),
    Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
  omega

end Chart

section BlockPreservation
variable {I J : Type} [Fintype I] [Fintype J]

/-- If a block-diagonal matrix has independent rows, adding entries
only from low rows to high columns preserves independence. This is
the original triangular specialization of the free F rank open. -/
theorem lower_block_preserves_injective_transpose
    (A B : Matrix I J ℂ) (r : I → Bool) (c : J → Bool)
    (hA : Function.Injective A.transpose.mulVec)
    (hzero : ∀ i j,r i ≠ c j → A i j=0)
    (hagree : ∀ i j,r i=false ∨ c j=true → B i j=A i j) :
    Function.Injective B.transpose.mulVec := by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  let w : I → ℂ := fun i => if r i then v i else 0
  have hw : A.transpose.mulVec w=0 := by
    funext j
    change (∑ i : I,A i j*w i)=0
    have H := congrFun hv j
    change (∑ i : I,B i j*v i)=0 at H
    cases hj : c j
    · apply Finset.sum_eq_zero
      intro i _
      cases hi : r i
      · simp [w,hi]
      · rw [hzero i j (by rw [hi,hj]; decide),zero_mul]
    · rw [← H]
      apply Finset.sum_congr rfl
      intro i _
      rw [hagree i j (Or.inr hj)]
      cases hi : r i
      · rw [hzero i j (by rw [hi,hj]; decide)]
        simp
      · simp [w,hi]
  have hw0 : w=0 := hA (hw.trans (Matrix.mulVec_zero _).symm)
  have hlow (i : I) (hi : r i=true) : v i=0 := by
    simpa only [w,hi,if_true,Pi.zero_apply] using congrFun hw0 i
  have ha : A.transpose.mulVec v=0 := by
    funext j
    change (∑ i : I,A i j*v i)=0
    have H := congrFun hv j
    change (∑ i : I,B i j*v i)=0 at H
    rw [← H]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : r i
    · rw [hagree i j (Or.inl hi)]
    · rw [hlow i hi,mul_zero,mul_zero]
  exact hA (ha.trans (Matrix.mulVec_zero _).symm)

/-- The inverse of the actual disjoint-support evaluation matrix
has the same block support. Commute with the block projector. -/
theorem inverse_preserves_blocks [DecidableEq I]
    (E V : Matrix I I ℂ) (hV : V*E=1) (c : I → Bool)
    (hE : ∀ i j,c i≠c j → E i j=0) :
    ∀ i j,c i≠c j → V i j=0 := by
  classical
  let D : Matrix I I ℂ := diagonal (fun i => if c i then 1 else 0)
  have hD : D*E=E*D := by
    ext i j
    simp only [D,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h : c i=c j
    · rw [h]
      exact mul_comm _ _
    · rw [hE i j h,mul_zero,zero_mul]
  have hEV : E*V=1 := mul_eq_one_comm.mp hV
  have hcomm : V*D=D*V := by
    calc
      _ = (V*D)*(E*V) := by rw [hEV,Matrix.mul_one]
      _ = V*(D*E)*V := by simp only [Matrix.mul_assoc]
      _ = V*(E*D)*V := by rw [hD]
      _ = D*V := by rw [← Matrix.mul_assoc V E D,hV,Matrix.one_mul]
  intro i j hij
  have H := congrArg (fun M : Matrix I I ℂ => M i j) hcomm
  simp only [D,Matrix.diagonal_mul,Matrix.mul_diagonal] at H
  cases hi : c i <;> cases hj : c j <;> simp [hi,hj] at hij H
  all_goals first | exact H | exact H.symm

end BlockPreservation

section FreeProjection
variable [Fintype G] [DecidableEq G]

/-- At the original disjoint-support left chart every lower-block
free modification F retains the full stacked row rank. In particular,
in the common floor-zero case the high terminal coefficients added
to low rows for a fixed one-pole prescription cannot destroy the
nonempty admissibility open. The nodes stay fixed. -/
theorem free_left_stack_independent (s : G → ℕ)
    (x : Index s 1 → ℂ) (hnz : ∀ n,x n≠0)
    (V : Matrix (Index s 1) (Index s 1) ℂ)
    (hV : V*evaluation s 1 x
      (EvaluationChart.supportWeights s 1 (Equiv.refl (Index s 1)))=1)
    (c : G → Bool) (F : Matrix (Output s) (Index s 1) ℂ)
    (hF : ∀ o n,c o.1=false ∨ c n.1=true →
      F o n=if rowIndex s 1 o=n then 1 else 0) :
    Function.Injective
      (FiniteDeformation.stack (F*V) (F*V*diagonal x)).transpose.mulVec := by
  classical
  let E := evaluation s 1 x
    (EvaluationChart.supportWeights s 1 (Equiv.refl (Index s 1)))
  have hE (i j : Index s 1) (h : c i.1≠c j.1) : E i j=0 := by
    have hne : i.1≠j.1 := fun he => h (congrArg c he)
    simp [E,evaluation,EvaluationChart.supportWeights,hne]
  have hVzero (i j : Index s 1) (h : c i.1≠c j.1) : V i j=0 :=
    inverse_preserves_blocks E V hV (fun n => c n.1) hE i j h
  let P := projection s 1 V
  have hPzero (o : Output s) (n : Index s 1) (h : c o.1≠c n.1) :
      P o n=0 := hVzero (rowIndex s 1 o) n h
  have hPagree (o : Output s) (n : Index s 1)
      (h : c o.1=false ∨ c n.1=true) : (F*V) o n=P o n := by
    change (∑ k : Index s 1,F o k*V k n)=V (rowIndex s 1 o) n
    calc
      _ = ∑ k : Index s 1,(if rowIndex s 1 o=k then 1 else 0)*V k n := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : c o.1=false ∨ c k.1=true
        · rw [hF o k hk]
        · have ho : c o.1≠false := fun he => hk (Or.inl he)
          have hkt : c k.1≠true := fun he => hk (Or.inr he)
          have hnt : c n.1=true := h.resolve_left ho
          rw [hVzero k n (by rw [hnt]; exact hkt),mul_zero,mul_zero]
      _ = _ := by
        rw [Finset.sum_eq_single (rowIndex s 1 o)]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
  let r : Output s ⊕ Output s → Bool :=
    Sum.elim (fun o => c o.1) (fun o => c o.1)
  apply lower_block_preserves_injective_transpose
    (leftStack s x V) _ r (fun n => c n.1)
    (left_stack_independent s (Equiv.refl (Index s 1)) x hnz V hV)
  · intro i n hi
    cases i with
    | inl o =>
      exact hPzero o n hi
    | inr o =>
      change (P*diagonal x) o n=0
      rw [Matrix.mul_diagonal,hPzero o n hi,zero_mul]
  · intro i n hi
    cases i with
    | inl o =>
      exact hPagree o n hi
    | inr o =>
      change (F*V*diagonal x) o n=(P*diagonal x) o n
      rw [Matrix.mul_diagonal,Matrix.mul_diagonal,hPagree o n hi]

theorem free_left_stack_full_rank (s : G → ℕ)
    (x : Index s 1 → ℂ) (hnz : ∀ n,x n≠0)
    (V : Matrix (Index s 1) (Index s 1) ℂ)
    (hV : V*evaluation s 1 x
      (EvaluationChart.supportWeights s 1 (Equiv.refl (Index s 1)))=1)
    (c : G → Bool) (F : Matrix (Output s) (Index s 1) ℂ)
    (hF : ∀ o n,c o.1=false ∨ c n.1=true →
      F o n=if rowIndex s 1 o=n then 1 else 0) :
    (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
      2*Fintype.card (Output s) := by
  rw [← Matrix.rank_transpose]
  change finrank ℂ (LinearMap.range
    (FiniteDeformation.stack (F*V) (F*V*diagonal x)).transpose.mulVecLin)=_
  rw [LinearMap.finrank_range_of_inj
    (free_left_stack_independent s x hnz V hV c F hF),
    Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
  omega

end FreeProjection

#print axioms lower_block_preserves_injective_transpose
#print axioms inverse_preserves_blocks
#print axioms free_left_stack_independent
#print axioms free_left_stack_full_rank
#print axioms nodal_constant
#print axioms nodal_reduce
#print axioms actual_final_column
#print axioms final_column_entry
#print axioms left_stack_independent
#print axioms left_stack_full_rank
end ResearchVerification.Friedland.RectH2.LeftStackedRank
