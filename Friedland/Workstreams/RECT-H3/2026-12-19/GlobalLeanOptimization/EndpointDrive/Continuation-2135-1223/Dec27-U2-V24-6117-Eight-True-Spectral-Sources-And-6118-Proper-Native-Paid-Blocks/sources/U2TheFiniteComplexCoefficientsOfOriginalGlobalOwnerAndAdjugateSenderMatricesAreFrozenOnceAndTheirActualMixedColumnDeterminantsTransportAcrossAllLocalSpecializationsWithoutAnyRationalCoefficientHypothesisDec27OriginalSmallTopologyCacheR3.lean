import U2TheActualOriginalReceiverAndProjectiveSenderColumnMinorDeterminantsFromOneRealRationalPivotTransportEachSuccessfulLocalFourteenToOneSingleGlobalMarkTableWithoutProjectiveOpenSuppliersDec27OriginalSmallTopologyCacheR3
namespace RectangularH3.Gale
open MvPolynomial Matrix IntermediateField
open scoped BigOperators Classical
noncomputable section
/-- Literal encoding. Only the coefficients that actually occur in the
given finite set of complex matrix entries are frozen. No requirement
that the eigenbasis, pivot, or specialized table have rational entries. -/
theorem u2_the_finitely_many_actual_complex_coefficients_of_all_polynomial_polar_tables_can_be_frozen_as_one_table_of_fixed_variables_in_rational_polynomials_before_evaluation_dec27
 {S I:Type}[Fintype I](P:I→MvPolynomial S ℂ):
 ∃D:Finset ℂ,∃Q:I→MvPolynomial (↥D⊕S) ℚ,∀i (z:S→ℂ),
 aeval (Sum.elim (fun c:↥D=>c.val) z) (Q i)=eval z (P i):=by
 classical
 let D:=Finset.univ.biUnion (fun i:I=>(P i).support.image (fun m=>(P i).coeff m))
 have mem(i:I)(m:↥(P i).support):(P i).coeff m.val∈D:=
   Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨m.val,m.property,rfl⟩⟩
 let Q(i:I):MvPolynomial (↥D⊕S) ℚ:=
   ∑m:↥(P i).support,X (.inl ⟨(P i).coeff m.val,mem i m⟩)*
     ∏s∈m.val.support,(X (.inr s))^(m.val s)
 refine ⟨D,Q,?_⟩
 intro i z
 simp only [Q,map_sum,map_mul,map_prod,map_pow,MvPolynomial.aeval_X,Sum.elim_inl,Sum.elim_inr,MvPolynomial.eval_eq]
 exact Finset.sum_coe_sort _ _

def u2_actual_polynomial_receiver_and_sender_minor_table_dec27
 {n k N:ℕ}(tag:Fin N→Bool)(C:Fin N→Fin N→MvPolynomial (Fin n) ℂ)
 (A:Fin N→Fin N→Fin k→MvPolynomial (Fin n) ℂ)(p:Fin n→ℂ)(v:Fin k→ℂ):Matrix (Fin N) (Fin N) ℂ:=
 Matrix.of fun i j=>if tag j=true then ∑l,eval p (A i j l)*v l else eval p (C i j)

/-- True original owner and sender matrices live over C[marks]. A separate
physical chart for each labelling j may witness full rank for all postmark
directions. All these REAL same-mark determinant tests then hold together
for one common tableau of original marks, not with a different point per
sender or per additional receiver. Nonvanishing of each given denominator
is included by the constant-column tags. -/
theorem u2_all_real_complex_polynomial_polar_tables_and_actual_projective_sender_columns_of_the_true_unrounded_fourteen_survive_on_one_table_of_original_pairs_without_any_coefficient_restriction_dec27
 {J G:Type}[Fintype J][Fintype G]{n k N:ℕ}
 (tag:J→G→Fin N→Bool)(C:J→G→Fin N→Fin N→MvPolynomial (Fin n) ℂ)
 (A:J→G→Fin N→Fin N→Fin k→MvPolynomial (Fin n) ℂ):
 let det:=fun j g p v=>(u2_actual_polynomial_receiver_and_sender_minor_table_dec27 (tag j g) (C j g) (A j g) p v).det
 (∀j,∃p:Fin n→ℂ,∀v:Fin k→ℂ,(∃l,v l≠0)→∃g,det j g p v≠0) →
 ∃F:IntermediateField ℚ ℂ,∃p:Fin n→ℂ,AlgebraicIndependent F p ∧
  ∀j (v:Fin k→ℂ),(∃l,v l≠0)→∃g,det j g p v≠0:=by
 classical
 intro det each
 let I:=(J×G)×(Fin N×Fin N)×(Unit⊕Fin k)
 let all:I→MvPolynomial (Fin n) ℂ:=fun q=>Sum.elim
  (fun _=>C q.1.1 q.1.2 q.2.1.1 q.2.1.2)
  (fun l=>A q.1.1 q.1.2 q.2.1.1 q.2.1.2 l) q.2.2
 obtain ⟨D,Q,same⟩:=u2_the_finitely_many_actual_complex_coefficients_of_all_polynomial_polar_tables_can_be_frozen_as_one_table_of_fixed_variables_in_rational_polynomials_before_evaluation_dec27 all
 let orig:↥D→ℂ:=fun c=>c.val
 let Cp:=fun j g i l=>Q ((j,g),(i,l),.inl ())
 let Ap:=fun j g i l v=>Q ((j,g),(i,l),.inr v)
 let M:=fun j g=>u2_original_physical_hybrid_minor_matrix_dec27 (tag j g) (Cp j g) (Ap j g)
 have eq(j g)(p:Fin n→ℂ)(v:Fin k→ℂ):
  aeval (Sum.elim orig (Sum.elim p v)) (M j g).det=det j g p v:=by
  rw [AlgHom.map_det];apply congrArg Matrix.det;ext i l
  let renameMark:=Sum.elim Sum.inl (Sum.inr∘Sum.inl):↥D⊕Fin n→↥D⊕(Fin n⊕Fin k)
  have rc:(Sum.elim orig (Sum.elim p v))∘renameMark=Sum.elim orig p:=by
   funext s;cases s <;> rfl
  by_cases move:tag j g l=true
  · simp only [M,u2_original_physical_hybrid_minor_matrix_dec27,u2_actual_polynomial_receiver_and_sender_minor_table_dec27,
     Matrix.map_apply,Matrix.of_apply,move,if_true,map_sum,map_mul,MvPolynomial.aeval_X,Sum.elim_inr,aeval_rename]
    apply Finset.sum_congr rfl
    intro h _
    have a:=same ((j,g),(i,l),.inr h) p
    change (aeval ((Sum.elim orig (Sum.elim p v))∘renameMark) (Ap j g i l h))*v h=
      (eval p (A j g i l h))*v h
    rw[rc,a]
  · simp only [M,u2_original_physical_hybrid_minor_matrix_dec27,u2_actual_polynomial_receiver_and_sender_minor_table_dec27,
     Matrix.map_apply,Matrix.of_apply,move,if_false,aeval_rename]
    change aeval ((Sum.elim orig (Sum.elim p v))∘renameMark) (Cp j g i l)=eval p (C j g i l)
    rw[rc];exact same ((j,g),(i,l),.inl ()) p
 have local0(j):∃p:Fin n→ℂ,RectangularH3.Backwards107.YearEnd.u2_no_common_original_aftermark_nonzero_sender_on_real_polynomial_patch_dec27
   (fun g=>(M j g).det) orig p:=by
  obtain ⟨p,covers⟩:=each j
  refine ⟨p,?_⟩;intro v non bad
  obtain ⟨g,gp⟩:=covers v non
  exact gp ((eq j g p v).symm.trans (bad g))
 obtain ⟨F,_,p,ind,covers⟩:=u2_any_finite_family_of_real_hybrid_receiver_and_sender_minor_charts_after_clearing_denominators_keeps_its_all_direction_success_at_one_common_independent_original_mark_dec27 tag Cp Ap orig local0
 refine ⟨F,p,ind,?_⟩;intro j v nz
 by_contra! bad
 exact covers j v nz (fun g=>(eq j g p v).trans (bad g))
end
end RectangularH3.Gale
