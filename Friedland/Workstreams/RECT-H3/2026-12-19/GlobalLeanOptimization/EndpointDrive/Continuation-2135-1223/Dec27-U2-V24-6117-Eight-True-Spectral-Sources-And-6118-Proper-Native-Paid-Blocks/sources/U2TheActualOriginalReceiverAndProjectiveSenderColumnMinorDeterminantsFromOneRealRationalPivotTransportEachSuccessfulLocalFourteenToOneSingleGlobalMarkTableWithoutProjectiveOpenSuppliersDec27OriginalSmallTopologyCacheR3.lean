import U2TheSameGenericPhysicalMarkTableAcceptsAllLocalDedicatedAndSharedProjectivePolynomialPatchesOverOneRealFixedDatasetWithoutAnyExtraAutomorphismInvarianceHypothesisDec27
import U2TheV24TrueNonzeroProjectiveSimultaneousPrivateAndAdditionalFailureTestOnActualComplexMarksHasAnOpenGoodLocusOnEveryPhysicalFrameChartWithoutAdditionalEliminationImportsDec26
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace RectangularH3.Gale
open MvPolynomial Matrix Set Metric IntermediateField
open scoped BigOperators Topology Classical
noncomputable section
private theorem u2_polynomial_evaluation_at_the_common_raw_mark_and_sender_coordinates_is_continuous_6117
    {S : Type*} (p : MvPolynomial S ℂ) : Continuous fun z : S → ℂ => eval z p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous (fun _ : S → ℂ => a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (continuous_apply i)
/-- Fixed physical projective chart: all mark denominators have been cleared.
A column is EITHER an actual receiver vector, OR a homogeneous linear
combination of the original sender directions. No rank/compactness or
equivariance is given as a premise. -/
def u2_original_physical_hybrid_minor_matrix_dec27 {D:Type}{n k N:ℕ}
 (tag:Fin N→Bool)
 (C:Fin N→Fin N→MvPolynomial (D⊕Fin n) ℚ)
 (A:Fin N→Fin N→Fin k→MvPolynomial (D⊕Fin n) ℚ):
 Matrix (Fin N) (Fin N) (MvPolynomial (D⊕(Fin n⊕Fin k)) ℚ):=
 let rem:(D⊕Fin n)→D⊕(Fin n⊕Fin k):=Sum.elim Sum.inl (Sum.inr∘Sum.inl)
 Matrix.of fun i j=>if tag j=true then
  ∑l:Fin k,rename rem (A i j l)*X (.inr (.inr l))
 else rename rem (C i j)

/-- Scaling the postmark direction scales this exact determinant by one
factor for each sender column, and leaves every receiver column fixed. -/
theorem u2_the_literal_genuine_hybrid_determinant_rescales_by_the_product_over_its_actual_selected_sender_columns_dec27
 {D:Type}{n k N:ℕ}(tag:Fin N→Bool)(C:Fin N→Fin N→MvPolynomial (D⊕Fin n) ℚ)
 (A:Fin N→Fin N→Fin k→MvPolynomial (D⊕Fin n) ℚ)
 (orig:D→ℂ)(p:Fin n→ℂ)(v:Fin k→ℂ)(s:ℂ):
 let M:=u2_original_physical_hybrid_minor_matrix_dec27 tag C A
 aeval (Sum.elim orig (Sum.elim p (s • v))) M.det=
 (∏j:Fin N,if tag j=true then s else 1)*aeval (Sum.elim orig (Sum.elim p v)) M.det:=by
 intro M
 let ev (z:Fin k→ℂ):=MvPolynomial.aeval (R:=ℚ) (Sum.elim orig (Sum.elim p z))
 let fac(j:Fin N):ℂ:=if tag j=true then s else 1
 change ev (s • v) M.det=(∏j,fac j)*ev v M.det
 rw [AlgHom.map_det,AlgHom.map_det,←Matrix.det_mul_row fac (M.map (ev v))]
 apply congrArg Matrix.det
 ext i j
 have base(z:Fin k→ℂ):((Sum.elim orig (Sum.elim p z))∘
   (Sum.elim Sum.inl (Sum.inr∘Sum.inl):(D⊕Fin n)→D⊕(Fin n⊕Fin k)))=Sum.elim orig p:=by
   funext t;cases t <;> rfl
 by_cases isMoving:tag j=true
 · simp only [Matrix.map_apply,Matrix.of_apply,M,u2_original_physical_hybrid_minor_matrix_dec27,isMoving,if_true,
    ev,map_sum,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_rename,base,fac,Pi.smul_apply,smul_eq_mul,Sum.elim_inr,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro l _;ring
 · simp [Matrix.map_apply,Matrix.of_apply,M,u2_original_physical_hybrid_minor_matrix_dec27,isMoving,ev,MvPolynomial.aeval_rename,base,fac]

/-- All local successful NO-bad-directions tests, at their own physical
mark witnesses, give a SINGLE independent point for all such literal
determinants. Finite many actual denominator/pivot conditions are also
covered: give each one its own chart with all columns constant; no
continuity of wild field automorphisms or assumption of good open loci. -/
theorem u2_any_finite_family_of_real_hybrid_receiver_and_sender_minor_charts_after_clearing_denominators_keeps_its_all_direction_success_at_one_common_independent_original_mark_dec27
 {D J G:Type}[Fintype D][Fintype J][Fintype G]{n k N:ℕ}
 (tag:J→G→Fin N→Bool)(C:J→G→Fin N→Fin N→MvPolynomial (D⊕Fin n) ℚ)
 (A:J→G→Fin N→Fin N→Fin k→MvPolynomial (D⊕Fin n) ℚ)
 (orig:D→ℂ):
 let P:=fun j g=>(u2_original_physical_hybrid_minor_matrix_dec27 (tag j g) (C j g) (A j g)).det
 let good:=fun j p=>RectangularH3.Backwards107.YearEnd.u2_no_common_original_aftermark_nonzero_sender_on_real_polynomial_patch_dec27 (P j) orig p
 (∀j,∃p:Fin n→ℂ,good j p) →
 ∃F:IntermediateField ℚ ℂ,(∀i,orig i∈F) ∧ ∃p:Fin n→ℂ,AlgebraicIndependent F p ∧ ∀j,good j p:=by
 intro P good non
 classical
 let V:=↥(sphere (0:Fin k→ℂ) 1)
 let U:=fun j=>{p:Fin n→ℂ|good j p}
 have op(j):IsOpen (U j):=by
  let bad:Set ((Fin n→ℂ)×V):={q|∀g,aeval (Sum.elim orig (Sum.elim q.1 q.2.val)) (P j g)=0}
  have hb:IsClosed bad:=by
   have e:bad=⋂g,{q:(Fin n→ℂ)×V|aeval (Sum.elim orig (Sum.elim q.1 q.2.val)) (P j g)=0}:=by ext p;simp [bad]
   rw[e];apply isClosed_iInter;intro g;apply isClosed_eq _ continuous_const
   have co:Continuous (fun q:(Fin n→ℂ)×V=>Sum.elim orig (Sum.elim q.1 q.2.val)):=by
    apply continuous_pi;intro d;rcases d with d|w
    · exact continuous_const
    · rcases w with w|w
      · exact (continuous_apply w).comp continuous_fst
      · exact (continuous_apply w).comp (continuous_subtype_val.comp continuous_snd)
   exact (by simpa only [MvPolynomial.eval_map,←MvPolynomial.aeval_def] using
      (u2_polynomial_evaluation_at_the_common_raw_mark_and_sender_coordinates_is_continuous_6117 ((P j g).map (algebraMap ℚ ℂ))).comp co)
  have open0:=u2_the_good_locus_of_the_all_directions_receiver_test_is_actually_open_on_a_true_physical_continuous_chart_when_failure_is_jointly_closed_on_the_same_compact_direction_space_dec26 bad hb
  convert open0 using 1
  ext p;constructor
  · intro gp u fail
    have nz:∃i,u.val i≠0:=by
     by_contra! none
     have z:u.val=0:=funext none
     have hu:=u.property
     simpa [z] using hu
    exact gp u.val nz fail
  · intro clear v nz dead
    have vn:v≠0:=by obtain ⟨i,hi⟩:=nz;intro e;exact hi (congrFun e i)
    let α:ℂ:=((‖v‖⁻¹:ℝ):ℂ)
    have pos:0<‖v‖:=norm_pos_iff.mpr vn
    have norm:‖α • v‖=1:=by rw [norm_smul];simp [α,Complex.norm_real,abs_of_pos (inv_pos.mpr pos),pos.ne']
    let s:V:=⟨α • v,by simpa [Metric.mem_sphere,dist_zero_right] using norm⟩
    apply clear s
    intro g
    change aeval (Sum.elim orig (Sum.elim p (α • v))) (P j g)=0
    rw [u2_the_literal_genuine_hybrid_determinant_rescales_by_the_product_over_its_actual_selected_sender_columns_dec27,dead g,mul_zero]
 exact RectangularH3.Backwards107.YearEnd.u2_all_original_fin15_projective_equation_systems_on_selected_receiver_patches_hold_at_one_shared_mark_table_without_any_supplied_automorphism_invariance_dec27
  P orig U op non (fun _ _ h=>h)
end
end RectangularH3.Gale
