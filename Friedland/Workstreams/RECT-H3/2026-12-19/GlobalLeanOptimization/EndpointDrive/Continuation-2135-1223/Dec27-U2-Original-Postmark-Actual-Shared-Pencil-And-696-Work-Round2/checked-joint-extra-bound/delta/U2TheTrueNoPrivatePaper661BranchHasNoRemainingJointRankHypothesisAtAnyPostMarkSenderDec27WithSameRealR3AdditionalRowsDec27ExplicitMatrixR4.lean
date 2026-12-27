import U2ActualBadFourteenQuotientDualProjectiveCostDec27
import U2NativeRowsAtOneIndependentArrayHaveTheirLiteralJointParameterBoundWithoutAnAbstractEvaluationMapDec27R5
import U2TheAdditionalReceiverHasExactlyAllNonvanishingOwnerRowsOnItsOwnFreeMarkColumnsDec27R3
import U2OneActualComplexReceiverPickingAllItsFiniteCoordinatesSimultaneouslyOverTheExactFiniteOriginalMarkedDataUsesOnlyTranscendenceBasisAndElementaryPolynomialRootsDec26
namespace RectangularH3.Gale
open Set Module Matrix Submodule IntermediateField
open scoped BigOperators
noncomputable section

/-- Genuine p=0 part of §6.117. The extra B_{h,l} use one independent
point. With the actual physical condition (12) on the sender/receiver
chart and the genuine t−1 parameter cost for the post-mark projective
sender, no annihilating dual exists. No condition on any joint matrix rank
is assumed; the (m−j)d rows belong to different physical B columns. -/
theorem u2_the_no_private_paper_661_branch_in_the_real_original_mark_coordinates_has_no_bad_post_mark_dual_and_needs_no_joint_rank_hypothesis_dec27
    {K₀ L V G D H:Type}[Field K₀][Field L][Algebra K₀ L][Fintype G][Fintype D][Fintype H]
    [DecidableEq G][DecidableEq D](z:(G×D)×H→L)(hz:AlgebraicIndependent K₀ z)
    (S:Finset L)(K:IntermediateField K₀ L)(hk:K=adjoin K₀ (S:Set L))
    [AddCommGroup V][Module K V][FiniteDimensional K V](X:Submodule K V)(ell:V→ₗ[K]L)
    (kill:X≤ell.ker)(w:G→H→V)(visible:∀g,∃h,ell (w g h)≠0)
    (marks:∀(g:G)(d:D),∑h,ell (w g h)*z ((g,d),h)=0)
    {m d j s t:ℕ}(cm:Fintype.card G=m-j)(cd:Fintype.card D=d)(jm:j≤m)(sm:s≤m)
    (cost:S.card+1≤t)(fit:t≤m-s+1)(physical12:finrank K (V⧸X)+j*d+m≤m*d+s):ell=0:=by
  classical
  by_contra bad
  obtain ⟨α,ha,P,cP,field⟩:=u2_the_same_dual_in_the_true_quotient_of_a_bad_shared_receiver_can_be_normalised_and_reconstructed_on_every_original_column_from_at_most_its_exact_quotient_dimension_minus_one_parameters_dec26 X ell bad kill
  let U:=S∪P
  let F:=adjoin K₀ (U:Set L)
  have retain{y:L}(u:y∈adjoin K (P:Set L)):y∈F:=by
    change y∈(adjoin K (P:Set L)).restrictScalars K₀ at u
    rw [hk,adjoin_adjoin_left,←Finset.coe_union] at u;exact u
  let f(g:G)(h:H):F:=⟨ell (w g h)/α,retain (field _)⟩
  let e:=Fintype.equivFin ((G×D)×H)
  let B:Matrix (G×D) ((G×D)×H) F:=fun p q=>if p=q.1 then f p.1 q.2 else 0
  let A:=B.reindex (Equiv.refl _) e
  have zeros(p:G×D):∑q,(B p q:L)*z q=0:=by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single p]
    · change (∑h,(((if p=p then f p.1 h else (0:F)):F):L)*z (p,h))=0
      simp only [if_true]
      change ∑h,(ell (w p.1 h)/α)*z (p,h)=0
      simp_rw [div_mul_eq_mul_div₀];rw [←Finset.sum_div,marks,zero_div]
    · intro q _ hq;simp [B,hq.symm]
    · simp
  have zs:∀p,∑i,(A p i:L)*(z∘e.symm) i=0:=by
    intro p
    exact (e.symm.sum_comp (fun q=>(B p q:L)*z q)).trans (zeros p)
  have lim:=u2_the_unexplained_evaluation_map_is_unnecessary_for_the_joint_rank_bound_on_actual_marked_private_and_shared_receivers_dec27 (z∘e.symm) ((algebraicIndependent_equiv e.symm).mpr hz) U A zs
  let ambient:Matrix (G×D) ((G×D)×H) L:=fun p q=>if p=q.1 then (f p.1 q.2:L) else 0
  have copy:A.map (algebraMap F L)=ambient.reindex (Equiv.refl _) e:=by
    ext p i
    change (algebraMap F L) (if p=(e.symm i).1 then f p.1 (e.symm i).2 else 0)=
      (if p=(e.symm i).1 then (f p.1 (e.symm i).2:L) else 0)
    by_cases same:p=(e.symm i).1
    · rw[if_pos same,if_pos same];rfl
    · rw[if_neg same,if_neg same,map_zero]
  have nonz(g:G):∃h, (f g h:L)≠0:=by
    obtain ⟨h,hh⟩:=visible g;exact ⟨h,div_ne_zero hh ha⟩
  have rr:=u2_the_additional_receiver_really_removes_every_cut_column_for_each_and_only_each_owner_on_which_its_functional_is_nonzero_dec27 (D:=D) (fun g h=>(f g h:L)) nonz
  change ambient.rank=_ at rr
  change (A.map (algebraMap F L)).rank≤U.card at lim
  rw [copy,Matrix.rank_reindex,rr,cm,cd] at lim
  have cu:U.card≤S.card+P.card:=Finset.card_union_le _ _
  have md:j*d+(m-j)*d=m*d:=by rw [←Nat.add_mul,Nat.add_sub_of_le jm]
  omega
end
end RectangularH3.Gale
