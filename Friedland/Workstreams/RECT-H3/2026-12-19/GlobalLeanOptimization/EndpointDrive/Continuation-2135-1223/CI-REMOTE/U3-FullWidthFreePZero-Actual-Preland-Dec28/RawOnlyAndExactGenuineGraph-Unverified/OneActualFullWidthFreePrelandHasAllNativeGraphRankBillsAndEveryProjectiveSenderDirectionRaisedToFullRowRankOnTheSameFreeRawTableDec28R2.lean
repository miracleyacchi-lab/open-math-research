import ActualFullWidthFreeRawGraphRankIsTheWholeOriginalBottomBillPlusItsTruePhysicalOwnerSumAtTheSameUnroundedLDec28R3
import AllUnroundedAmountsOfTheActualPostcutReceiverAndItsDirectionAugmentedColumnsFollowFromTheSeparateOriginalRanksAndTheSingleBlockGraphWithoutChoosingAFrameForTheMovingKernelsDec28

namespace RectangularH3.Gale.Actual6110
open Matrix MvPolynomial Module LinearMap Submodule
open scoped BigOperators Classical
noncomputable section

/-- Actual additional column written in the literal 1314 row coordinate,
polynomial in the unchanged all-anchor/free L. The direction R is an
actual unnormalized input to the sending graph, not an independently
chosen vector in an abstract receiver complement. -/
def nativeFreeActualAddedColumnPolynomialDec28 {B u f n m:ℕ}
    (e:Fin m→Fin (B+1))(v:Fin (B+1)→ℂ)
    (R:Fin m×Fin (B+1)→ℂ)(i:Fin m):
    U2CutRows1314 n 1 (B+1) u f→MvPolynomial (U2CutRaw1314 B u f) ℂ:=
  fun q=>match q with
    | .inl _=>0
    | .inr (.inl _)=>0
    | .inr (.inr (.inl (_,j)))=>C (R (i,j))
    | .inr (.inr (.inr (.inl (_,j))))=>C (-(v (e i)+v j)*R (i,j))
    | .inr (.inr (.inr (.inr (_,l))))=>∑j,C (R (i,j))*u2RawCutVector1314 (.inr l) (e i) j

/-- These are the original receiver's old live columns, alongside the
actual direction columns of the original sender's unchanged row graph. -/
def nativeFreeActualAugmentPolynomialDec28 {B u f n m:ℕ}
    (recv:Fin n→Fin (B+1))(send:Fin m→Fin (B+1))(v:Fin (B+1)→ℂ)
    (R:Fin m×Fin (B+1)→ℂ):
    Matrix (U2CutRows1314 n 1 (B+1) u f) ((Fin n×Fin (B+1))⊕Fin m)
      (MvPolynomial (U2CutRaw1314 B u f) ℂ):=
  fun q=>Sum.elim (nativeFreeActualGraphDec28 recv v q)
      (fun i=>nativeFreeActualAddedColumnPolynomialDec28 send v R i q)

theorem nativeFreeActualAddedColumnEvaluatesToExactlyTheTopOnlyOriginalSenderReadDec28
    {B u f E n m:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (e:Fin m→Fin (B+1))(v:Fin (B+1)→ℂ)
    (R:Fin m×Fin (B+1)→ℂ)(raw:U2CutRaw1314 B u f→ℂ)(i:Fin m)
    (q:U2CutRows1314 n 1 (B+1) u f):
    eval raw (nativeFreeActualAddedColumnPolynomialDec28 e v R i q)=
      nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord
        (nativeFreeActualUnrestrictedOwnerReadDec28 ord v raw (e i) (fun j=>R (i,j))) q:=by
  classical
  rcases q with k|k|⟨p,j⟩|⟨p,j⟩|⟨p,l⟩
  · exact map_zero (eval raw)
  · exact map_zero (eval raw)
  · change eval raw (C (R (i,j)))=
      sameRealOwner1606 v (nativeFreeRestrictionDec28 raw) (e i) (fun k=>R (i,k))
        (ord (ord.symm (.inl j)))
    rw [ord.apply_symm_apply]
    exact eval_C raw _
  · change eval raw (C (-(v (e i)+v j)*R (i,j)))=
      sameRealOwner1606 v (nativeFreeRestrictionDec28 raw) (e i) (fun k=>R (i,k))
        (ord (ord.symm (.inr (.inl j))))
    rw [ord.apply_symm_apply]
    exact eval_C raw _
  · change eval raw (∑j,C (R (i,j))*u2RawCutVector1314 (.inr l) (e i) j)=
      sameRealOwner1606 v (nativeFreeRestrictionDec28 raw) (e i) (fun k=>R (i,k))
        (ord (ord.symm (.inr (.inr l))))
    rw [ord.apply_symm_apply]
    change eval raw (∑j,C (R (i,j))*u2RawCutVector1314 (.inr l) (e i) j)=
      ∑j,eval (nativeFreeRestrictionDec28 raw) (u2RawCutVector1314 (.inr l) (e i) j)*R (i,j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,eval_C,nativeFreeRestrictionPreservesLiteralFreeColumnEvalDec28,mul_comm]

/-- Exact physical range of the evaluated augmented original matrix, using
the accepted arbitrary top-only graph-column span theorem once. -/
theorem nativeFreeActualAugmentRangeDec28
    {B u f E n m:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (recv:Fin n→Fin (B+1))(send:Fin m→Fin (B+1))(v:Fin (B+1)→ℂ)
    (R:Fin m×Fin (B+1)→ℂ)(raw:U2CutRaw1314 B u f→ℂ):
    let M:=(nativeFreeActualGraphDec28 (u:=u) (f:=f) recv v).map (eval raw)
    let H:=(nativeFreeActualAugmentPolynomialDec28 (u:=u) (f:=f) recv send v R).map (eval raw)
    let F(i:Fin m):=nativeFreeActualUnrestrictedOwnerReadDec28 ord v raw (send i) (fun j=>R (i,j))
    H.mulVecLin.range=M.mulVecLin.range⊔(span ℂ (Set.range F)).map (nativeFreeTopOnlyDec28 ord):=by
  classical
  intro M H F
  let ins:=nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord
  let aug:=Matrix.of (fun (q:U2CutRows1314 n 1 (B+1) u f)
        (j:(Fin n×Fin (B+1))⊕Fin m)=>Sum.elim (fun a=>M q a) (fun i=>ins (F i) q) j)
  have same:H=aug:=by
    ext q j
    cases j with
    | inl a=>rfl
    | inr i=>exact nativeFreeActualAddedColumnEvaluatesToExactlyTheTopOnlyOriginalSenderReadDec28 ord send v R raw i q
  rw [same]
  exact RectangularH3.Gale.AllTrueRawUnroundedBeforeSpectrumDec28.the_augmented_native_graph_matrix_uses_exactly_the_old_physical_range_and_the_top_embedding_of_its_all_owner_direction_span_dec28 M ins F

/-- The preland witness supplies all ordinary polynomial rank tests and
the original projective extension at EVERY nonzero raw sender relation.
No direction-dependent choice of the free raw parameter occurs. Keep
the literal true cuts separate, so their openness can be checked along
with this all-direction predicate before spectrum regularization. -/
theorem actual_full_width_free_pzero_preland_at_one_raw_graph_has_the_sender_full_row_rank_receiver_full_column_rank_and_every_native_direction_extension_dec28
    {B f E d u m s:ℕ}(he:E=2*(B+1)+f)(dim:B=d+u)
    (ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (dp:2≤d)(up:2≤u)(mass:E=m*d+s)(sd:s≤d)(fill:s≤m)(fit:d-s≤m-s+1):
    ∃v:Fin (B+1)→ℂ,Function.Injective v ∧ Function.Injective (fun i=>v i^2) ∧
      ∀lab:(Fin (m+1)⊕Fin m)↪Fin (B+1),∃raw:U2CutRaw1314 B u f→ℂ,
      let send:=fun i:Fin (m+1)=>lab (.inl i)
      let recv:=fun i:Fin m=>lab (.inr i)
      let S:=(nativeFreeActualGraphDec28 (u:=u) (f:=f) send v).map (eval raw)
      let G:=(nativeFreeActualGraphDec28 (u:=u) (f:=f) recv v).map (eval raw)
      (∀i,Function.Surjective (nativeFreeActualAnchorRowsDec28 raw (lab i))) ∧
      S.rank=(m+1)*(u+1)+E ∧ G.rank=m*(B+1) ∧
      (∀R:Fin (m+1)×Fin (B+1)→ℂ,R≠0→S.mulVec R=0→
          ((nativeFreeActualAugmentPolynomialDec28 (u:=u) (f:=f) recv send v R).map (eval raw)).rank=m*(u+1)+E):=by
  classical
  obtain ⟨v,hv,hv2,w⟩:=
    actual_full_width_free_pzero_on_one_actual_raw_array_before_spectrum_has_all_original_owner_dims_sender_span_receiver_rank_and_every_direction_dec28
       he dim ord dp up mass sd fill fit
  refine ⟨v,hv,hv2,?_⟩
  intro lab
  obtain ⟨raw,onto,_,full,md,every⟩:=w lab
  refine ⟨raw,?_⟩
  intro send recv S G
  have hs:S.rank=(m+1)*(u+1)+E:=by
    have h:=nativeFreeOriginalGraphRankExactlyBottomOwnerAnchorBillPlusTheSamePhysicalSumDec28 ord send v raw (fun i=>onto (.inl i))
    rw [full] at h
    rw [finrank_top,Module.finrank_pi,Fintype.card_fin] at h
    exact h
  have hg0:G.rank=m*(u+1)+m*d:=by
    have h:=nativeFreeOriginalGraphRankExactlyBottomOwnerAnchorBillPlusTheSamePhysicalSumDec28 ord recv v raw (fun i=>onto (.inr i))
    rw [md] at h
    exact h
  have hg:G.rank=m*(B+1):=by
    rw [hg0,dim]
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨onto,hs,hg,?_⟩
  intro R nonzero zero
  let I:=nativeFreeTopOnlyDec28 (u:=u) (n:=m) ord
  let M(i:Fin (m+1)):=nativeFreeActualUnrestrictedOwnerReadDec28 ord v raw (send i) (fun j=>R (i,j))
  have top:S.mulVec R=nativeFreeTopOnlyDec28 (u:=u) (n:=m+1) ord 0:=zero.trans (map_zero _).symm
  obtain ⟨inside,sum,nz⟩:=nativeFreeActualTopOnlyInputReadsAllPhysicalOwnersAndExactlyItsTargetDec28 ord send v raw R 0 top
  have whole:span ℂ (Set.range M)⊔(Finset.univ.sup (fun i:Fin m=>nativeFreeActualCutPolarDec28 ord v raw (recv i)))=⊤:=
    every M inside sum (nz nonzero)
  let H:=(nativeFreeActualAugmentPolynomialDec28 (u:=u) (f:=f) recv send v R).map (eval raw)
  have Hrange:H.mulVecLin.range=G.mulVecLin.range⊔(span ℂ (Set.range M)).map I:=
    nativeFreeActualAugmentRangeDec28 ord recv send v R raw
  have D:G.mulVecLin.range.comap I=Finset.univ.sup (fun i:Fin m=>nativeFreeActualCutPolarDec28 ord v raw (recv i)):=
    nativeFreeActualGraphTopOnlyRangeEqualsTheCompleteSelectedOriginalOwnerPolarSumDec28 ord recv v raw
  have inc:=RectangularH3.Gale.FullOriginalSeparateRowsDec28.the_increase_of_the_original_constraint_matrix_column_rank_on_marked_sender_directions_is_its_actual_extra_span_modulo_the_true_receiver
    I (nativeFreeTopOnlyIsInjectiveDec28 ord) G.mulVecLin.range (span ℂ (Set.range M))
  change finrank ℂ (G.mulVecLin.range⊔(span ℂ (Set.range M)).map I)+finrank ℂ (G.mulVecLin.range.comap I)=
    finrank ℂ G.mulVecLin.range+finrank ℂ (G.mulVecLin.range.comap I⊔span ℂ (Set.range M)) at inc
  rw [←Hrange,D,md,sup_comm,whole,finrank_top,Module.finrank_pi,Fintype.card_fin] at inc
  change H.rank+m*d=G.rank+E at inc
  rw [hg0] at inc
  change H.rank=_
  omega

end
end RectangularH3.Gale.Actual6110
