import OneGenuineFullWidthFreeNativePrecutAndItsSelectedZeroPrivateSenderAndReceiverDirectionsAllUseTheSameOriginalRawAnchorAndFreeArrayDec28R4
import OneSupOnTheActualFiniteSetOfOwnerBanksIsExactlyTheOriginalIndexedRectangleSpanDec28

set_option maxHeartbeats 1600000
namespace RectangularH3.Gale.Actual6110
open Matrix MvPolynomial Module LinearMap Submodule
open scoped BigOperators
noncomputable section

/-- Restrict ONLY the free row slots of the same original full raw L.
No arbitrary independent free row table is a parameter of the final
actual raw owner space. -/
def nativeFreeRestrictionDec28 {B u f:ℕ}(raw:U2CutRaw1314 B u f→ℂ):
    U2CutRaw1314 B 0 f→ℂ:=
  fun q=>q.1.elim Fin.elim0 (fun l=>raw (.inr l,q.2))

/-- Every free polynomial column is literally unchanged under restriction. -/
theorem nativeFreeRestrictionPreservesLiteralFreeColumnEvalDec28
    {B u f:ℕ}(raw:U2CutRaw1314 B u f→ℂ)(l:Fin f)(i j:Fin (B+1)):
    eval (nativeFreeRestrictionDec28 raw) (u2RawCutVector1314 (.inr l) i j)=
    eval raw (u2RawCutVector1314 (.inr l) i j):=by
  have valueZero {U F:ℕ}(z:U2CutRaw1314 B U F→ℂ)(row:Fin U⊕Fin F):
      eval z (u2RawCutVector1314 row i 0)= -(∑t:Fin B,z (row,t,i)):=by
    let P:Fin B→MvPolynomial (U2CutRaw1314 B U F) ℂ:=fun t=>X (row,t,i)
    have p:u2RawCutVector1314 row i 0= -(∑t:Fin B,P t):=by
      change Fin.cons (-(∑t:Fin B,P t)) P 0=_
      exact Fin.cons_zero ..
    calc
      _=eval z (-(∑t:Fin B,P t)):=congrArg (eval z) p
      _= -(eval z (∑t:Fin B,P t)):=map_neg (eval z) _
      _= -(∑t:Fin B,eval z (P t)):=congrArg (fun a:ℂ=> -a) (map_sum (eval z) P Finset.univ)
      _= -(∑t:Fin B,z (row,t,i)):=congrArg (fun a:ℂ=> -a)
        (Finset.sum_congr rfl (fun t _=>eval_X z (row,t,i)))
  have valueSucc {U F:ℕ}(z:U2CutRaw1314 B U F→ℂ)(row:Fin U⊕Fin F)(t:Fin B):
     eval z (u2RawCutVector1314 row i t.succ)=z (row,t,i):=by
    let P:Fin B→MvPolynomial (U2CutRaw1314 B U F) ℂ:=fun t=>X (row,t,i)
    have p:u2RawCutVector1314 row i t.succ=P t:=by
      change Fin.cons (-(∑t:Fin B,P t)) P t.succ=_
      exact Fin.cons_succ ..
    exact (congrArg (eval z) p).trans (eval_X z (row,t,i))
  refine Fin.cases ?_ (fun k=>?_) j
  · calc
      _= -(∑t:Fin B,nativeFreeRestrictionDec28 raw (.inr l,t,i)):=valueZero _ _
      _= -(∑t:Fin B,raw (.inr l,t,i)):=rfl
      _=_:=(valueZero raw (.inr l)).symm
  · calc
      _=nativeFreeRestrictionDec28 raw (.inr l,k,i):=valueSucc _ _ k
      _=raw (.inr l,k,i):=rfl
      _=_:=(valueSucc raw (.inr l) k).symm

/-- The actual common ambient R,Q plus all free scalars is the same
linear read on the original hyperplane R_i=0 when all literal free
column evaluations agree. This transfers the R4 pre-cut chosen K to
the *single final raw parameter* rather than separately choosing it. -/
theorem nativeFreeOwnerReadOfTheActualFullRawEqualsTheOriginalChosenFreeReadDec28
    {B u f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (v:Fin (B+1)→ℂ)(free:U2CutRaw1314 B 0 f→ℂ)(raw:U2CutRaw1314 B u f→ℂ)
    (same:∀l:Fin f,∀i j,eval raw (u2RawCutVector1314 (.inr l) i j)=eval free (u2RawCutVector1314 (.inr l) i j))
    (i:Fin (B+1)):
    nativeFreeFullWidthOwnerReadDec28 ord v (nativeFreeRestrictionDec28 raw) i=
    nativeFreeFullWidthOwnerReadDec28 ord v free i:=by
  have sameGraph:sameRealOwner1606 v (nativeFreeRestrictionDec28 raw) i=
      sameRealOwner1606 v free i:=by
    apply LinearMap.ext
    intro R
    funext q
    rcases q with j|j|l
    · rfl
    · rfl
    · change (∑j,eval (nativeFreeRestrictionDec28 raw) (u2RawCutVector1314 (.inr l) i j)*R j)=
        ∑j,eval free (u2RawCutVector1314 (.inr l) i j)*R j
      simp_rw [nativeFreeRestrictionPreservesLiteralFreeColumnEvalDec28,same]
  unfold nativeFreeFullWidthOwnerReadDec28
  rw [sameGraph]

/-- Literal physical d-plane after imposing the actual u anchor rows
and all free rows of that exact raw table. -/
def nativeFreeActualCutPolarDec28 {B u f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (v:Fin (B+1)→ℂ)(raw:U2CutRaw1314 B u f→ℂ)(i:Fin (B+1)):
    Submodule ℂ (Fin E→ℂ):=
  (nativeFreeActualAnchorRowsDec28 raw i).ker.map
    (nativeFreeFullWidthOwnerReadDec28 ord v (nativeFreeRestrictionDec28 raw) i)

theorem actualFreeRawPolarEqualsTheChosenCutPlaneWhenTheLiteralOriginalCutIsRealizedDec28
    {B u f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (v:Fin (B+1)→ℂ)(free:U2CutRaw1314 B 0 f→ℂ)(raw:U2CutRaw1314 B u f→ℂ)
    (same:∀l:Fin f,∀i j,eval raw (u2RawCutVector1314 (.inr l) i j)=eval free (u2RawCutVector1314 (.inr l) i j))
    (i:Fin (B+1))(K:Submodule ℂ (Fin E→ℂ))
    (inside:K≤(nativeFreeFullWidthOwnerReadDec28 ord v free i).range)
    (cut:∀R:trueRow1606 (K:=ℂ) i,
     nativeFreeFullWidthOwnerReadDec28 ord v free i R∈K ↔
     ∀l:Fin u,∑j,((Pi.single (0:Fin (B+1)) (1:ℂ):Fin (B+1)→ℂ) j+
          eval raw (u2RawCutVector1314 (.inl l) i j))*R.val j=0):
    nativeFreeActualCutPolarDec28 ord v raw i=K:=by
  have eqRead:=nativeFreeOwnerReadOfTheActualFullRawEqualsTheOriginalChosenFreeReadDec28 ord v free raw same i
  unfold nativeFreeActualCutPolarDec28
  rw [eqRead]
  apply le_antisymm
  · rintro M ⟨R,mem,rfl⟩
    apply (cut R).mpr
    rw [LinearMap.mem_ker] at mem
    intro l
    exact congrFun mem l
  · intro M mem
    obtain ⟨R,eq⟩:=inside mem
    refine ⟨R,?_,eq⟩
    rw [LinearMap.mem_ker]
    have imageMem:nativeFreeFullWidthOwnerReadDec28 ord v free i R∈K:=by rw [eq];exact mem
    funext l
    exact ((cut R).mp imageMem) l

/-- Instantiate the already accepted arbitrary finite sup/span theorem
at the actual Fin m×Fin d roster, eliminating only the univ subtype. -/
theorem originalFullFinRosterSupExactlyTheAcceptedIndexedRectangleSpanDec28
    {m d E:ℕ}(w:Fin m→Fin d→Fin E→ℂ):
    Finset.univ.sup (fun i:Fin m=>span ℂ (Set.range (w i)))=
      span ℂ (Set.range (fun q:Fin m×Fin d=>w q.1 q.2)):=by
  classical
  let indexed:((↥(Finset.univ:Finset (Fin m)))×Fin d)→Fin E→ℂ:=fun q=>w q.1 q.2
  have setEq:Set.range indexed=Set.range (fun q:Fin m×Fin d=>w q.1 q.2):=by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨(q.1.val,q.2),rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨(⟨q.1,Finset.mem_univ _⟩,q.2),rfl⟩
  calc
    _=span ℂ (Set.range indexed):=
      RectangularH3.Gale.FullOriginalSeparateRowsDec28.actual_slice_receiver_sup_range Finset.univ w
    _=_:=congrArg (span ℂ) setEq

/-- The actual positive-free preland local condition, with no chosen
abstract K supplied and no additional free coordinates. The full sender
sum, exact md receiver sum, and every nonzero actual sender direction
are all already true on ONE original raw L evaluated in its own marked
owner graph. This is the genuine raw predicate to regularize and
transport to the full r labels, not yet the final grid. -/
theorem actual_full_width_free_pzero_on_one_actual_raw_array_before_spectrum_has_all_original_owner_dims_sender_span_receiver_rank_and_every_direction_dec28
    {B f E d u m s:ℕ}(he:E=2*(B+1)+f)(dim:B=d+u)
    (ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (dp:2≤d)(up:2≤u)(mass:E=m*d+s)(sd:s≤d)(fill:s≤m)(fit:d-s≤m-s+1):
    ∃v:Fin (B+1)→ℂ,Function.Injective v ∧ Function.Injective (fun i=>v i^2) ∧
      ∀lab:(Fin (m+1)⊕Fin m)↪Fin (B+1),∃raw:U2CutRaw1314 B u f→ℂ,
      let K:=fun i:Fin (m+1)⊕Fin m=>nativeFreeActualCutPolarDec28 ord v raw (lab i)
      let send:=Finset.univ.sup (fun i:Fin (m+1)=>K (.inl i))
      let recv:=Finset.univ.sup (fun i:Fin m=>K (.inr i))
      (∀i,Function.Surjective (nativeFreeActualAnchorRowsDec28 raw (lab i))) ∧
      (∀i,finrank ℂ (K i)=d) ∧ send=⊤ ∧ finrank ℂ recv=m*d ∧
      (∀M:Fin (m+1)→Fin E→ℂ,(∀i,M i∈K (.inl i))→(∑i,M i)=0→M≠0→
          span ℂ (Set.range M)⊔recv=⊤):=by
  classical
  obtain ⟨v,free,hv,hv2,w,ready⟩:=
    actual_full_width_free_pzero_preland_at_one_original_free_table_has_the_full_receiver_and_all_sender_directions_and_one_exact_raw_cut_dec28 he dim ord dp up mass sd fill fit
  refine ⟨v,hv,hv2,?_⟩
  intro lab
  obtain ⟨z,proof⟩:=ready lab
  let A(i:Fin (m+1))(j:Fin d):Fin E→ℂ:=w (lab (.inl i),Fin.castLEEmb (show d≤B by omega) j)
  let Z(i:Fin m)(j:Fin d):Fin E→ℂ:=∑h:Fin B,z ((i,j),h) • w (lab (.inr i),h)
  let C(i:Fin (m+1)⊕Fin m):Submodule ℂ (Fin E→ℂ):=span ℂ (Set.range (Sum.elim A Z i))
  let D:Matrix (Fin E) (Fin (m+1)×Fin d) ℂ:=fun e q=>A q.1 q.2 e
  change (D.rank=E ∧ finrank ℂ D.mulVecLin.ker=d-s) ∧ _ at proof
  obtain ⟨sender,inside,dims,md,all,raw,same,onto,cut⟩:=proof
  refine ⟨raw,?_⟩
  intro K send recv
  have eq(i:Fin (m+1)⊕Fin m):K i=C i:=
    actualFreeRawPolarEqualsTheChosenCutPlaneWhenTheLiteralOriginalCutIsRealizedDec28 ord v free raw same (lab i) (C i) (inside i) (cut i)
  have SA:send=span ℂ (Set.range (fun q:Fin (m+1)×Fin d=>A q.1 q.2)):=by
    change Finset.univ.sup (fun i=>K (.inl i))=_
    simp_rw [eq]
    exact originalFullFinRosterSupExactlyTheAcceptedIndexedRectangleSpanDec28 A
  have SZ:recv=span ℂ (Set.range (fun q:Fin m×Fin d=>Z q.1 q.2)):=by
    change Finset.univ.sup (fun i=>K (.inr i))=_
    simp_rw [eq]
    exact originalFullFinRosterSupExactlyTheAcceptedIndexedRectangleSpanDec28 Z
  have rankSend:finrank ℂ send=E:=by
    have h:=sender.1
    rw [Matrix.rank_eq_finrank_span_cols] at h
    change finrank ℂ (span ℂ (Set.range (fun q:Fin (m+1)×Fin d=>A q.1 q.2)))=E at h
    rw [SA];exact h
  have full:send=⊤:=by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,Module.finrank_pi,Fintype.card_fin,rankSend]
  refine ⟨onto,fun i=>by rw[eq];exact dims i,full,by rw[SZ];exact md,?_⟩
  intro M mem sum nz
  have memC(i:Fin (m+1)):M i∈C (.inl i):=by rw[←eq];exact mem i
  rw[SZ]
  exact all M memC sum nz
end
end RectangularH3.Gale.Actual6110
