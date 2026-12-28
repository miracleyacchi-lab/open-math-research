import CanonicalS1TrueFourAxisPositiveTailAndFullPaper679Dec26Part1
import U2True6110OneOwnerGraphInActualRQTailsAndItsPaidCoordinate1606
import U2SameComplexPhysicalAnchorOnTheSelectedOwnerPlanesAsRequired1719
import OneTruePZeroLocalUnroundedReceiverPaidBeforeEverySenderNoLongerNeedsAReceiverRankOrAnySuppliedTDimensionForTheNativeSenderSlotKernelDec28

set_option maxHeartbeats 2000000
namespace RectangularH3.Gale.Actual6110
open Matrix MvPolynomial Module LinearMap Submodule
open scoped BigOperators
noncomputable section

/-- CHANGE OF COORDINATES ONLY. The old positive free-row output really
has 2*b+f coordinates. The reindexing retains every R,Q, and free scalar
from the same physical graph, unlike dropping/rounding a free row. -/
def nativeFreeFullWidthCoordDec28 {B f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f):
    (Real6110Outputs1606 (B+1) f→ℂ)≃ₗ[ℂ](Fin E→ℂ):=
  LinearEquiv.piCongrLeft ℂ (fun _:Fin E=>ℂ) ord.symm

def nativeFreeFullWidthOwnerReadDec28 {B f E:ℕ}
    (ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (v:Fin (B+1)→ℂ)(free:U2CutRaw1314 B 0 f→ℂ)(i:Fin (B+1)):
    trueRow1606 (K:=ℂ) i→ₗ[ℂ](Fin E→ℂ):=
  (nativeFreeFullWidthCoordDec28 ord).toLinearMap.comp
    ((sameRealOwner1606 v free i).comp (trueRow1606 (K:=ℂ) i).subtype)

/-- ALL truncated tests and every physical row-slot are supplied by the
already accepted positive free-row unequal-multiplicity theorem, at a
single original free raw table chosen before the local sender roster.
Its vectors are merely reindexed, not replaced by abstract new polars. -/
theorem actual_full_width_free_bank_before_any_pzero_roster_owns_the_same_all_original_owner_slots_dec28
    {B f E:ℕ}(mass:E=2*(B+1)+f)
    (ord:Fin E≃Real6110Outputs1606 (B+1) f):
    ∃(v:Fin (B+1)→ℂ)(free:U2CutRaw1314 B 0 f→ℂ),
      Function.Injective v ∧ Function.Injective (fun i=>v i^2) ∧
      ∃w:Fin (B+1)×Fin B→Fin E→ℂ,
         (∀p,w p∈(nativeFreeFullWidthOwnerReadDec28 ord v free p.1).range) ∧
         (∀n,n≤E→∀e:Fin n↪Fin (B+1)×Fin B,LinearIndependent ℂ (w∘e)) := by
  classical
  let J:=Σn:Fin (E+1),Fin n.val↪Fin (B+1)×Fin B
  let _ : Fintype J:=inferInstanceAs (Fintype (Σn:Fin (E+1),Fin n.val↪Fin (B+1)×Fin B))
  obtain ⟨v,free,hv,hvs,W,inside,all⟩:=
    u2_the_native_high_free_chart_accepts_all_unequal_multiplicities_at_its_full_actual_ambient_room
      B f (fun j:J=>j.1.val) (fun j=>by rw [←mass];exact Nat.le_of_lt_succ j.1.isLt) (fun j=>j.2)
  let C:=nativeFreeFullWidthCoordDec28 ord
  let w:=fun p=>C (W p)
  refine ⟨v,free,hv,hvs,w,?_,?_⟩
  · intro p
    obtain ⟨R,mem,eq⟩:=inside p
    exact ⟨⟨R,mem⟩,congrArg C eq⟩
  · intro n room e
    have ind:=all ⟨⟨n,Nat.lt_succ_of_le room⟩,e⟩
    exact ind.map' C.toLinearMap (LinearMap.ker_eq_bot.mpr C.injective)

/-- The literal u physical anchor rows, as a linear map on the *original*
owner hyperplane R_i=0, retaining the same raw coefficient values. -/
def nativeFreeActualAnchorRowsDec28 {B u f:ℕ}(raw:U2CutRaw1314 B u f→ℂ)
    (i:Fin (B+1)):trueRow1606 (K:=ℂ) i→ₗ[ℂ](Fin u→ℂ) where
  toFun:=fun R l=>∑j,(Pi.single (0:Fin (B+1)) (1:ℂ) j+
    eval raw (u2RawCutVector1314 (.inl l) i j))*R.val j
  map_add':=by
    intro x y
    funext l
    simp only [Pi.add_apply,Submodule.coe_add,mul_add,Finset.sum_add_distrib]
  map_smul':=by
    intro a x
    funext l
    simp only [Pi.smul_apply,Submodule.coe_smul,smul_eq_mul]
    simp [Finset.mul_sum,mul_left_comm]

/-- At any real positive free-row bank, select the actual d-planes with
the genuine original anchor coefficients, WITHOUT replacing or varying
the already chosen free-row polynomials. The exact old Rado cut theorem
1414 is consumed directly on the existing trueRow1606. -/
theorem every_chosen_actual_free_native_plane_is_cut_by_one_original_anchor_array_and_all_the_same_free_columns_dec28
    {B f E d u n:ℕ}(dim:B=d+u)
    (ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (v:Fin (B+1)→ℂ)(free:U2CutRaw1314 B 0 f→ℂ)
    (lab:Fin n↪Fin (B+1))(K:Fin n→Submodule ℂ (Fin E→ℂ))
    (inside:∀i,K i≤(nativeFreeFullWidthOwnerReadDec28 ord v free (lab i)).range)
    (dims:∀i,finrank ℂ (K i)=d):
    ∃z:U2CutRaw1314 B u f→ℂ,
      (∀l:Fin f,∀i j,eval z (u2RawCutVector1314 (.inr l) i j)
           =eval free (u2RawCutVector1314 (.inr l) i j)) ∧
      (∀i,Function.Surjective (nativeFreeActualAnchorRowsDec28 z (lab i))) ∧
      (∀i,∀R:trueRow1606 (K:=ℂ) (lab i),
        nativeFreeFullWidthOwnerReadDec28 ord v free (lab i) R∈K i ↔
        ∀l:Fin u,∑j,(Pi.single (0:Fin (B+1)) (1:ℂ) j+
               eval z (u2RawCutVector1314 (.inl l) (lab i) j))*R.val j=0) := by
  classical
  let A(i:Fin n):trueRow1606 (K:=ℂ) (lab i)→ₗ[ℂ](Fin E→ℂ):=
    nativeFreeFullWidthOwnerReadDec28 ord v free (lab i)
  let S(i:Fin n):=(K i).comap (A i)
  have ia(i):Function.Injective (A i):=
    (nativeFreeFullWidthCoordDec28 ord).injective.comp
      ((original6110_owner_graph_uses_all_its_original_R_Q_and_free_rows1606 v free (lab i)).1.comp Subtype.val_injective)
  have img(i):(S i).map (A i)=K i:=Submodule.map_comap_eq_self (inside i)
  have dimS(i):finrank ℂ (S i)=d:=
    (Submodule.equivMapOfInjective (A i) (ia i) (S i)).finrank_eq.trans
      ((congrArg (fun V:Submodule ℂ (Fin E→ℂ)=>finrank ℂ V) (img i)).trans (dims i))
  let g:Fin (B+1)→ℂ:=Pi.single 0 1
  have hg:(∑j,g j)=1:=by simp [g,Pi.single_apply]
  obtain ⟨a,anc⟩:=u2_original_shared_raw_for_just_selected_Rado_planes1414 lab
    (fun i=>trueRow1606 (K:=ℂ) (lab i))
    (fun i=>(original6110_owner_graph_uses_all_its_original_R_Q_and_free_rows1606 v free (lab i)).2.1.trans dim)
    (fun i R=>R.property) S dimS g hg
  -- Inline only the literal shared disjoint row labels. Neither free
  -- values nor the selected d-planes are changed.
  let z:U2CutRaw1314 B u f→ℂ:=fun q=>q.1.elim (fun l=>a (.inl l,q.2)) (fun l=>free (.inr l,q.2))
  have sameA(l:Fin u)(i j:Fin (B+1)):
      eval z (u2RawCutVector1314 (.inl l) i j)=eval a (u2RawCutVector1314 (.inl l) i j):=by
    refine Fin.cases ?_ (fun t=>?_) j <;> simp [z,u2RawCutVector1314]
  have sameF(l:Fin f)(i j:Fin (B+1)):
      eval z (u2RawCutVector1314 (.inr l) i j)=eval free (u2RawCutVector1314 (.inr l) i j):=by
    refine Fin.cases ?_ (fun t=>?_) j <;> simp [z,u2RawCutVector1314]
  have exactCut(i:Fin n)(R:trueRow1606 (K:=ℂ) (lab i)):
      R∈S i ↔ ∀l:Fin u,∑j,(Pi.single (0:Fin (B+1)) (1:ℂ) j+
               eval z (u2RawCutVector1314 (.inl l) (lab i) j))*R.val j=0:=by
    simpa only [sameA,g] using (anc i R).symm
  have onto(i:Fin n):Function.Surjective (nativeFreeActualAnchorRowsDec28 z (lab i)):=by
    let cut:=nativeFreeActualAnchorRowsDec28 z (lab i)
    have eq:cut.ker=S i:=by
      ext R
      rw [LinearMap.mem_ker]
      constructor
      · intro zero
        apply (exactCut i R).mpr
        intro l;exact congrFun zero l
      · intro mem
        funext l
        exact (exactCut i R).mp mem l
    have count:=cut.finrank_range_add_finrank_ker
    rw [eq,dimS,(original6110_owner_graph_uses_all_its_original_R_Q_and_free_rows1606 v free (lab i)).2.1] at count
    have dimr:finrank ℂ cut.range=u:=by omega
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [dimr,finrank_top,Module.finrank_pi,Fintype.card_fin]
  refine ⟨z,sameF,onto,?_⟩
  intro i R
  change R∈S i ↔ _
  exact exactCut i R

/-- Genuine large/full-width side §6.108/109 with A0=f>0 retained: one
original free graph and one common physical anchor choice for the chosen
roster, with the SAME R4 verified p0 full receiver and every nonzero
sender direction of (14). No unproved bank/directness or receiver rank
supplier is in the statement. The subsequent spectral/global marks
transfer is still a separate obligation and is not asserted here. -/
theorem actual_full_width_free_pzero_preland_at_one_original_free_table_has_the_full_receiver_and_all_sender_directions_and_one_exact_raw_cut_dec28
    {B f E d u m s:ℕ}(he:E=2*(B+1)+f)(dim:B=d+u)
    (ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (dp:2≤d)(up:2≤u)(mass:E=m*d+s)(sd:s≤d)(fill:s≤m)(fit:d-s≤m-s+1):
    ∃(v:Fin (B+1)→ℂ)(free:U2CutRaw1314 B 0 f→ℂ),
     Function.Injective v ∧ Function.Injective (fun i=>v i^2) ∧
     ∃w:Fin (B+1)×Fin B→Fin E→ℂ,
     ∀lab:(Fin (m+1)⊕Fin m)↪Fin (B+1),∃z:(Fin m×Fin d)×Fin B→ℂ,
     let send:=fun (i:Fin (m+1))(j:Fin d)=>w (lab (.inl i),Fin.castLEEmb (show d≤B by omega) j)
     let recv:=fun (i:Fin m)(j:Fin d)=>∑h:Fin B,z ((i,j),h) • w (lab (.inr i),h)
     let K:=fun i:Fin (m+1)⊕Fin m=>span ℂ (Set.range (Sum.elim send recv i))
     let D:Matrix (Fin E) (Fin (m+1)×Fin d) ℂ:=fun e q=>send q.1 q.2 e
     (D.rank=E ∧ finrank ℂ D.mulVecLin.ker=d-s) ∧
     (∀i,K i≤(nativeFreeFullWidthOwnerReadDec28 ord v free (lab i)).range) ∧
     (∀i,finrank ℂ (K i)=d) ∧
     finrank ℂ (span ℂ (Set.range (fun q:Fin m×Fin d=>recv q.1 q.2)))=m*d ∧
     (∀M:Fin (m+1)→Fin E→ℂ,(∀i,M i∈K (.inl i))→(∑i,M i)=0→M≠0→
         span ℂ (Set.range M)⊔span ℂ (Set.range (fun q:Fin m×Fin d=>recv q.1 q.2))=⊤) ∧
     ∃raw:U2CutRaw1314 B u f→ℂ,
       (∀l:Fin f,∀i j,eval raw (u2RawCutVector1314 (.inr l) i j)
            =eval free (u2RawCutVector1314 (.inr l) i j)) ∧
       (∀i,Function.Surjective (nativeFreeActualAnchorRowsDec28 raw (lab i))) ∧
       ∀i,∀R:trueRow1606 (K:=ℂ) (lab i),
        nativeFreeFullWidthOwnerReadDec28 ord v free (lab i) R∈K i ↔
        ∀l:Fin u,∑j,(Pi.single (0:Fin (B+1)) (1:ℂ) j+
                eval raw (u2RawCutVector1314 (.inl l) (lab i) j))*R.val j=0 := by
  classical
  obtain ⟨v,free,hv,hv2,w,inside,live⟩:=
    actual_full_width_free_bank_before_any_pzero_roster_owns_the_same_all_original_owner_slots_dec28 he ord
  refine ⟨v,free,hv,hv2,w,?_⟩
  intro lab
  obtain ⟨z,success⟩:=
    RectangularH3.Gale.one_actual_pzero_receiver_on_a_single_unrounded_physical_local_bank_pays_its_whole_original_group_and_detects_every_true_sender_without_either_dimension_or_separate_rank_suppliers_dec28
      dim dp up mass sd fill fit lab w live
  refine ⟨z,?_⟩
  intro send recv K D
  let sendlab:Fin (m+1)↪Fin (B+1):=⟨fun i=>lab (.inl i),fun _ _ h=>Sum.inl.inj (lab.injective h)⟩
  have trueSender:D.rank=E ∧ finrank ℂ D.mulVecLin.ker=d-s:=
    RectangularH3.Gale.FullOriginalSeparateRowsDec28.u2_the_true_kernel_over_an_actual_before_marks_fullspark_sender_chart_has_the_unrounded_native_t_dimension_dec27 mass sd
      (show d≤B by omega) sendlab w live
  have fullR:finrank ℂ (span ℂ (Set.range (fun q:Fin m×Fin d=>recv q.1 q.2)))=m*d:=success.1
  have indR:LinearIndependent ℂ (fun q:Fin m×Fin d=>recv q.1 q.2):=
    linearIndependent_iff_card_eq_finrank_span.mpr (by simpa only [Fintype.card_prod,Fintype.card_fin] using fullR.symm)
  have sub(i:Fin (m+1)⊕Fin m):K i≤(nativeFreeFullWidthOwnerReadDec28 ord v free (lab i)).range:=by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    rcases i with a|b
    · exact inside _
    · exact Submodule.sum_mem _ (fun k _=>Submodule.smul_mem _ _ (inside _))
  have dims(i:Fin (m+1)⊕Fin m):finrank ℂ (K i)=d:=by
    apply Eq.trans (finrank_span_eq_card (R:=ℂ) (b:=Sum.elim send recv i) ?_) (Fintype.card_fin _)
    cases i with
    | inl a=>
      let inc:Fin B↪Fin (B+1)×Fin B:=⟨fun h=>(lab (.inl a),h),fun _ _ q=>congrArg Prod.snd q⟩
      have li:=live B (by omega) inc
      exact li.comp (Fin.castLEEmb (show d≤B by omega)) (Fin.castLEEmb (show d≤B by omega)).injective
    | inr b=>exact indR.comp (fun j=>(b,j)) (fun _ _ h=>congrArg Prod.snd h)
  let nums:(Fin (m+1)⊕Fin m)≃Fin ((m+1)+m):=finSumFinEquiv
  let lab':Fin ((m+1)+m)↪Fin (B+1):=nums.symm.toEmbedding.trans lab
  obtain ⟨raw,same,onto,cut⟩:=every_chosen_actual_free_native_plane_is_cut_by_one_original_anchor_array_and_all_the_same_free_columns_dec28
    dim ord v free lab' (fun i=>K (nums.symm i)) (fun i=>sub _) (fun i=>dims _)
  refine ⟨trueSender,sub,dims,fullR,success.2,raw,same,?_,?_⟩
  · intro i
    simpa only [lab',Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using onto (nums i)
  · intro i R
    simpa only [lab',Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using cut (nums i) R
end
end RectangularH3.Gale.Actual6110
