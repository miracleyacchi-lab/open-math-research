import Real688
import Max691
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

-- Paper724ActualTwoArmRelabelProfileAndMarkedWedgeOnTheSameFixedPeak1638.lean
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module MvPolynomial RectangularH3.SharedSpine
noncomputable section
/-- Same original Γ,F, fixed p and w, all retained rank profiles and an
arbitrary marks-only open (in particular true rank-two exclusion and
both basis conditions). The arbitrary original hit q is preserved. -/
theorem paper724_true_bidirectional_prefix_uniformity_and_marks_on_the_same_pw_peak1638
    {a b r h mu p w:ℕ}{O:Type}[Fintype O]
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) O mu p w)
    (cap:∀u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank≤mu)
    (marks:MvPolynomial (PaperPairOnly2135 a b r) ℂ)(nm:marks≠0)
    (q:MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ)
    (hq:paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q):
    ∃(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ),
      paperRawPairLayer1716 mu u F ∧ eval (Sum.elim u F) q≠0 ∧
      eval (u ∘ Sum.inl) marks≠0 ∧ paperRawSupportRank1716 u F=p ∧
      (∀i,paperRawOwnerRank1716 u F i=w) ∧
      ∀(j:Fin (h+1))(flip:Bool)(i k:Fin r)(s t:Fin j.val↪Fin r),(∀l,s l≠i)→(∀l,t l≠k)→
        ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip i s)).map (eval (Sum.elim u F))).rank=
        ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip k t)).map (eval (Sum.elim u F))).rank:=by
  classical
  let A:=paperRawKernelPoly1716 a b r O
  obtain ⟨v,B,layer,hp,hw⟩:=peak.witness
  obtain ⟨e,he,read⟩:=high_rank_guard_at_seed2135 (paperRawSupportProbe1716 a b r O) (Sum.elim v B)
  choose d hd each using fun i=>high_rank_guard_at_seed2135 (paperRawOwnerProbe1716 a b r O i) (Sum.elim v B)
  let g:=e*∏i,d i
  have non (u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ):
      eval (Sum.elim u F) g≠0 ↔ eval (Sum.elim u F) e≠0 ∧ ∀i,eval (Sum.elim u F) (d i)≠0:=by
    simp [g,Finset.prod_ne_zero_iff]
  have gHit:paperKernelHit1550 A mu g:=⟨v,B,layer.1,layer.2,(non v B).mpr ⟨he,hd⟩⟩
  let raw:=rename (Sum.inl:PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r O) marks
  have rawNZ:raw≠0:=fun bad=>nm ((rename_eq_zero_iff_of_injective marks Sum.inl_injective).mp bad)
  obtain ⟨d0,d0z,rank0⟩:=high_rank_guard_at_seed2135 A v
  have rawHit:paperKernelHit1550 A mu (rename Sum.inl raw):=
    high_raw_test_hit2135 A mu d0 (fun zz=>d0z (zz ▸ map_zero _))
      (fun u nz=>le_antisymm (cap u) (layer.1 ▸ rank0 u nz)) raw rawNZ
  have one:=paper_actual_kernel_test_product1550 A mu cap q g hq gHit
  have both:=paper_actual_kernel_test_product1550 A mu cap (q*g) (rename Sum.inl raw) one rawHit
  obtain ⟨u,F,l,pass,uniform⟩:=paper724_all_true_mixed_profiles_are_uniform_on_one_reachable_raw_layer1634
    (h:=h) cap _ both
  erw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at pass
  obtain ⟨qz,gz⟩:=pass.1
  obtain ⟨ez,dz⟩:=(non u F).mp gz
  have hp':paperRawSupportRank1716 u F=p:=le_antisymm (peak.capP u F l) (hp ▸ read _ ez)
  have hw'(i):paperRawOwnerRank1716 u F i=w:=
    le_antisymm (peak.capW u F l hp' i) ((hw i) ▸ each i _ (dz i))
  refine ⟨u,F,l,qz,?_,hp',hw',uniform⟩
  have rawhit := pass.2
  unfold raw at rawhit
  erw [eval_rename,eval_rename] at rawhit
  exact rawhit
end
end RectangularH3.PaperPencil

-- Paper724BothPhysicalProjectedRanksAtAnActualOwnerComeFromTheSameOriginalMixedMatrices1652.lean
namespace RectangularH3.PaperPencil
open LinearMap Module Submodule MvPolynomial
noncomputable section
/-- Translate the rank of a REAL mixed probe to the rank of the actual
selected marked arms in T/span(other original peers). Includes the
owner removal and the ambient change. Uniformity is read from the raw
probe on the same u,F, not imposed on the quotient itself. -/
theorem paper724_intrinsic_off_owner_ranks_are_uniform_on_the_same_raw_record1652
    {a b r h:ℕ}{O:Type}
    (u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)
    (o:Fin r)(flip:Bool)(T:Submodule ℂ (Fin r→ℂ))(A C:Fin r→T)
    (x:∀j,T.subtype (A j)=paper724WholeSourceArm1635 flip o j u F)
    (y:∀j,T.subtype (C j)=paper724WholeSourceArm1635 (!flip) o j u F)
    (ax:A o=0)
    (uniform:∀(j:Fin (h+1))(s t:Fin j.val↪Fin r),(∀i,s i≠o)→(∀i,t i≠o)→
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o s)).map (eval (Sum.elim u F))).rank=
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o t)).map (eval (Sum.elim u F))).rank):
    let I:={i:Fin r//i≠o}
    let AA:=fun z:I=>A z.val
    let CC:=fun z:I=>C z.val
    ∀j:ℕ,j≤h→∀s t:Fin j↪I,
      finrank ℂ (span ℂ (Set.range (((span ℂ (Set.range AA)).mkQ ∘ CC) ∘ s)))=
      finrank ℂ (span ℂ (Set.range (((span ℂ (Set.range AA)).mkQ ∘ CC) ∘ t))):=by
  classical
  intro I AA CC j bound s t
  let rm:I↪Fin r:=Function.Embedding.subtype _
  let W:=span ℂ (Set.range (fun l=>paper724WholeSourceArm1635 flip o l u F))
  have orig:span ℂ (Set.range AA)=W.submoduleOf T:=by
    change span ℂ (Set.range (fun l:{i:Fin r//i≠o}=>A l.val))=_
    rw [paper724_removing_the_actual_zero_owner_preserves_full_arm1639 A o ax,
      paper724_real_subspace_arm_span_is_the_ambient_physical_arm1649 T A]
    have mapEq:(T.subtype ∘ A)=(fun l=>paper724WholeSourceArm1635 flip o l u F):=funext x
    rw [mapEq]
  let rankAt(e:Fin j↪I):=finrank ℂ (span ℂ (Set.range (((span ℂ (Set.range AA)).mkQ ∘ CC) ∘ e)))
  have rd(e:Fin j↪I):
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o (e.trans rm))).map (eval (Sum.elim u F))).rank=
      finrank ℂ W+rankAt e:=by
    have rr:=paper724_projected_physical_peer_rank_reads_the_actual_mixed_probe1635 u F flip o (e.trans rm)
    let phys:Fin j→T:=CC ∘ e
    have eq:(T.subtype ∘ phys)=(fun l=>paper724WholeSourceArm1635 (!flip) o ((e.trans rm) l) u F):=funext (fun l=>y (e l).val)
    have move:=paper724_normalizing_to_one_real_two_arm_image_preserves_projected_ranks1639 T W phys
    change finrank ℂ (span ℂ (Set.range ((W.submoduleOf T).mkQ ∘ phys)))=
      finrank ℂ (span ℂ (Set.range (W.mkQ ∘ (T.subtype ∘ phys)))) at move
    rw [eq] at move
    change _=finrank ℂ W+finrank ℂ (span ℂ (Set.range (((span ℂ (Set.range AA)).mkQ ∘ CC) ∘ e)))
    rw [orig]
    change _=finrank ℂ W+finrank ℂ (span ℂ (Set.range ((W.submoduleOf T).mkQ ∘ phys)))
    rw [move];exact rr
  have e:=uniform ⟨j,by omega⟩ (s.trans rm) (t.trans rm) (fun i=>(s i).property) (fun i=>(t i).property)
  rw [rd,rd] at e
  exact Nat.add_left_cancel e
end
end RectangularH3.PaperPencil

-- Paper724TheLowArmCannotSwitchOrientationBetweenOwnersAtTheOriginalPeak1657.lean
namespace RectangularH3.PaperPencil
open Submodule Module Matrix MvPolynomial
noncomputable section
abbrev paper724WholeRank1657 {a b r:ℕ}{O:Type}
    (u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)(o:Fin r)(flip:Bool):ℕ:=
  finrank ℂ (span ℂ (Set.range (fun j=>paper724WholeSourceArm1635 flip o j u F)))

/-- Empty prefix in the real mixed profile is precisely the whole arm.
The projected empty family contributes zero even when the quotient is
nonzero. -/
theorem paper724_empty_peer_probe_is_the_full_physical_arm1657
    {a b r:ℕ}{O:Type}(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)
    (o:Fin r)(flip:Bool)(e:Fin 0↪Fin r):
    ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o e)).map (eval (Sum.elim u F))).rank=
    paper724WholeRank1657 u F o flip:=by
  let W:=span ℂ (Set.range (fun j=>paper724WholeSourceArm1635 flip o j u F))
  let y:=fun j:Fin 0=>paper724WholeSourceArm1635 (!flip) o (e j) u F
  have van:finrank ℂ (span ℂ (Set.range (W.mkQ ∘ y)))=0:=by
    have bound:=finrank_range_le_card (R:=ℂ) (W.mkQ ∘ y)
    simpa only [Fintype.card_fin,Nat.le_zero] using! bound
  have same:=paper724_projected_physical_peer_rank_reads_the_actual_mixed_probe1635 u F flip o e
  change _=paper724WholeRank1657 u F o flip+finrank ℂ (span ℂ (Set.range (W.mkQ ∘ y))) at same
  simpa only [van,Nat.add_zero] using same

/-- Thus the single orientation required by the one-sided tensor proof
holds for *every* owner whenever one original owner's arm is low. If
neither orientation is low, all owners satisfy the both-high hypothesis.
No false owner-preserving assumption about a diagonal peer. -/
theorem paper724_one_and_the_same_low_orientation_or_all_owners_genuinely_high1657
    {a b r h:ℕ}{O:Type}(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)
    (o:Fin r)
    (uniform:∀(j:Fin (h+1))(flip:Bool)(i k:Fin r)(s t:Fin j.val↪Fin r),
      (∀l,s l≠i)→(∀l,t l≠k)→
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip i s)).map (eval (Sum.elim u F))).rank=
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip k t)).map (eval (Sum.elim u F))).rank):
    (∀i:Fin r,paper724WholeRank1657 u F i false<h) ∨
    (∀i:Fin r,paper724WholeRank1657 u F i true<h) ∨ (∀(i:Fin r)(flip:Bool),h≤paper724WholeRank1657 u F i flip):=by
  let e:Fin 0↪Fin r:=⟨Fin.elim0,fun i=>Fin.elim0 i⟩
  have eq (i:Fin r)(flip:Bool):paper724WholeRank1657 u F i flip=paper724WholeRank1657 u F o flip:=by
    have z:=uniform ⟨0,by omega⟩ flip i o e e (fun j=>Fin.elim0 j) (fun j=>Fin.elim0 j)
    rw [paper724_empty_peer_probe_is_the_full_physical_arm1657 u F i flip e,
      paper724_empty_peer_probe_is_the_full_physical_arm1657 u F o flip e] at z
    exact z
  by_cases low:paper724WholeRank1657 u F o false<h
  · exact Or.inl (fun i=>by rw [eq i false];exact low)
  by_cases other:paper724WholeRank1657 u F o true<h
  · exact Or.inr (Or.inl (fun i=>by rw [eq i true];exact other))
  · right;right;intro i flip;rw [eq i flip];cases flip <;> omega
end
end RectangularH3.PaperPencil

-- Paper724OnePersistentMaximalMinorGuardForAnyLaterOriginalKernelLedger1726.lean
namespace RectangularH3.PaperPencil
open Module Matrix MvPolynomial
noncomputable section
/-- A single actual kernel test, not a new point chosen afterwards, makes
the tested physical matrices maximal at the very point returned by any
downstream record with its own flags, fibre and N. -/
theorem paper724_one_guard_for_the_shared_real_kernel_ledger1726
    {M N S I : Type} [Fintype M] [Fintype N] [Fintype I]
    {R C:I→Type} [∀i,Fintype (R i)] [∀i,Fintype (C i)]
    (A:Matrix M N (MvPolynomial S ℂ))(mu:ℕ)
    (cap:∀u:S→ℂ,(A.map (eval u)).rank≤mu)(seed:∃u:S→ℂ,(A.map (eval u)).rank=mu)
    (probe:∀i,Matrix (R i) (C i) (MvPolynomial (S⊕N) ℂ)):
    ∃q:MvPolynomial (S⊕N) ℂ,paperKernelHit1550 A mu q ∧
      ∀(u:S→ℂ)(F:N→ℂ),eval (Sum.elim u F) q≠0 →
        ∀(v:S→ℂ)(G:N→ℂ),(A.map (eval v)).rank=mu→(A.map (eval v))*ᵥG=0→
          ∀i,((probe i).map (eval (Sum.elim v G))).rank≤((probe i).map (eval (Sum.elim u F))).rank:=by
  classical
  obtain ⟨bd,upper,all⟩:=paper_kernel_all_probe_maxima_p60 A mu cap seed probe
  obtain ⟨seed0,r0⟩:=seed
  have h1:paperKernelHit1550 A mu 1:=⟨seed0,0,r0,Matrix.mulVec_zero _,by simp⟩
  obtain ⟨u0,F0,hr,hF,_,eq⟩:=all 1 h1
  choose d dh lower using fun i=>high_rank_guard_at_seed2135 (probe i) (Sum.elim u0 F0)
  let q:=∏i,d i
  have non (z:S⊕N→ℂ):eval z q≠0 ↔ ∀i,eval z (d i)≠0:=by simp [q,Finset.prod_ne_zero_iff]
  refine ⟨q,⟨u0,F0,hr,hF,(non _).mpr dh⟩,?_⟩
  intro u F hq v G rv kg i
  exact (upper v G rv kg i).trans ((eq i) ▸ lower i _ ((non _).mp hq i))
end
end RectangularH3.PaperPencil

-- Paper724OneSharedGuardAtAnyFlagMakesAllRealPrefixesAndPairedPhysicalMinorsUniform1727.lean
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
noncomputable section
/-- This is a genuine persistent cut on the Mueller kernel, usable at
whatever record is returned with its own decreasing flag. At the very same
u,F, ALL full/opposite-arm ranks agree along each orbit, and a single
successful 2h paired minor forces the physical paired rank for every
ordered owner and disjoint peer family. -/
theorem paper724_every_flag_point_on_one_mutual_guard_preserves_all_the_original_arm_orbits1727
    {a b r h mu:ℕ}{O:Type}[Fintype O]
    (cap:∀u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank≤mu)
    (seed:∃u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank=mu):
    ∃q:MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ,
      paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q ∧
      ∀(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ),
        paperRawPairLayer1716 mu u F→eval (Sum.elim u F) q≠0→
        (∀(j:Fin (h+1))(flip:Bool)(i k:Fin r)(s t:Fin j.val↪Fin r),(∀l,s l≠i)→(∀l,t l≠k)→
          ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip i s)).map (eval (Sum.elim u F))).rank=
          ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip k t)).map (eval (Sum.elim u F))).rank) ∧
        (∀(i k:Fin r)(s t:Fin h↪Fin r),(∀l,s l≠i)→(∀l,t l≠k)→
          ((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(s j,i)) (fun j:Fin h=>(i,s j)))).map (eval (Sum.elim u F))).rank=
          ((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(t j,k)) (fun j:Fin h=>(k,t j)))).map (eval (Sum.elim u F))).rank):=by
  classical
  let Idx:=Σj:Fin (h+1),Bool×{v:Fin r×(Fin j.val↪Fin r)//∀l,v.2 l≠v.1}
  let J(d:Idx):=Fin r⊕Fin d.1.val
  let xy(d:Idx):J d→Fin r×Fin r:=paper724trueMixedArmTags1633 d.2.1 d.2.2.val.1 d.2.2.val.2
  let Probe(d:Idx):Matrix (J d) (Fin r) (MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ):=
    high_mixed_cell_probe2227 (xy d)
  let mk (j:Fin (h+1))(flip:Bool)(i:Fin r)(s:Fin j.val↪Fin r)(ne:∀l,s l≠i):Idx:=⟨j,flip,⟨(i,s),ne⟩⟩
  let A:=paperRawKernelPoly1716 a b r O
  obtain ⟨q0,hit0,first⟩:=paper724_one_guard_for_the_shared_real_kernel_ledger1726 A mu cap seed Probe
  let I:={v:Fin r×(Fin h↪Fin r)//∀j,v.2 j≠v.1}
  let xy2(i:Fin r)(s:Fin h→Fin r):Fin h⊕Fin h→Fin r×Fin r:=Sum.elim (fun j=>(s j,i)) (fun j=>(i,s j))
  let P(v:I):Matrix (Fin h⊕Fin h) (Fin r) (MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ):=
    high_mixed_cell_probe2227 (xy2 v.val.1 v.val.2)
  obtain ⟨q1,hit1,second⟩:=paper724_one_guard_for_the_shared_real_kernel_ledger1726 A mu cap seed P
  refine ⟨q0*q1,paper_actual_kernel_test_product1550 A mu cap q0 q1 hit0 hit1,?_⟩
  intro u F layer pass
  erw [map_mul,mul_ne_zero_iff] at pass
  constructor
  · intro j flip i k s t ns nt
    have less(i k:Fin r)(s t:Fin j.val↪Fin r)(ns:∀l,s l≠i)(nt:∀l,t l≠k):
        ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip k t)).map (eval (Sum.elim u F))).rank≤
        ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip i s)).map (eval (Sum.elim u F))).rank:=by
      obtain ⟨p,pi,ps⟩:=paper724_same_permutation_for_owner_and_all_original_off_owner_peers1633 i k s t ns nt
      have orbit:=paper724_original_two_mixed_arm_probes_follow_one_full_permutation1633 flip i s u F p
      rw [pi,ps] at orbit
      have perm:=paperRawPairKernelPerm1716 u F p
      dsimp only at perm
      refine orbit.ge.trans ?_
      exact (first u F pass.1 (u ∘ paperRawPairPerm1716 p) (F ∘ paperRawFPerm1716 p) (perm.1.trans layer.1) (perm.2.1 layer.2)
        (mk j flip i s ns))
    exact le_antisymm (less k i t s nt ns) (less i k s t ns nt)
  · intro i k s t ns nt
    have less(i k:Fin r)(s t:Fin h↪Fin r)(ns:∀l,s l≠i)(nt:∀l,t l≠k):
        ((high_mixed_cell_probe2227 (xy2 k t)).map (eval (Sum.elim u F))).rank≤
        ((high_mixed_cell_probe2227 (xy2 i s)).map (eval (Sum.elim u F))).rank:=by
      obtain ⟨p,pi,ps⟩:=paper724_same_permutation_for_owner_and_all_original_off_owner_peers1633 i k s t ns nt
      let M:=(high_mixed_cell_probe2227 (xy2 k t)).map (eval (Sum.elim u F))
      have permxy:(fun z:Fin h⊕Fin h=>(p (xy2 i s z).1,p (xy2 i s z).2))=xy2 k t:=by
        funext z;rcases z with j|j
        · exact Prod.ext (congrFun ps j) pi
        · exact Prod.ext pi (congrFun ps j)
      have flipEq:=high_mixed_cell_perm2227 (xy2 i s) u F p
      rw [permxy] at flipEq
      change _=M.submatrix id p at flipEq
      have eq:((high_mixed_cell_probe2227 (xy2 i s)).map
          (eval (Sum.elim (u ∘ paperRawPairPerm1716 p) (F ∘ paperRawFPerm1716 p)))).rank=M.rank:=
        (congrArg Matrix.rank flipEq).trans (Matrix.rank_submatrix M (Equiv.refl _) p)
      have perm:=paperRawPairKernelPerm1716 u F p
      dsimp only at perm
      refine eq.ge.trans ?_
      exact second u F pass.2 (u ∘ paperRawPairPerm1716 p) (F ∘ paperRawFPerm1716 p)
        (perm.1.trans layer.1) (perm.2.1 layer.2) ⟨(i,s),ns⟩
    exact le_antisymm (less k i t s nt ns) (less i k s t ns nt)
end
end RectangularH3.PaperPencil

-- Paper724OneRealMixedMinorOnAnOriginalKernelRetainsEveryLaterTestAtThatSamePeak1703.lean
namespace RectangularH3.PaperPencil
open Module MvPolynomial Matrix RectangularH3.SharedSpine
noncomputable section
/-- Propagate the ONE actual mixed minor from the both-high construction,
without a separate assertion of the original 2h-column independence.
The target is the marked, fully aliased roster used directly by (50);
each relabelling is a genuine common permutation of both axes. -/
theorem paper724_one_paired_minor_source_supplies_every_q_of_the_actual_marked_roster1703
    {a b r h mu p w:ℕ}{O K:Type}[Fintype O][Fintype K]
    (hr:0<r)(peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) O mu p w)
    (cap:∀u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank≤mu)
    (v:PaperRawPairVars1716 a b r O→ℂ)(G:PaperRawFVars1716 a b r→ℂ)(layer:paperRawPairLayer1716 mu v G)
    (o:Fin r)(e:Fin h↪Fin r)(ne:∀j,e j≠o)
    (rank:((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(e j,o)) (fun j:Fin h=>(o,e j)))).map
             (eval (Sum.elim v G))).rank=2*h)
    (mark:K↪Fin r)(peer:K→Fin h↪K)(outside:∀i j,peer i j≠i)
    (q:MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ)
    (hit:paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q):
    ∃u F,paperRawPairLayer1716 mu u F ∧
      (paperRawSupportRank1716 u F=p ∧ (∀i,paperRawOwnerRank1716 u F i=w) ∧
        ∀i:K,2*h≤((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(mark (peer i j),mark i))
          (fun j:Fin h=>(mark i,mark (peer i j))))).map (eval (Sum.elim u F))).rank) ∧
      eval (Sum.elim u F) q≠0:=by
  classical
  let labels(i:K):Fin h⊕Fin h→Fin r×Fin r:=Sum.elim (fun j=>(mark (peer i j),mark i))
                                                       (fun j=>(mark i,mark (peer i j)))
  let src:Fin h⊕Fin h→Fin r×Fin r:=Sum.elim (fun j=>(e j,o)) (fun j=>(o,e j))
  obtain ⟨p',w',u,F,l,qz,p0,wi,tests,capP,capW⟩:=high_original_joint_mixed_tests2227
    (fun _:K=>Fin h⊕Fin h) labels (fun _=>2*h) mu hr cap q hit (by
      intro i
      let s:Fin h↪Fin r:=(peer i).trans mark
      have ex:∀j,s j≠mark i:=fun j eq=>outside i j (mark.injective eq)
      obtain ⟨g,atO,atP⟩:=paper724_same_permutation_for_owner_and_all_original_off_owner_peers1633 (mark i) o s e ex ne
      have ee:(fun z:Fin h⊕Fin h=>(g (labels i z).1,g (labels i z).2))=src:=by
        funext z;rcases z with j|j
        · exact Prod.ext (congrFun atP j) atO
        · exact Prod.ext atO (congrFun atP j)
      refine ⟨v,G,g,layer,?_⟩
      rw [ee];exact rank)
  have canonical:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) O mu p' w':=⟨⟨u,F,l,p0,wi⟩,capP,capW⟩
  obtain ⟨rfl,rfl⟩:=high_unique_pw_peak2227 hr canonical peak
  exact ⟨u,F,l,⟨p0,wi,tests⟩,qz⟩
end
end RectangularH3.PaperPencil
