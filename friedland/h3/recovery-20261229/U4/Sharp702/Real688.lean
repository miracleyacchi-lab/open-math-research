import Actual683
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 2800
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

-- Paper724BothOriginalMixedProfilesRespectTheTrueRowAndColumnPermutations1633.lean
namespace RectangularH3.PaperPencil
open MvPolynomial Matrix
noncomputable section
/-- false: ALL sources of AX plus chosen CY. true: ALL sources of CY
plus chosen AX. Both use EXACTLY the same off-owner label selection. -/
def paper724trueMixedArmTags1633 {r j:ℕ}(flip:Bool)(owner:Fin r)(s:Fin j→Fin r):
    Fin r⊕Fin j→Fin r×Fin r:=fun v=>
  let z:Fin r×Fin r:=Sum.elim (fun l=>(l,owner)) (fun l=>(owner,s l)) v
  if flip then z.swap else z

/-- Transport both the r full-arm rows and the r original support columns
through the same label permutation. Reindexing only the selected rows
would be wrong for a probe containing the entire opposite arm. -/
theorem paper724_original_two_mixed_arm_probes_follow_one_full_permutation1633
    {a b r j:ℕ}{O:Type}[Fintype O](flip:Bool)(owner:Fin r)(s:Fin j→Fin r)
    (u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)(p:Equiv.Perm (Fin r)):
    ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip owner s)).map
      (eval (Sum.elim (u ∘ paperRawPairPerm1716 p) (F ∘ paperRawFPerm1716 p)))).rank=
    ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip (p owner) (p ∘ s))).map
      (eval (Sum.elim u F))).rank:=by
  let A:=paper724trueMixedArmTags1633 flip owner s
  let B:=paper724trueMixedArmTags1633 flip (p owner) (p ∘ s)
  let row:=Equiv.sumCongr p (Equiv.refl (Fin j))
  have perm:(fun v=>(p (A v).1,p (A v).2))= B ∘ row:=by
    funext v
    cases flip <;> rcases v with v|v <;> rfl
  let M:=(high_mixed_cell_probe2227 B).map (eval (Sum.elim u F))
  have eq:=high_mixed_cell_perm2227 A u F p
  rw [perm] at eq
  refine (congrArg Matrix.rank eq).trans ?_
  refine Eq.trans ?_ (Matrix.rank_submatrix M row p)
  apply congrArg Matrix.rank
  unfold M
  rw [high_mixed_cell_read2227,high_mixed_cell_read2227]
  ext i l
  simp only [Matrix.submatrix_apply,Function.comp_apply,id_eq,Matrix.of_apply]
/-- On any pair of families of genuine off-owner labels, there is a
single p sending the two owners AND all corresponding labels. -/
theorem paper724_same_permutation_for_owner_and_all_original_off_owner_peers1633
    {r j:ℕ}(i k:Fin r)(s t:Fin j↪Fin r)(ns:∀l,s l≠i)(nt:∀l,t l≠k):
    ∃p:Equiv.Perm (Fin r),p i=k ∧ p ∘ s=t:=by
  let extend (a:Fin r)(e:Fin j↪Fin r)(ne:∀l,e l≠a):Fin (j+1)↪Fin r:=
    ⟨Fin.cons a e,Fin.cons_injective_of_injective (by rintro ⟨v,eq⟩;exact ne v eq) e.injective⟩
  obtain ⟨p,eq⟩:=paper_ordered_subset_transitive_p60 (extend i s ns) (extend k t nt)
  refine ⟨p,congrFun eq 0,?_⟩
  funext l
  simpa only [Function.comp_apply,extend,Function.Embedding.coeFn_mk,Fin.cons_succ] using congrFun eq l.succ
end
end RectangularH3.PaperPencil

-- Paper724GenuineBidirectionalAllPrefixRankSymmetryFromOneRawKernelOpen1634.lean
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
noncomputable section
/-- The symmetry needed for both-high 7.24 is PROVED on one original
mu-kernel open. All prefix lengths, both arm choices, all original owners
and all lists avoiding their owner are compared at that same u,F.
No fictitious symmetry involving the vanishing self-label is asserted. -/
theorem paper724_all_true_mixed_profiles_are_uniform_on_one_reachable_raw_layer1634
    {a b r h mu:ℕ}{O:Type}[Fintype O]
    (cap:∀u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank≤mu)
    (q:MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ)
    (hit:paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q):
    ∃(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ),
      paperRawPairLayer1716 mu u F ∧ eval (Sum.elim u F) q≠0 ∧
      ∀(j:Fin (h+1))(flip:Bool)(i k:Fin r)(s t:Fin j.val↪Fin r),(∀l,s l≠i)→(∀l,t l≠k)→
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip i s)).map (eval (Sum.elim u F))).rank=
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip k t)).map (eval (Sum.elim u F))).rank:=by
  classical
  let Idx:=Σj:Fin (h+1),Bool×{v:Fin r×(Fin j.val↪Fin r)//∀l,v.2 l≠v.1}
  let J(d:Idx):=Fin r⊕Fin d.1.val
  let xy(d:Idx):J d→Fin r×Fin r:=paper724trueMixedArmTags1633 d.2.1 d.2.2.val.1 d.2.2.val.2
  let Probe(d:Idx):Matrix (J d) (Fin r) (MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ):=
    high_mixed_cell_probe2227 (xy d)
  let mk (j:Fin (h+1))(flip:Bool)(i:Fin r)(s:Fin j.val↪Fin r)(ne:∀l,s l≠i):Idx:=⟨j,flip,⟨(i,s),ne⟩⟩
  obtain ⟨z,G,hz,_⟩:=(id hit)
  obtain ⟨bd,upper,all⟩:=paper_kernel_all_probe_maxima_p60 (paperRawKernelPoly1716 a b r O) mu cap ⟨z,hz⟩ Probe
  obtain ⟨u,F,hu,hF,hq,hs⟩:=all q hit
  refine ⟨u,F,⟨hu,hF⟩,hq,?_⟩
  intro j flip i k s t ns nt
  have less(i k:Fin r)(s t:Fin j.val↪Fin r)(ns:∀l,s l≠i)(nt:∀l,t l≠k):
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip k t)).map (eval (Sum.elim u F))).rank≤
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip i s)).map (eval (Sum.elim u F))).rank:=by
    obtain ⟨p,pi,ps⟩:=paper724_same_permutation_for_owner_and_all_original_off_owner_peers1633 i k s t ns nt
    have orbit:=paper724_original_two_mixed_arm_probes_follow_one_full_permutation1633 flip i s u F p
    rw [pi,ps] at orbit
    have perm:=paperRawPairKernelPerm1716 u F p
    dsimp only at perm
    refine orbit.ge.trans ?_
    exact (upper (u ∘ paperRawPairPerm1716 p) (F ∘ paperRawFPerm1716 p) (perm.1.trans hu) (perm.2.1 hF)
      (mk j flip i s ns)).trans_eq (hs (mk j flip i s ns)).symm
  exact le_antisymm (less k i t s nt ns) (less i k s t ns nt)
end
end RectangularH3.PaperPencil

-- Paper724ExactProjectedPeerRankByTheOriginalWholeOppositeArm1635.lean
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial LinearMap Submodule Module
noncomputable section
/-- Exact cost of eliminating the FULL opposite physical arm, even when
the selected u peers are saturated in its quotient. -/
theorem paper724_rank_of_two_original_arm_families_after_full_arm_quotient1635
    {A B V:Type}[AddCommGroup V][Module ℂ V][Module.Finite ℂ V]
    (x:A→V)(y:B→V):
    let W:=span ℂ (Set.range x)
    finrank ℂ (span ℂ (Set.range (Sum.elim x y)))=
      finrank ℂ W+finrank ℂ (span ℂ (Set.range (W.mkQ ∘ y))):=by
  classical
  intro W
  have union:Set.range (Sum.elim x y)=Set.range x ∪ Set.range y:=by
    ext t
    constructor
    · rintro ⟨i|i,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
  let S:=W⊔span ℂ (Set.range y)
  let g:=W.mkQ.comp S.subtype
  have ke:ker g=W.submoduleOf S:=by
    ext a
    change W.mkQ a.val=0 ↔ a.val∈W
    exact Submodule.Quotient.mk_eq_zero W
  have ww:W.map W.mkQ=⊥:=by
    apply le_antisymm _ bot_le
    rintro _ ⟨v,hv,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero W).mpr hv
  have ra:range g=span ℂ (Set.range (W.mkQ ∘ y)):=by
    change range (W.mkQ.comp S.subtype)=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
    change (W⊔span ℂ (Set.range y)).map W.mkQ=_
    rw [Submodule.map_sup,ww,bot_sup_eq,Submodule.map_span,←Set.range_comp]
  have d:=g.finrank_range_add_finrank_ker
  rw [ra,ke,(Submodule.submoduleOfEquivOfLe (show W≤S from le_sup_left)).finrank_eq] at d
  rw [union,span_union]
  change finrank ℂ S=_
  omega

/-- Rows are read from both original axes with the same F. The self pair
is kept in the FULL arm and is never inserted as an extra peer. -/
def paper724WholeSourceArm1635 {a b r:ℕ}{O:Type}(flip:Bool)(i k:Fin r)
    (u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)(l:Fin r):ℂ:=
  let xy:=if flip then (i,k) else (k,i)
  ∑t:Fin a×Fin b,paperRawX1716 u xy.1 t.1*paperRawY1716 u xy.2 t.2*F (l,t)

/-- Uniformity of a genuine maximal mixed rank at *the same* u,F implies
uniformity of true projected peer ranks. No genericity of a moving or
independently chosen quotient is assumed. -/
theorem paper724_projected_physical_peer_rank_reads_the_actual_mixed_probe1635
    {a b r j:ℕ}{O:Type}(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)
    (flip:Bool)(i:Fin r)(s:Fin j→Fin r):
    let x:=fun l=>paper724WholeSourceArm1635 flip i l u F
    let y:=fun l=>paper724WholeSourceArm1635 (!flip) i (s l) u F
    let W:=span ℂ (Set.range x)
    ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip i s)).map (eval (Sum.elim u F))).rank=
      finrank ℂ W+finrank ℂ (span ℂ (Set.range (W.mkQ ∘ y))):=by
  intro x y W
  rw [high_mixed_cell_read2227,Matrix.rank_eq_finrank_span_row]
  have rows:(Matrix.of (fun v l=>∑t:Fin a×Fin b,
    paperRawX1716 u (paper724trueMixedArmTags1633 flip i s v).1 t.1*
    paperRawY1716 u (paper724trueMixedArmTags1633 flip i s v).2 t.2*F (l,t))).row=Sum.elim x y:=by
    funext v l
    cases flip <;> rcases v with k|k <;> rfl
  rw [rows]
  exact paper724_rank_of_two_original_arm_families_after_full_arm_quotient1635 x y
end
end RectangularH3.PaperPencil
