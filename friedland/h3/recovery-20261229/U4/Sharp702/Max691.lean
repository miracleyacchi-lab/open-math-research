import Actual683
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

-- Paper724BothPhysicalDirectionsAreRowsOfTheOriginalMixedKernelProbe1628.lean
namespace RectangularH3.PaperPencil
open Module LinearMap Matrix MvPolynomial
noncomputable section
/-- Coordinate tangent functions in the EXACT ORIGINAL support columns,
without choosing another quotient or replacing F for the other owner. -/
def paper724sourceX1628 {a b r:ℕ}{O:Type}(u:PaperRawPairVars1716 a b r O→ℂ)
    (F:PaperRawFVars1716 a b r→ℂ)(i:Fin r)(x:Fin a)(l:Fin r):ℂ:=
  ∑y:Fin b,paperRawY1716 u i y*F (l,(x,y))
def paper724sourceY1628 {a b r:ℕ}{O:Type}(u:PaperRawPairVars1716 a b r O→ℂ)
    (F:PaperRawFVars1716 a b r→ℂ)(i:Fin r)(y:Fin b)(l:Fin r):ℂ:=
  ∑x:Fin a,paperRawX1716 u i x*F (l,(x,y))
def paper724originalPairedVectors1628 {a b r:ℕ}{O:Type}
    (u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)(i j:Fin r):
    Fin 2→Fin r→ℂ:=
    ![∑x:Fin a,paperRawX1716 u j x • paper724sourceX1628 u F i x,
      ∑y:Fin b,paperRawY1716 u j y • paper724sourceY1628 u F i y]

/-- From the 2h independent ORIGINAL pairs, directly produces the exact
rank of the two physical ordered ((peer,owner),(owner,peer)) blocks used
by the full aliased Joint Block, not the one-sided rank condition.
Works for every actual u,F regardless of their later peak constraints. -/
theorem paper724_raw_rank_equals_two_h_on_the_same_original_label_pairs1628
    {a b r h:ℕ}{O:Type}(u:PaperRawPairVars1716 a b r O→ℂ)
    (F:PaperRawFVars1716 a b r→ℂ)(i:Fin r)(e:Fin h↪Fin r)
    (ind:LinearIndependent ℂ (fun v:Fin h×Fin 2=>paper724originalPairedVectors1628 u F i (e v.1) v.2)):
    ((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(e j,i)) (fun j:Fin h=>(i,e j)))).map
      (eval (Sum.elim u F))).rank=2*h:=by
  classical
  let labels:Fin h⊕Fin h→Fin h×Fin 2:=Sum.elim (fun j=>(j,0)) (fun j=>(j,1))
  have inj:Function.Injective labels:=by
    rintro (x|x) (y|y) eq <;> simp [labels] at eq ⊢ <;> assumption
  let xy:Fin h⊕Fin h→Fin r×Fin r:=Sum.elim (fun j=>(e j,i)) (fun j=>(i,e j))
  let B:=(high_mixed_cell_probe2227 xy).map (eval (Sum.elim u F))
  have row(ej:Fin h⊕Fin h):B.row ej=paper724originalPairedVectors1628 u F i (e (labels ej).1) (labels ej).2:=by
    funext l
    rw [show B=_ from high_mixed_cell_read2227 xy u F]
    rcases ej with j|j
    · simp only [Matrix.row,Matrix.of_apply,xy,Sum.elim_inl,labels,paper724originalPairedVectors1628,
        Matrix.cons_val_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,paper724sourceX1628,
        Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
    · simp only [Matrix.row,Matrix.of_apply,xy,Sum.elim_inr,labels,paper724originalPairedVectors1628,
        Matrix.cons_val_one,Matrix.cons_val_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,paper724sourceY1628,
        Fintype.sum_prod_type,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro y _
      apply Finset.sum_congr rfl;intro x _
      ring
  have li:LinearIndependent ℂ B.row:=by
    have eq:B.row=(fun v:Fin h×Fin 2=>paper724originalPairedVectors1628 u F i (e v.1) v.2) ∘ labels:=funext row
    rw [eq]
    exact ind.comp labels inj
  change B.rank=2*h
  rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card li,Fintype.card_sum,Fintype.card_fin,two_mul]
end
end RectangularH3.PaperPencil

-- Paper724OneTrueIndependentPeerFamilyAllOwnersOnTheSameOriginalPeak1632.lean
namespace RectangularH3.PaperPencil
open Module Matrix MvPolynomial RectangularH3.SharedSpine
noncomputable section
/-- V24 symmetry from ONE complete physical owner+peer selection at a
single top-kernel raw point. Transport all original ((u_i,v_j),(u_j,v_i))
rows by a single source-label permutation and then use the genuine
mu-kernel rank test; the desired test q, p₀ and w are retained. -/
theorem paper724_one_physical_greedy_family_supplies_the_whole_original_mixed_open1632
    {a b r h mu p₀ w:ℕ}{O:Type}[Fintype O]
    (hr:0<r)(peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) O mu p₀ w)
    (cap:∀u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank≤mu)
    (v:PaperRawPairVars1716 a b r O→ℂ)(G:PaperRawFVars1716 a b r→ℂ)
    (layer:paperRawPairLayer1716 mu v G)(o:Fin r)(p:Fin h↪Fin r)(ne:∀j,p j≠o)
    (ind:LinearIndependent ℂ (fun t:Fin h×Fin 2=>paper724originalPairedVectors1628 v G o (p t.1) t.2))
    (q:MvPolynomial (PaperRawPairVars1716 a b r O ⊕ PaperRawFVars1716 a b r) ℂ)
    (hq:paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q):
    ∃(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ),
      paperRawPairLayer1716 mu u F ∧ eval (Sum.elim u F) q≠0 ∧
      paperRawSupportRank1716 u F=p₀ ∧ (∀i,paperRawOwnerRank1716 u F i=w) ∧
      ∀(i:Fin r)(e:Fin h↪Fin r),(∀j,e j≠i)→
        2*h≤((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(e j,i)) (fun j:Fin h=>(i,e j)))).map
          (eval (Sum.elim u F))).rank:=by
  classical
  let I:={z:Fin r×(Fin h↪Fin r)//∀j,z.2 j≠z.1}
  let m:I→Fin r:=fun z=>z.val.1
  let s:I→Fin h↪Fin r:=fun z=>z.val.2
  let xy(i:I):Fin h⊕Fin h→Fin r×Fin r:=Sum.elim (fun j=>(s i j,m i)) (fun j=>(m i,s i j))
  let src:Fin h⊕Fin h→Fin r×Fin r:=Sum.elim (fun j=>(p j,o)) (fun j=>(o,p j))
  have source:((high_mixed_cell_probe2227 src).map (eval (Sum.elim v G))).rank=2*h:=
    paper724_raw_rank_equals_two_h_on_the_same_original_label_pairs1628 v G o p ind
  let wrap(i:Fin r)(e:Fin h↪Fin r)(other:∀j,e j≠i):Fin (h+1)↪Fin r:=
    ⟨Fin.cons i e,Fin.cons_injective_of_injective (by rintro ⟨j,eq⟩;exact other j eq) e.injective⟩
  obtain ⟨p',w',u,F,hl,hh,hP,hW,gains,pmax,wmax⟩:=high_original_joint_mixed_tests2227
    (fun _:I=>Fin h⊕Fin h) xy (fun _=>2*h) mu hr cap q hq (by
      intro i
      obtain ⟨perm,hperm⟩:=paper_ordered_subset_transitive_p60 (wrap (m i) (s i) i.property) (wrap o p ne)
      have atOwner:perm (m i)=o:=congrFun hperm 0
      have atPeer(j:Fin h):perm (s i j)=p j:=by
        simpa only [Function.comp_apply,wrap,Function.Embedding.coeFn_mk,Fin.cons_succ] using congrFun hperm j.succ
      have eq:(fun z:Fin h⊕Fin h=>(perm (xy i z).1,perm (xy i z).2))=src:=by
        funext z;rcases z with z|z <;> simp only [xy,src,Sum.elim_inl,Sum.elim_inr,atOwner,atPeer]
      refine ⟨v,G,perm,layer,?_⟩
      rw [eq];exact source)
  have own:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) O mu p' w':=⟨⟨u,F,hl,hP,hW⟩,pmax,wmax⟩
  obtain ⟨rfl,rfl⟩:=high_unique_pw_peak2227 hr own peak
  exact ⟨u,F,hl,hh,hP,hW,fun i e outside=>gains ⟨(i,e),outside⟩⟩
end
end RectangularH3.PaperPencil

-- Paper724NormalizedOriginalTwoArmImageAndRemovedDiagonalPreserveEveryProjectedRank1639.lean
namespace RectangularH3.PaperPencil
open Module LinearMap Submodule
noncomputable section
/-- The true owner itself is not an additional peer. One can delete it
from the full arm exactly because its own contraction vanishes. -/
theorem paper724_removing_the_actual_zero_owner_preserves_full_arm1639
    {I V:Type}[AddCommGroup V][Module ℂ V](f:I→V)(o:I)(self:f o=0):
    span ℂ (Set.range (fun j:{j:I//j≠o}=>f j.val))=span ℂ (Set.range f):=by
  apply le_antisymm
  · apply span_mono;rintro _ ⟨j,rfl⟩;exact ⟨j.val,rfl⟩
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases e:j=o
    · rw [e,self];exact (span ℂ _).zero_mem
    · exact subset_span ⟨⟨j,e⟩,rfl⟩

/-- Changing the ambient space from the original support column space to
the actual w-dimensional two-arm image. T/U injects canonically into
V/W, preserving the rank of *every* projected labelled peer family.
This prevents silently identifying unrelated quotient coordinates. -/
theorem paper724_normalizing_to_one_real_two_arm_image_preserves_projected_ranks1639
    {I V:Type}[AddCommGroup V][Module ℂ V][Module.Finite ℂ V]
    (T W:Submodule ℂ V)(s:I→T):
    let U:=W.submoduleOf T
    finrank ℂ (span ℂ (Set.range (U.mkQ ∘ s)))=
    finrank ℂ (span ℂ (Set.range (W.mkQ ∘ (T.subtype ∘ s)))):=by
  classical
  intro U
  let q:(T⧸U)→ₗ[ℂ](V⧸W):=U.mapQ W T.subtype le_rfl
  have inj:Function.Injective q:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro a ha
    obtain ⟨b,rfl⟩:=U.mkQ_surjective a
    change U.mkQ b=0
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    exact (Submodule.Quotient.mk_eq_zero W).mp (show W.mkQ b.val=0 from ha)
  let P:=span ℂ (Set.range (U.mkQ ∘ s))
  have tr:P.map q=span ℂ (Set.range (W.mkQ ∘ (T.subtype ∘ s))):=by
    change (span ℂ (Set.range (U.mkQ ∘ s))).map q=_
    rw [Submodule.map_span,←Set.range_comp]
    rfl
  exact (Submodule.equivMapOfInjective q inj P).finrank_eq.trans (congrArg (fun Z:Submodule ℂ (V⧸W)=>finrank ℂ Z) tr)
end
end RectangularH3.PaperPencil

-- Paper724SourceCoordinateBasisAndEveryOffOwnerMarkSpanTheSamePhysicalArm1649.lean
namespace RectangularH3.PaperPencil
open LinearMap Module Submodule
noncomputable section
/-- The rank-two guard is polynomial only in the original marked coordinates.
This coordinate identity applies to the actual source map, also after
restricting its codomain to the two-arm space chosen after the marked point. -/
theorem paper724_the_original_contraction_is_the_true_mark_combination1649
    {I V:Type}[Fintype I][DecidableEq I][AddCommGroup V][Module ℂ V]
    (A:(I→ℂ)→ₗ[ℂ]V)(v:I→ℂ):
    ∑i,v i • A (Pi.single i 1)=A v:=by
  classical
  have e:(∑i,v i • (Pi.single i 1:I→ℂ))=v:=by
    ext j;simp [Pi.single_apply]
  calc
    _=A (∑i,v i • (Pi.single i 1:I→ℂ)):=by simp only [map_sum,map_smul]
    _=A v:=congrArg A e

/-- The whole original coordinate basis and all off-owner marks have the
same span in the *actual* chosen arm; removing its zero diagonal adds
no rank assumption. Both equalities are used in the greedy wedge test. -/
theorem paper724_basis_and_off_owner_marks_span_the_true_unchanged_arm1649
    {I J V:Type}[Fintype I][DecidableEq I][AddCommGroup V][Module ℂ V]
    (A:(I→ℂ)→ₗ[ℂ]V)(x:J→I→ℂ)(o:J)(ann:A (x o)=0)
    (sp:span ℂ (Set.range x)=⊤):
    span ℂ (Set.range (fun j:{j:J//j≠o}=>A (x j.val)))=range A ∧
    span ℂ (Set.range (fun i:I=>A (Pi.single i 1)))=range A:=by
  constructor
  · rw [paper724_removing_the_actual_zero_owner_preserves_full_arm1639
      (fun j=>A (x j)) o ann]
    have eq:((span ℂ (Set.range x)).map A)=range A:=by rw [sp,Submodule.map_top]
    rw [Submodule.map_span,←Set.range_comp] at eq;exact eq
  · apply le_antisymm
    · apply span_le.mpr;rintro _ ⟨i,rfl⟩;exact ⟨_,rfl⟩
    · rintro _ ⟨v,rfl⟩
      rw [←paper724_the_original_contraction_is_the_true_mark_combination1649 A v]
      exact (span ℂ _).sum_mem fun i _=>(span ℂ _).smul_mem (v i) (subset_span ⟨i,rfl⟩)

/-- Exact span/rank equality on an afterwards-selected true subspace
T. It never promotes an independently sampled gauge to an original mark. -/
theorem paper724_real_subspace_arm_span_is_the_ambient_physical_arm1649
    {I V:Type}[AddCommGroup V][Module ℂ V](T:Submodule ℂ V)(f:I→T):
    span ℂ (Set.range f)=(span ℂ (Set.range (T.subtype ∘ f))).submoduleOf T:=by
  apply Submodule.map_injective_of_injective T.subtype_injective
  have h:span ℂ (Set.range (T.subtype ∘ f))≤T:=by
    apply span_le.mpr;rintro _ ⟨i,rfl⟩;exact (f i).property
  rw [Submodule.map_span,←Set.range_comp]
  change _=Submodule.map T.subtype (Submodule.comap T.subtype _)
  rw [Submodule.map_comap_subtype,inf_eq_right.mpr h]
end
end RectangularH3.PaperPencil
