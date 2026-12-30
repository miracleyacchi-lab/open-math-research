import FBV4LocalOriginalTemplateV3_2039
import FBV4GlobalPolynomialsV4_2039
import Mathlib.Logic.Equiv.Fin.Basic

/- Pair-specific genuine relabeling of the same six marked A rows.
   Source A0 when marked; distinct marked receiver A1; same marked
   receiver A0.  Tail rows are unchanged.  This is coordinate arithmetic
   only, not a rank or tensor calculation. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

def v4BlockMark (c:Fin 3) (i:V4BlockIndex c):Option (Fin 6):=
  if h:i.val<6 then some ⟨i.val,h⟩ else none

def v4SourcePerm (c:Fin 3) (i:V4BlockIndex c):Fin 6≃Fin 6:=
  match v4BlockMark c i with
  | none=>Equiv.refl _
  | some s=>Equiv.swap 0 s

def v4PairMarkPerm (c:Fin 3) (i j:V4BlockIndex c):Fin 6≃Fin 6:=
  let q:=v4SourcePerm c i
  if i=j then q else
  match v4BlockMark c j with
  | none=>q
  | some r=>(Equiv.swap 1 (q.symm r)).trans q

-- Exact finite shape factors only; these statements do not use the
-- actual local certificate data or any rank evaluation.
theorem v4pair_a_eq (c:Fin 3) (i j:V4BlockIndex c):
    v4la (v4pairDispatch c i j)=v4a c:=by
  exact congrArg V4PairSpec.a (v4pair_dispatch_exact c i j)

theorem v4pair_src_eq (c:Fin 3) (i j:V4BlockIndex c):
    v4ls (v4pairDispatch c i j)=v4block c i:=
  congrArg V4PairSpec.src (v4pair_dispatch_exact c i j)

theorem v4pair_dst_eq (c:Fin 3) (i j:V4BlockIndex c):
    v4lt (v4pairDispatch c i j)=v4block c j:=
  congrArg V4PairSpec.dst (v4pair_dispatch_exact c i j)

theorem v4pair_same_eq (c:Fin 3) (i j:V4BlockIndex c):
    v4lsame (v4pairDispatch c i j)=decide (i=j):=
  congrArg V4PairSpec.same (v4pair_dispatch_exact c i j)

theorem v4pair_source_perm_read (c:Fin 3):
    ∀ (i j:V4BlockIndex c) (s:Fin 6),v4BlockMark c i=some s→v4PairMarkPerm c i j 0=s:=by
  fin_cases c <;> decide +kernel

theorem v4pair_receiver_perm_read (c:Fin 3):
    ∀ (i j:V4BlockIndex c) (s:Fin 6),v4BlockMark c j=some s→
      v4PairMarkPerm c i j (if i=j then 0 else 1)=s:=by
  fin_cases c <;> decide +kernel

theorem v4mark_block_read (c:Fin 3) (i:Fin 6):
    v4BlockMark c (v4markBlock c i)=some i:=by
  simp [v4BlockMark,v4markBlock,i.isLt]

theorem v4mark_of_block (c:Fin 3) (i:V4BlockIndex c):
    (v4block c i).marked=1 ↔ ∃ s:Fin 6,v4markBlock c s=i:=by
  constructor
  · intro h
    have hi:i.val<6:=by
      by_contra hn
      simp [v4block,hn] at h
    exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  · rintro ⟨s,rfl⟩
    simp [v4block,v4markBlock,s.isLt]

theorem v4BCell_mark_read (c:Fin 3) (s:Fin 6):
    v4BEquiv c (v4markB c s)=v4axisB c (.inl s):=rfl

/-- Exact local first-axis index split; the first summand is the six
    actual marked rows, second the true tail. -/
def v4LocalAjoin (p:Fin 19):Fin 6⊕Fin (v4la p-6)→LA p
  | .inl k=>⟨k.val,by have h:6≤v4la p:=(v4l_shape_gates p).1;omega⟩
  | .inr r=>⟨6+r.val,by have h:6≤v4la p:=(v4l_shape_gates p).1;omega⟩

noncomputable def v4LocalAEquiv (p:Fin 19):Fin 6⊕Fin (v4la p-6)≃LA p:=
  Equiv.ofBijective (v4LocalAjoin p) (by
    fin_cases p <;> decide +kernel)

abbrev V4PairId (c:Fin 3) (i j:V4BlockIndex c):=v4pairDispatch c i j
noncomputable def v4PairAE (c:Fin 3) (i j:V4BlockIndex c):LA (V4PairId c i j)≃V4A c:=
  (v4LocalAEquiv _).symm.trans
    (((v4PairMarkPerm c i j).sumCongr (Fin.castIso (congrArg (fun n=>n-6) (v4pair_a_eq c i j)))).trans (v4axisA c))

theorem v4PairAE_mark (c:Fin 3) (i j:V4BlockIndex c) (k:Fin 6):
    v4PairAE c i j (v4LocalAjoin _ (.inl k))=v4axisA c (.inl (v4PairMarkPerm c i j k)):=by
  simp [v4PairAE,v4LocalAEquiv]

theorem v4PairAE_tail (c:Fin 3) (i j:V4BlockIndex c) (r:Fin (v4la (V4PairId c i j)-6)):
    v4PairAE c i j (v4LocalAjoin _ (.inr r))=v4axisA c
      (.inr (Fin.cast (congrArg (fun n=>n-6) (v4pair_a_eq c i j)) r)):=by
  simp [v4PairAE,v4LocalAEquiv]

def v4PairLocalSrcOrd (c:Fin 3) (i j:V4BlockIndex c):LOsrc (V4PairId c i j)≃Fin (v4ordinary c i):=
  Fin.castIso (by simp [v4lNo,v4ordinary,v4pair_a_eq,v4pair_src_eq])

def v4PairLocalDstOrd (c:Fin 3) (i j:V4BlockIndex c):LOdst (V4PairId c i j)≃Fin (v4ordinary c j):=
  Fin.castIso (by simp [v4lNr,v4ordinary,v4pair_a_eq,v4pair_dst_eq])

def v4PairLocalSrcB (c:Fin 3) (i j:V4BlockIndex c):LBsrc (V4PairId c i j)≃Fin ((v4block c i).width):=
  Fin.castIso (congrArg V4Block.width (v4pair_src_eq c i j))

def v4PairLocalDstB (c:Fin 3) (i j:V4BlockIndex c):LBdst (V4PairId c i j)≃Fin ((v4block c j).width):=
  Fin.castIso (congrArg V4Block.width (v4pair_dst_eq c i j))

/-- Actual source/receiver ordinary labels and B-cell embeddings,
    preserving the dependent physical block index. -/
def sigmaSliceEquiv {S:Type*} (f:S→Type*) (i:S):f i≃{x:(Σs:S,f s)//x.1=i} where
  toFun z:=⟨⟨i,z⟩,rfl⟩
  invFun z:=cast (congrArg f z.property) z.val.2
  left_inv :=by intro z;rfl
  right_inv :=by
    rintro ⟨⟨s,z⟩,h⟩
    cases h
    rfl

def v4PairOrdSrcE (c:Fin 3) (i j:V4BlockIndex c):
    LOsrc (V4PairId c i j)≃BlockOrdinary (v4blockO c) i:=
  (v4PairLocalSrcOrd c i j).trans (sigmaSliceEquiv (fun s=>Fin (v4ordinary c s)) i)

def v4PairOrdDstE (c:Fin 3) (i j:V4BlockIndex c):
    LOdst (V4PairId c i j)≃BlockOrdinary (v4blockO c) j:=
  (v4PairLocalDstOrd c i j).trans (sigmaSliceEquiv (fun s=>Fin (v4ordinary c s)) j)

noncomputable def v4BlockBE (c:Fin 3) (i:V4BlockIndex c):
    Fin ((v4block c i).width)≃BlockColumn (v4blockB c) i:=
  (sigmaSliceEquiv (fun s=>Fin ((v4block c s).width)) i).trans
    {toFun:=fun t=>⟨v4BEquiv c t.val,by simpa [v4blockB] using t.property⟩
     invFun:=fun t=>⟨(v4BEquiv c).symm t.val,t.property⟩
     left_inv:=fun t=>Subtype.ext ((v4BEquiv c).symm_apply_apply t.val)
     right_inv:=fun t=>Subtype.ext ((v4BEquiv c).apply_symm_apply t.val)}

noncomputable def v4PairBSrcE (c:Fin 3) (i j:V4BlockIndex c):
    LBsrc (V4PairId c i j)≃BlockColumn (v4blockB c) i:=
  (v4PairLocalSrcB c i j).trans (v4BlockBE c i)
noncomputable def v4PairBDstE (c:Fin 3) (i j:V4BlockIndex c):
    LBdst (V4PairId c i j)≃BlockColumn (v4blockB c) j:=
  (v4PairLocalDstB c i j).trans (v4BlockBE c j)

noncomputable def v4PairOrdSrc (c:Fin 3) (i j:V4BlockIndex c):
    LOsrc (V4PairId c i j)↪V4Ordinary c:=(v4PairOrdSrcE c i j).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
noncomputable def v4PairBSrc (c:Fin 3) (i j:V4BlockIndex c):
    LBsrc (V4PairId c i j)↪V4B c:=(v4PairBSrcE c i j).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
noncomputable def v4PairBDst (c:Fin 3) (i j:V4BlockIndex c):
    LBdst (V4PairId c i j)↪V4B c:=(v4PairBDstE c i j).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

#print axioms v4pair_source_perm_read
#print axioms v4pair_receiver_perm_read
#print axioms v4PairAE_mark
#print axioms v4PairAE_tail
#print axioms sigmaSliceEquiv
#print axioms v4BlockBE
end
end RectangularH3.FBOriginalV24
