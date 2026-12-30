import Mathlib.Data.Complex.Basic
import FBV4ActualFiniteLayoutV3
import FBAugmentMatrix
import Mathlib.Data.Fintype.CardEmbedding

/- Standardized ACTUAL local ordered-pair template. Its flattening and
   fixed mark positions are exactly those of the frozen original generator:
   source marked A row 0, receiver marked A row 0 if same, else A row 1.
   The full local correction family includes only physically allowed
   ordinary/private operations; no fictitious shared row or extra dx. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

def v4la (p:Fin 19):Nat:=(v4pairSpec p).a
def v4ls (p:Fin 19):V4Block:=(v4pairSpec p).src
def v4lt (p:Fin 19):V4Block:=(v4pairSpec p).dst
def v4lsame (p:Fin 19):Bool:=(v4pairSpec p).same
def v4lNo (p:Fin 19):Nat:=v4la p*(v4ls p).width-(v4ls p).height-(v4ls p).marked
def v4lNr (p:Fin 19):Nat:=v4la p*(v4lt p).width-(v4lt p).height-(v4lt p).marked
def v4lP (p:Fin 19):Nat:=v4lNr p+(v4lt p).marked
def v4lU (p:Fin 19):Nat:=(v4la p-6)*((v4ls p).width-(v4ls p).marked)
def v4lD (p:Fin 19):Nat:=v4la p*(v4lt p).width
def v4lCp (p:Fin 19):Nat:=if v4lsame p then 0 else 1

abbrev LA (p:Fin 19):=Fin (v4la p)
abbrev LBsrc (p:Fin 19):=Fin (v4ls p).width
abbrev LBdst (p:Fin 19):=Fin (v4lt p).width
abbrev LOsrc (p:Fin 19):=Fin (v4lNo p)
abbrev LOdst (p:Fin 19):=Fin (v4lNr p)
abbrev LP (p:Fin 19):=Fin (v4lP p)
abbrev LU (p:Fin 19):=Fin (v4lU p)
abbrev LD (p:Fin 19):=Fin (v4lD p)

-- Exact finite shape bounds (only dimensions of the literal supplied
-- 19 pair witness roster, not rank or geometric tests).
theorem v4l_shape_gates (p:Fin 19):6≤v4la p ∧ 0<(v4ls p).width ∧ 0<(v4lt p).width ∧
    (v4ls p).marked≤1 ∧ (v4lt p).marked≤1 ∧ 0<(v4ls p).width-(v4ls p).marked ∧
    v4lCp p<v4la p ∧ (v4lsame p=true → v4ls p=v4lt p) :=by
  fin_cases p <;> decide +kernel

def v4localFreeA (p:Fin 19) (i:LU p):LA p:=⟨6+i.val/((v4ls p).width-(v4ls p).marked),by
  have h:=i.isLt
  have g:=v4l_shape_gates p
  have z:i.val/((v4ls p).width-(v4ls p).marked)<v4la p-6:=
    (Nat.div_lt_iff_lt_mul g.2.2.2.2.2.1).mpr h
  omega⟩
def v4localFreeB (p:Fin 19) (i:LU p):LBsrc p:=⟨(v4ls p).marked+i.val%((v4ls p).width-(v4ls p).marked),by
  have g:=v4l_shape_gates p
  have h:=Nat.mod_lt i.val g.2.2.2.2.2.1
  omega⟩
def v4localRecvA (p:Fin 19) (j:LD p):LA p:=⟨j.val/(v4lt p).width,
  (Nat.div_lt_iff_lt_mul (v4l_shape_gates p).2.2.1).mpr j.isLt⟩
def v4localRecvB (p:Fin 19) (j:LD p):LBdst p:=⟨j.val%(v4lt p).width,Nat.mod_lt _ (v4l_shape_gates p).2.2.1⟩

abbrev LPrivate (p:Fin 19):=(Fin 6×Fin ((v4ls p).width-(v4ls p).marked))⊕
  (Fin (v4la p-6)×Fin (v4ls p).marked)

def v4localPrivateOwner (p:Fin 19):LPrivate p→LA p
  | .inl ab=>⟨ab.1.val,by have g:=v4l_shape_gates p;omega⟩
  | .inr _=>⟨0,by have g:=v4l_shape_gates p;omega⟩
def v4localPrivateA (p:Fin 19):LPrivate p→LA p
  | .inl ab=>⟨ab.1.val,by have g:=v4l_shape_gates p;omega⟩
  | .inr ab=>⟨6+ab.1.val,by have g:=v4l_shape_gates p;omega⟩
def v4localPrivateB (p:Fin 19):LPrivate p→LBsrc p
  | .inl ab=>⟨(v4ls p).marked+ab.2.val,by have g:=v4l_shape_gates p;omega⟩
  | .inr ab=>⟨ab.2.val,by have g:=v4l_shape_gates p;omega⟩

/-- Same-block ordinary A and true receiver-owner private A are the ONLY
    restricted branches of the real physical direction family. -/
abbrev LOrdA (p:Fin 19):={_q:LOsrc p×LA p // v4lsame p=true}
abbrev LPrivA (p:Fin 19):={q:LPrivate p×LA p //
  (v4lt p).marked=1 ∧ (v4localPrivateOwner p q.1).val=v4lCp p}
abbrev LCorr (p:Fin 19):=(LOsrc p×LBdst p)⊕(LOrdA p⊕((LPrivate p×LBdst p)⊕LPrivA p))

structure V4LocalFactors (p:Fin 19) where
  X : LOsrc p→LA p→ℂ
  Y : LOsrc p→LBsrc p→ℂ
  RX : LOdst p→LA p→ℂ
  RY : LOdst p→LBdst p→ℂ
  sameX : ∀ (l:LOsrc p) (l':LOdst p),l.val=l'.val→v4lsame p=true→X l=RX l'
  sameY : ∀ (l:LOsrc p) (l':LOdst p) (b:LBsrc p) (b':LBdst p),l.val=l'.val→b.val=b'.val→v4lsame p=true→Y l b=RY l' b'

def v4localA (p:Fin 19) (D:V4LocalFactors p):Matrix (LOsrc p) (LU p) ℂ:=
  fun l u=>D.X l (v4localFreeA p u)*D.Y l (v4localFreeB p u)

/-- True full receiver radial rows, with fixed last marked product only
    when the original receiver type has a mark. No arbitrary row fill. -/
def v4localB (p:Fin 19) (D:V4LocalFactors p):Matrix (LP p) (LD p) ℂ:=
  fun l j=>if h:l.val<v4lNr p then D.RX ⟨l.val,h⟩ (v4localRecvA p j)*D.RY ⟨l.val,h⟩ (v4localRecvB p j)
      else if j.val=v4lCp p*(v4lt p).width then 1 else 0

/-- Literal real source scalars and receiver columns of the four allowed
    physical correction types. Source private products read their actual
    record cells only. Ordinary A uses the SAME source B vector since
    that type exists only at the true same-block flag. -/
def v4localCorr (p:Fin 19) (D:V4LocalFactors p):LCorr p→Matrix (LOsrc p) (LD p) ℂ
  | .inl ob,l,j=>if l=ob.1 then D.X ob.1 (v4localRecvA p j)*(if v4localRecvB p j=ob.2 then 1 else 0) else 0
  | .inr (.inl oa),l,j=>if l=oa.val.1 then (if v4localRecvA p j=oa.val.2 then 1 else 0)*
      D.Y oa.val.1 ⟨(v4localRecvB p j).val,by
        have e:=(v4l_shape_gates p).2.2.2.2.2.2.2 oa.property
        have ht:=(v4localRecvB p j).isLt
        exact lt_of_lt_of_le ht (le_of_eq (congrArg V4Block.width e).symm)⟩ else 0
  | .inr (.inr (.inl pb)),l,j=>D.X l (v4localPrivateA p pb.1)*D.Y l (v4localPrivateB p pb.1)*
      (if v4localRecvA p j=v4localPrivateOwner p pb.1 ∧ v4localRecvB p j=pb.2 then 1 else 0)
  | .inr (.inr (.inr pa)),l,j=>D.X l (v4localPrivateA p pa.val.1)*D.Y l (v4localPrivateB p pa.val.1)*
      (if v4localRecvA p j=pa.val.2 ∧ (v4localRecvB p j).val=0 then 1 else 0)

/-- Exact standardized physical local witness, not an assertion that any
    unverified pair is solved. Once actual local proof objects are
    connected, this is the only witness type consumed by the global
    actual block-embedding producer. -/
def V4LocalWitness (p:Fin 19):Prop:=
  ∃ D:V4LocalFactors p,Function.Surjective (augmentMatrix (v4localA p D) (v4localB p D) (v4localCorr p D)).mulVec

#print axioms v4l_shape_gates
#print axioms v4localFreeA
#print axioms v4localCorr
end
end RectangularH3.FBOriginalV24
