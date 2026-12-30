import Mathlib.Data.Complex.Basic
import FBAugmentMatrix
import Mathlib.Data.Fintype.CardEmbedding

/- Standardized ACTUAL local ordered-pair template. Its flattening and
   fixed mark positions are exactly those of the frozen original QR generator:
   source marked A row 0, receiver marked A row 0 if same, else A row 1.
   The full local correction family includes only physically allowed
   ordinary/private operations; no fictitious shared row or extra dx; source-only adaptation of accepted FBV4LocalOriginalTemplateV5_2039. -/
namespace RectangularH3.FAOriginalQR2039
open RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

structure QRBlockShape2039 where
  width : ℕ
  height : ℕ
  marked : ℕ
  deriving DecidableEq

structure QRPairSpec2039 where
  a : ℕ
  k : ℕ
  src : QRBlockShape2039
  dst : QRBlockShape2039
  same : Bool
  hk : 2≤k
  gate : k≤a ∧ 0<src.width ∧ 0<dst.width ∧ src.marked≤1 ∧ dst.marked≤1 ∧
    0<src.width-src.marked ∧ (if same then 0 else 1)<a ∧ (same=true→src=dst)

def qrla (p:QRPairSpec2039):Nat:=(p).a
def qrlk (p:QRPairSpec2039):Nat:=(p).k
def qrls (p:QRPairSpec2039):QRBlockShape2039:=(p).src
def qrlt (p:QRPairSpec2039):QRBlockShape2039:=(p).dst
def qrlsame (p:QRPairSpec2039):Bool:=(p).same
def qrlNo (p:QRPairSpec2039):Nat:=qrla p*(qrls p).width-(qrls p).height-(qrls p).marked
def qrlNr (p:QRPairSpec2039):Nat:=qrla p*(qrlt p).width-(qrlt p).height-(qrlt p).marked
def qrlP (p:QRPairSpec2039):Nat:=qrlNr p+(qrlt p).marked
def qrlU (p:QRPairSpec2039):Nat:=(qrla p-qrlk p)*((qrls p).width-(qrls p).marked)
def qrlD (p:QRPairSpec2039):Nat:=qrla p*(qrlt p).width
def qrlCp (p:QRPairSpec2039):Nat:=if qrlsame p then 0 else 1

abbrev QRLA2039 (p:QRPairSpec2039):=Fin (qrla p)
abbrev QRLBsrc2039 (p:QRPairSpec2039):=Fin (qrls p).width
abbrev QRLBdst2039 (p:QRPairSpec2039):=Fin (qrlt p).width
abbrev QRLOsrc2039 (p:QRPairSpec2039):=Fin (qrlNo p)
abbrev QRLOdst2039 (p:QRPairSpec2039):=Fin (qrlNr p)
abbrev QRLP2039 (p:QRPairSpec2039):=Fin (qrlP p)
abbrev QRLU2039 (p:QRPairSpec2039):=Fin (qrlU p)
abbrev QRLD2039 (p:QRPairSpec2039):=Fin (qrlD p)

-- Exact finite shape bounds (only dimensions of the literal supplied
-- arbitrary QR shape inputs, not rank or geometric tests).
theorem qrl_shape_gates (p:QRPairSpec2039):qrlk p≤qrla p ∧ 0<(qrls p).width ∧ 0<(qrlt p).width ∧
    (qrls p).marked≤1 ∧ (qrlt p).marked≤1 ∧ 0<(qrls p).width-(qrls p).marked ∧
    qrlCp p<qrla p ∧ (qrlsame p=true → qrls p=qrlt p) :=by
  exact p.gate

def qrlocalFreeA (p:QRPairSpec2039) (i:QRLU2039 p):QRLA2039 p:=⟨qrlk p+i.val/((qrls p).width-(qrls p).marked),by
  have h:=i.isLt
  have g:=qrl_shape_gates p
  have z:i.val/((qrls p).width-(qrls p).marked)<qrla p-qrlk p:=
    (Nat.div_lt_iff_lt_mul g.2.2.2.2.2.1).mpr h
  omega⟩
def qrlocalFreeB (p:QRPairSpec2039) (i:QRLU2039 p):QRLBsrc2039 p:=⟨(qrls p).marked+i.val%((qrls p).width-(qrls p).marked),by
  have g:=qrl_shape_gates p
  have h:=Nat.mod_lt i.val g.2.2.2.2.2.1
  omega⟩
def qrlocalRecvA (p:QRPairSpec2039) (j:QRLD2039 p):QRLA2039 p:=⟨j.val/(qrlt p).width,
  (Nat.div_lt_iff_lt_mul (qrl_shape_gates p).2.2.1).mpr j.isLt⟩
def qrlocalRecvB (p:QRPairSpec2039) (j:QRLD2039 p):QRLBdst2039 p:=⟨j.val%(qrlt p).width,Nat.mod_lt _ (qrl_shape_gates p).2.2.1⟩

abbrev QRLPrivate2039 (p:QRPairSpec2039):=(Fin (qrlk p)×Fin ((qrls p).width-(qrls p).marked))⊕
  (Fin (qrla p-qrlk p)×Fin (qrls p).marked)

def qrlocalPrivateOwner (p:QRPairSpec2039):QRLPrivate2039 p→QRLA2039 p
  | .inl ab=>⟨ab.1.val,by have g:=qrl_shape_gates p; have hk:=p.hk; change 2≤qrlk p at hk; omega⟩
  | .inr _=>⟨0,by have g:=qrl_shape_gates p; have hk:=p.hk; change 2≤qrlk p at hk; omega⟩
def qrlocalPrivateA (p:QRPairSpec2039):QRLPrivate2039 p→QRLA2039 p
  | .inl ab=>⟨ab.1.val,by have g:=qrl_shape_gates p; have hk:=p.hk; change 2≤qrlk p at hk; omega⟩
  | .inr ab=>⟨qrlk p+ab.1.val,by have g:=qrl_shape_gates p; have hk:=p.hk; change 2≤qrlk p at hk; omega⟩
def qrlocalPrivateB (p:QRPairSpec2039):QRLPrivate2039 p→QRLBsrc2039 p
  | .inl ab=>⟨(qrls p).marked+ab.2.val,by have g:=qrl_shape_gates p; have hk:=p.hk; change 2≤qrlk p at hk; omega⟩
  | .inr ab=>⟨ab.2.val,by have g:=qrl_shape_gates p; have hk:=p.hk; change 2≤qrlk p at hk; omega⟩

/-- Same-block ordinary A and true receiver-owner private A are the ONLY
    restricted branches of the real physical direction family. -/
abbrev QRLOrdA2039 (p:QRPairSpec2039):={_q:QRLOsrc2039 p×QRLA2039 p // qrlsame p=true}
abbrev QRLPrivA2039 (p:QRPairSpec2039):={q:QRLPrivate2039 p×QRLA2039 p //
  (qrlt p).marked=1 ∧ (qrlocalPrivateOwner p q.1).val=qrlCp p}
abbrev QRLCorr2039 (p:QRPairSpec2039):=(QRLOsrc2039 p×QRLBdst2039 p)⊕(QRLOrdA2039 p⊕((QRLPrivate2039 p×QRLBdst2039 p)⊕QRLPrivA2039 p))

structure QRLocalFactors2039 (p:QRPairSpec2039) where
  X : QRLOsrc2039 p→QRLA2039 p→ℂ
  Y : QRLOsrc2039 p→QRLBsrc2039 p→ℂ
  RX : QRLOdst2039 p→QRLA2039 p→ℂ
  RY : QRLOdst2039 p→QRLBdst2039 p→ℂ
  sameX : ∀ (l:QRLOsrc2039 p) (l':QRLOdst2039 p),l.val=l'.val→qrlsame p=true→X l=RX l'
  sameY : ∀ (l:QRLOsrc2039 p) (l':QRLOdst2039 p) (b:QRLBsrc2039 p) (b':QRLBdst2039 p),l.val=l'.val→b.val=b'.val→qrlsame p=true→Y l b=RY l' b'

def qrlocalA (p:QRPairSpec2039) (D:QRLocalFactors2039 p):Matrix (QRLOsrc2039 p) (QRLU2039 p) ℂ:=
  fun l u=>D.X l (qrlocalFreeA p u)*D.Y l (qrlocalFreeB p u)

/-- True full receiver radial rows, with fixed last marked product only
    when the original receiver type has a mark. No arbitrary row fill. -/
def qrlocalB (p:QRPairSpec2039) (D:QRLocalFactors2039 p):Matrix (QRLP2039 p) (QRLD2039 p) ℂ:=
  fun l j=>if h:l.val<qrlNr p then D.RX ⟨l.val,h⟩ (qrlocalRecvA p j)*D.RY ⟨l.val,h⟩ (qrlocalRecvB p j)
      else if j.val=qrlCp p*(qrlt p).width then 1 else 0

/-- Literal real source scalars and receiver columns of the four allowed
    physical correction types. Source private products read their actual
    record cells only. Ordinary A uses the SAME source B vector since
    that type exists only at the true same-block flag. -/
def qrlocalCorr (p:QRPairSpec2039) (D:QRLocalFactors2039 p):QRLCorr2039 p→Matrix (QRLOsrc2039 p) (QRLD2039 p) ℂ
  | .inl ob,l,j=>if l=ob.1 then D.X ob.1 (qrlocalRecvA p j)*(if qrlocalRecvB p j=ob.2 then 1 else 0) else 0
  | .inr (.inl oa),l,j=>if l=oa.val.1 then (if qrlocalRecvA p j=oa.val.2 then 1 else 0)*
      D.Y oa.val.1 ⟨(qrlocalRecvB p j).val,by
        have e:=(qrl_shape_gates p).2.2.2.2.2.2.2 oa.property
        have ht:=(qrlocalRecvB p j).isLt
        exact lt_of_lt_of_le ht (le_of_eq (congrArg QRBlockShape2039.width e).symm)⟩ else 0
  | .inr (.inr (.inl pb)),l,j=>D.X l (qrlocalPrivateA p pb.1)*D.Y l (qrlocalPrivateB p pb.1)*
      (if qrlocalRecvA p j=qrlocalPrivateOwner p pb.1 ∧ qrlocalRecvB p j=pb.2 then 1 else 0)
  | .inr (.inr (.inr pa)),l,j=>D.X l (qrlocalPrivateA p pa.val.1)*D.Y l (qrlocalPrivateB p pa.val.1)*
      (if qrlocalRecvA p j=pa.val.2 ∧ (qrlocalRecvB p j).val=0 then 1 else 0)

/-- Exact standardized physical local witness, not an assertion that any
    unverified pair is solved. Once actual local proof objects are
    connected, this is the only witness type consumed by the global
    actual block-embedding producer. -/
def QRLocalWitness2039 (p:QRPairSpec2039):Prop:=
  ∃ D:QRLocalFactors2039 p,Function.Surjective (augmentMatrix (qrlocalA p D) (qrlocalB p D) (qrlocalCorr p D)).mulVec

#print axioms qrl_shape_gates
#print axioms qrlocalFreeA
#print axioms qrlocalCorr
end
end RectangularH3.FAOriginalQR2039
