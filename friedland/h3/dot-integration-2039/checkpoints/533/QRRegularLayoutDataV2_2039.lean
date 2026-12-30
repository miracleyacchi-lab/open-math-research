import QRLayoutClassCoverageV2_2039

/- Literal regular V24 Q layouts (594 of 596 keys): exactly k marked
   blocks of one actual shape, x ordinary blocks of shape1 and y of
   shape2. The numeric gate is only the actual count identities and
   fixed nonfree-column positivity; it does not assert any rank. -/
namespace RectangularH3.FAOriginalQR2039
open scoped BigOperators
noncomputable section

structure QRRegularShapes2039 where
  markedW:ℕ
  markedH:ℕ
  firstW:ℕ
  firstH:ℕ
  secondW:ℕ
  secondH:ℕ

variable (S:QRRegularShapes2039) {a b r k x y:ℕ}

def qrRegularClassShape2039 (t:Fin 3):QRBlockShape2039:=
  ![⟨S.markedW,S.markedH,1⟩,
    ⟨S.firstW,S.firstH,0⟩,
    ⟨S.secondW,S.secondH,0⟩] t

def qrRegularWidth2039 : QRBlock k (x+y)→ℕ
  | .inl _=>S.markedW
  | .inr i=>if i.val<x then S.firstW else S.secondW

def qrRegularHeight2039 : QRBlock k (x+y)→ℕ
  | .inl _=>S.markedH
  | .inr i=>if i.val<x then S.firstH else S.secondH

def QRRegularCountsOK2039 (a b r k x y:ℕ):Prop:=
  2≤k ∧ k≤a ∧ k≤b ∧ k≤r ∧
  (∀ i:QRBlock k (x+y),0<qrRegularWidth2039 S i-qrMarked2039 i) ∧
  (∀ i:QRBlock k (x+y),qrRegularHeight2039 S i+qrMarked2039 i≤a*qrRegularWidth2039 S i) ∧
  (∑ i:QRBlock k (x+y),qrRegularWidth2039 S i)=b ∧
  (∑ i:QRBlock k (x+y),qrRegularHeight2039 S i)=a*b-r ∧
  (∑ i:QRBlock k (x+y),(qrRegularWidth2039 S i-qrMarked2039 i))=b-k ∧
  (∑ i:QRBlock k (x+y),(a*qrRegularWidth2039 S i-qrRegularHeight2039 S i-qrMarked2039 i))=r-k

instance (a b r k x y:ℕ):Decidable (QRRegularCountsOK2039 S a b r k x y):=by
  unfold QRRegularCountsOK2039
  infer_instance

def qrRegularLayout2039 (h:QRRegularCountsOK2039 S a b r k x y):
    QRLayout2039 a b r k (x+y) where
  width:=qrRegularWidth2039 S
  height:=qrRegularHeight2039 S
  width_pos:=fun i=>by have z:=h.2.2.2.2.1 i;omega
  fit:=h.2.2.2.2.2.1
  hwidth:=h.2.2.2.2.2.2.1
  hheight:=h.2.2.2.2.2.2.2.1
  hB:=h.2.2.2.2.2.2.2.2.1
  hO:=h.2.2.2.2.2.2.2.2.2
  ka:=h.2.1
  kb:=h.2.2.1
  kr:=h.2.2.2.1

theorem qrRegularLayoutFree2039 (h:QRRegularCountsOK2039 S a b r k x y):
    ∀i,0<(qrRegularLayout2039 S h).width i-qrMarked2039 i :=
  h.2.2.2.2.1

theorem qrRegularShapeRead2039 (h:QRRegularCountsOK2039 S a b r k x y)
    (i:QRBlock k (x+y)):
    qrBlockShape2039 (qrRegularLayout2039 S h) i=
      qrRegularClassShape2039 S (qrTableClass2039 x i) := by
  rcases i with i|i
  · simp [qrBlockShape2039,qrRegularLayout2039,qrRegularWidth2039,qrRegularHeight2039,
      qrMarked2039,qrTableClass2039,qrRegularClassShape2039]
  · by_cases h:i.val<x <;>
      simp [qrBlockShape2039,qrRegularLayout2039,qrRegularWidth2039,qrRegularHeight2039,
        qrMarked2039,qrTableClass2039,qrRegularClassShape2039,h]

theorem qrRegularLayoutCoverage2039 (h:QRRegularCountsOK2039 S a b r k x y)
    (bank:List QRRawPairKey2039)
    (same:∀g:Fin 3,0<qrTableCount2039 k x y g→
      (⟨a,k,qrRegularClassShape2039 S g,qrRegularClassShape2039 S g,true⟩:QRRawPairKey2039)∈bank)
    (distinct:∀g j:Fin 3,0<qrTableCount2039 k x y g→0<qrTableCount2039 k x y j→
      (g≠j∨2≤qrTableCount2039 k x y g)→
      (⟨a,k,qrRegularClassShape2039 S g,qrRegularClassShape2039 S j,false⟩:QRRawPairKey2039)∈bank):
    ∀ i j,qrLayoutPairKey2039 (qrRegularLayout2039 S h) i j∈bank :=
  qrLayoutCoverByClasses2039 (qrRegularLayout2039 S h)
    (qrTableClass2039 x) (qrRegularClassShape2039 S) (qrTableCount2039 k x y)
    (qrRegularShapeRead2039 S h) (qrTableClassPresent2039 x y rfl)
    (qrTableClassTwo2039 x y rfl) bank same distinct

#print axioms qrRegularLayout2039
#print axioms qrRegularShapeRead2039
#print axioms qrRegularLayoutCoverage2039
end
end RectangularH3.FAOriginalQR2039
