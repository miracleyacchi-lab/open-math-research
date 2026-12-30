import QRPairMarkPermutation2039
import QRLocalOriginalTemplate2039
import FBPhysicalCellPartitionV2

/- The literal QR ordered-pair template in its real arbitrary layout.
   Standardized first-axis rows 0/1 are mapped to actual fixed marks;
   all local columns and ordinary labels map by the genuine block
   coordinate/label equivalences. -/
namespace RectangularH3.FAOriginalQR2039
open RectangularH3.FBOriginalV24
noncomputable section
variable {a b r k u:ℕ} (L:QRLayout2039 a b r k u)

def qrBlockShape2039 (i:QRBlock k u):QRBlockShape2039:=
  ⟨L.width i,L.height i,qrMarked2039 i⟩

def qrLayoutPairSpec2039 (hk:2≤k) (hf:∀i,0<L.width i-qrMarked2039 i)
    (i j:QRBlock k u):QRPairSpec2039 where
  a:=a
  k:=k
  src:=qrBlockShape2039 L i
  dst:=qrBlockShape2039 L j
  same:=decide (i=j)
  hk:=hk
  gate:=by
    refine ⟨L.ka,L.width_pos i,L.width_pos j,?_,?_,hf i,?_,?_⟩
    · cases i <;> simp [qrBlockShape2039,qrMarked2039]
    · cases j <;> simp [qrBlockShape2039,qrMarked2039]
    · have ha:=L.ka
      by_cases hij:i=j <;> simp [hij] <;> omega
    · intro h
      have eq:i=j:=of_decide_eq_true h
      rw [eq]

/-- The standard local A index is the first k physical marked rows
    followed by its a-k ordinary row coordinates. -/
def qrStandardAJoin2039 : Fin k⊕Fin(a-k)→Fin a
  | .inl i=>⟨i.val,lt_of_lt_of_le i.isLt L.ka⟩
  | .inr j=>⟨k+j.val,by have h:=j.isLt;have hk:=L.ka;omega⟩

def qrStandardAE2039 : Fin k⊕Fin(a-k)≃Fin a :=
  Equiv.ofBijective (qrStandardAJoin2039 L) (by
    constructor
    · intro i j eq
      have v:=congrArg Fin.val eq
      rcases i with i|i <;> rcases j with j|j
      · exact congrArg Sum.inl (Fin.ext v)
      · have hi:=i.isLt
        change i.val=k+j.val at v
        omega
      · have hj:=j.isLt
        change k+i.val=j.val at v
        omega
      · change k+i.val=k+j.val at v
        exact congrArg Sum.inr (Fin.ext (by omega))
    · intro j
      by_cases h:j.val<k
      · exact ⟨.inl ⟨j.val,h⟩,Fin.ext rfl⟩
      · have hj:=j.isLt
        refine ⟨.inr ⟨j.val-k,by omega⟩,Fin.ext ?_⟩
        change k+(j.val-k)=j.val
        omega)

theorem qrStandardA_mark2039 (i:Fin k):
    (qrStandardAE2039 L (.inl i)).val=i.val:=by
  rfl

theorem qrStandardA_tail2039 (i:Fin(a-k)):
    (qrStandardAE2039 L (.inr i)).val=k+i.val:=by
  rfl

def qrLayoutPairAE2039 (hk:2≤k) (i j:QRBlock k u):Fin a≃Fin a:=
  (qrStandardAE2039 L).symm.trans
    ((Equiv.sumCongr (qrPairMarkPerm2039 hk i j) (Equiv.refl (Fin(a-k)))).trans (qrAxisAE2039 L))

theorem qrPairAE_mark2039 (hk:2≤k) (i j:QRBlock k u) (v:Fin k):
    qrLayoutPairAE2039 L hk i j (qrStandardAE2039 L (.inl v))=
      qrAxisAE2039 L (.inl (qrPairMarkPerm2039 hk i j v)):=by
  simp [qrLayoutPairAE2039]

theorem qrPairAE_tail2039 (hk:2≤k) (i j:QRBlock k u) (v:Fin(a-k)):
    qrLayoutPairAE2039 L hk i j (qrStandardAE2039 L (.inr v))=
      qrAxisAE2039 L (.inr v):=by
  simp [qrLayoutPairAE2039]

/-- Each marked block has precisely one actual mark owner, with no
    dependence on which ordered pair is being instantiated. -/
def qrBlockMarkOf2039 (i:QRBlock k u) (h:qrMarked2039 i=1):Fin k :=
  match i,h with
  | .inl v,_=>v
  | .inr v,e=>False.elim (by simpa [qrMarked2039] using e)

theorem qrBlockMarkOf_read2039 (i:QRBlock k u) (h:qrMarked2039 i=1):
    Sum.inl (qrBlockMarkOf2039 i h)=i:=by
  cases i with
  | inl v=>rfl
  | inr v=>simp [qrMarked2039] at h

theorem qrPairSourceMarkA2039 (hk:2≤k) (i j:QRBlock k u) (h:qrMarked2039 i=1):
    qrLayoutPairAE2039 L hk i j (qrStandardAE2039 L (.inl (qrMarkZero2039 hk)))=
      qrAxisAE2039 L (.inl (qrBlockMarkOf2039 i h)):=by
  rw [qrPairAE_mark2039]
  have e:=qrBlockMarkOf_read2039 i h
  rw [←e]
  rw [qrPairPermSrc2039]
  rfl

theorem qrPairTargetMarkA2039 (hk:2≤k) (i j:QRBlock k u) (h:qrMarked2039 j=1):
    qrLayoutPairAE2039 L hk i j
      (qrStandardAE2039 L (.inl (if i=j then qrMarkZero2039 hk else qrMarkOne2039 hk)))=
      qrAxisAE2039 L (.inl (qrBlockMarkOf2039 j h)):=by
  rw [qrPairAE_mark2039]
  have e:=qrBlockMarkOf_read2039 j h
  by_cases same:i=j
  · rw [if_pos same,same,←e,qrPairPermDstSame2039]
    rfl
  · rw [if_neg same]
    have ne:i≠Sum.inl (qrBlockMarkOf2039 j h):=by rw [e]; exact same
    conv_lhs => rw [←e]
    rw [qrPairPermDstDistinct2039 hk i _ ne]

/-- A local ordinary B coordinate is a genuine GLOBAL free B label,
    with its marked-coordinate offset removed exactly. -/
def qrLayoutFreeBLabel2039 (i:QRBlock k u) (c:Fin (L.width i))
    (h:qrMarked2039 i≤c.val):Fin(b-k):=
  (qrBFreeE2039 L).symm ⟨i,⟨c.val-qrMarked2039 i,by
    have ht:=c.isLt
    omega⟩⟩

theorem qrLayoutFreeBLabel_read2039 (i:QRBlock k u) (c:Fin (L.width i))
    (h:qrMarked2039 i≤c.val):
    qrAxisBE2039 L (.inr (qrLayoutFreeBLabel2039 L i c h))=qrLocalCol2039 L i c := by
  rcases i with i|i
  · have nz:c.val≠0:=by simp [qrMarked2039] at h;omega
    simp [qrLayoutFreeBLabel2039,qrLocalCol2039,qrMarked2039,nz]
  · simp [qrLayoutFreeBLabel2039,qrLocalCol2039,qrMarked2039]

theorem qrLayoutMarkB_read2039 (i:QRBlock k u) (h:qrMarked2039 i=1)
    (c:Fin (L.width i)) (z:c.val=0):
    qrLocalCol2039 L i c=qrAxisBE2039 L (.inl (qrBlockMarkOf2039 i h)):=by
  rcases i with i|i
  · simp [qrBlockMarkOf2039,qrLocalCol2039,z]
  · simp [qrMarked2039] at h

#print axioms qrLayoutPairSpec2039
#print axioms qrPairAE_mark2039
#print axioms qrPairAE_tail2039
#print axioms qrPairSourceMarkA2039
#print axioms qrPairTargetMarkA2039
#print axioms qrLayoutFreeBLabel_read2039
#print axioms qrLayoutMarkB_read2039
end
end RectangularH3.FAOriginalQR2039
