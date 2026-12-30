import QRGroupTargetProjV4_2039

/- The DISTINCT source/receiver correction bank only. Every label
   carries its real ordinary or private source cell, and true target
   axis direction. This is the literal original ambient correction;
   there is no independently prescribed group quotient. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K U G A Bs Bt P Q:Type*} [Field K]
variable [Fintype U] [Fintype G] [Fintype A] [Fintype Bt] [Fintype P] [Fintype Q]
variable [DecidableEq U] [DecidableEq G] [DecidableEq A] [DecidableEq Bt]

abbrev QRDistinctDir2039 (U G A Bt P Q:Type*) :=
  ((U⊕G)×Bt) ⊕ ((P×Bt) ⊕ (Q×A))

/-- Q labels are exactly the private source cells of the receiver's
    own marked owner. pv embeds those labels into P, and target gives
    its actual fixed receiving B-coordinate. -/
def qrDistinctCorrection2039 (X:(U⊕G)→A→K) (Y:(U⊕G)→Bs→K)
    (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt) :
    QRDistinctDir2039 U G A Bt P Q→Matrix (U⊕G) (A×Bt) K
  | .inl ob,o,z => if o=ob.1 then X ob.1 z.1*(if z.2=ob.2 then 1 else 0) else 0
  | .inr (.inl pb),o,z=> X o (cell pb.1).1*Y o (cell pb.1).2 *
        (if z.1=owner pb.1 ∧ z.2=pb.2 then 1 else 0)
  | .inr (.inr pa),o,z=> X o (cell (pv pa.1)).1*Y o (cell (pv pa.1)).2 *
        (if z.1=pa.2 ∧ z.2=target pa.1 then 1 else 0)

def qrGroupOrdCoeff2039 (I:Matrix G U K) (g:G) : U⊕G→K
  | .inl u=>I g u
  | .inr h=>if g=h then 1 else 0

def qrGroupPrivCoeff2039 (I:Matrix G U K)
    (X:(U⊕G)→A→K) (Y:(U⊕G)→Bs→K) (cell:P→A×Bs) (g:G) (p:P):K :=
  X (.inr g) (cell p).1*Y (.inr g) (cell p).2+
    ∑u:U,I g u*(X (.inl u) (cell p).1*Y (.inl u) (cell p).2)

theorem qrDistinctPrivDY_read2039 (I:Matrix G U K)
    (X:(U⊕G)→A→K) (Y:(U⊕G)→Bs→K)
    (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt) (p:P) (b:Bt) (g:G) (z:A×Bt):
    qrGroupSum2039 I (qrDistinctCorrection2039 X Y cell owner pv target (.inr (.inl (p,b)))) g z =
      qrGroupPrivCoeff2039 I X Y cell g p * (if z.1=owner p ∧ z.2=b then 1 else 0) := by
  classical
  by_cases h:z.1=owner p ∧ z.2=b <;>
    simp [qrGroupSum2039,qrDistinctCorrection2039,qrGroupPrivCoeff2039,h]

theorem qrDistinctPrivDX_read2039 (I:Matrix G U K)
    (X:(U⊕G)→A→K) (Y:(U⊕G)→Bs→K)
    (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt) (p:Q) (a:A) (g:G) (z:A×Bt):
    qrGroupSum2039 I (qrDistinctCorrection2039 X Y cell owner pv target (.inr (.inr (p,a)))) g z =
      qrGroupPrivCoeff2039 I X Y cell g (pv p) * (if z.1=a ∧ z.2=target p then 1 else 0) := by
  classical
  by_cases h:z.1=a ∧ z.2=target p <;>
    simp [qrGroupSum2039,qrDistinctCorrection2039,qrGroupPrivCoeff2039,h]

theorem qrDistinctOrdDY_read2039 (I:Matrix G U K)
    (X:(U⊕G)→A→K) (Y:(U⊕G)→Bs→K)
    (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt) (o:U⊕G) (b:Bt) (g:G) (z:A×Bt):
    qrGroupSum2039 I (qrDistinctCorrection2039 X Y cell owner pv target (.inl (o,b))) g z =
      qrGroupOrdCoeff2039 I g o * (X o z.1*(if z.2=b then 1 else 0)) := by
  classical
  rcases o with u|h
  · simp only [qrGroupSum2039,qrDistinctCorrection2039,qrGroupOrdCoeff2039,
      Sum.inr_ne_inl,if_false,zero_add]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ ne; simp [ne]
    · simp
  · by_cases eq:g=h <;>
      simp [qrGroupSum2039,qrDistinctCorrection2039,qrGroupOrdCoeff2039,eq]

/-- Every genuine correction column yields its own actual group-sum
    vector in the projected range. This allows summing literal
    correction recipes; coefficients of other physical columns are 0. -/
theorem qrGroupCorrectionColumn_mem2039 {D H:Type*} [Fintype D] [Fintype H]
    (I:Matrix G U K) (C:H→Matrix (U⊕G) D K) (h:H):
    qrGroupSum2039 I (C h)∈LinearMap.range (qrGroupCorrLin2039 I C) := by
  classical
  let l:H→K:=fun j=>if j=h then 1 else 0
  refine ⟨l,?_⟩
  change qrGroupSum2039 I (∑ j,l j • C j)=_
  congr 1
  rw [Finset.sum_eq_single h]
  · simp [l]
  · intro j _ ne;simp [l,ne]
  · simp

/-- A genuinely unique private coefficient vector supplies the unit group
    row at its actual owner A-coordinate and every actual destination B. -/
theorem qrDistinctPrivDY_unit2039 (I:Matrix G U K)
    (X:(U⊕G)→A→K) (Y:(U⊕G)→Bs→K)
    (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt) (p:P) (b:Bt) (g:G)
    (unitCoeff:∀i,qrGroupPrivCoeff2039 I X Y cell i p=if i=g then 1 else 0):
    qrGroupUnit2039 (K:=K) g (owner p,b)∈
      LinearMap.range (qrGroupCorrLin2039 I (qrDistinctCorrection2039 X Y cell owner pv target)) := by
  have h:=qrGroupCorrectionColumn_mem2039 I (qrDistinctCorrection2039 X Y cell owner pv target)
    (.inr (.inl (p,b)))
  have eq:qrGroupSum2039 I (qrDistinctCorrection2039 X Y cell owner pv target (.inr (.inl (p,b)))) =
      qrGroupUnit2039 (K:=K) g (owner p,b):=by
    ext i z
    rw [qrDistinctPrivDY_read2039,unitCoeff]
    by_cases hi:i=g <;> simp [qrGroupUnit2039,hi,Prod.ext_iff]
  rw [eq] at h
  exact h

theorem qrDistinctPrivDX_unit2039 (I:Matrix G U K)
    (X:(U⊕G)→A→K) (Y:(U⊕G)→Bs→K)
    (cell:P→A×Bs) (owner:P→A) (pv:Q→P) (target:Q→Bt) (p:Q) (a:A) (g:G)
    (unitCoeff:∀i,qrGroupPrivCoeff2039 I X Y cell i (pv p)=if i=g then 1 else 0):
    qrGroupUnit2039 (K:=K) g (a,target p)∈
      LinearMap.range (qrGroupCorrLin2039 I (qrDistinctCorrection2039 X Y cell owner pv target)) := by
  have h:=qrGroupCorrectionColumn_mem2039 I (qrDistinctCorrection2039 X Y cell owner pv target)
    (.inr (.inr (p,a)))
  have eq:qrGroupSum2039 I (qrDistinctCorrection2039 X Y cell owner pv target (.inr (.inr (p,a)))) =
      qrGroupUnit2039 (K:=K) g (a,target p):=by
    ext i z
    rw [qrDistinctPrivDX_read2039,unitCoeff]
    by_cases hi:i=g <;> simp [qrGroupUnit2039,hi,Prod.ext_iff]
  rw [eq] at h
  exact h

#print axioms qrDistinctPrivDY_read2039
#print axioms qrDistinctPrivDX_read2039
#print axioms qrDistinctOrdDY_read2039
#print axioms qrGroupCorrectionColumn_mem2039
#print axioms qrDistinctPrivDY_unit2039
#print axioms qrDistinctPrivDX_unit2039
end
end RectangularH3.FBOriginalV24
