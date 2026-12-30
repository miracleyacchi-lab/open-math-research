import QRLayoutSampleLiftV5_2039
import QRGroupedTargetSampleV4_2039

/- Full true radial rank for ANY actual QR layout, by one explicit
   physical coordinate specialization. Ordinary labels in each block
   get coordinates starting after the marked coordinate (if present),
   and all actual fixed marks remain literal. No local determinant or
   rank scan; different block B coordinates are truly disjoint. -/
namespace RectangularH3.FAOriginalQR2039
open Matrix MvPolynomial RectangularH3.FBOriginalV24
noncomputable section
variable {a b r k u:ℕ} (L:QRLayout2039 a b r k u)
variable (hk:2≤k) (hf:∀i,0<L.width i-qrMarked2039 i)
local notation "O" => qrOrdLabels2039 L
local notation "M" => Fin k
local notation "Var" => BlockFactorVars O (Fin a) (Fin b)

def qrOrdCoordinateIndex2039 (o:O):QRLD2039 (qrLayoutPairSpec2039 L hk hf o.1 o.1):=
  ⟨o.2.val+qrMarked2039 o.1,by
    have ho:=o.2.isLt
    have hfit:=L.fit o.1
    change o.2.val+qrMarked2039 o.1<a*L.width o.1
    change o.2.val<a*L.width o.1-L.height o.1-qrMarked2039 o.1 at ho
    omega⟩

def qrRawRadialCell2039 : M⊕O→Fin a×Fin b
  | .inl h=>physicalFixedCell (qrAxisAE2039 L) (qrAxisBE2039 L) h
  | .inr o=>qrPairTarget2039 L hk hf o.1 o.1 (qrOrdCoordinateIndex2039 L hk hf o)

theorem qrRawRadialCell_block2039 (z:M⊕O):
    qrBlockB2039 L (qrRawRadialCell2039 L hk hf z).2=
      Sum.elim Sum.inl Sigma.fst z := by
  rcases z with h|o
  · exact qrBlockB_mark2039 L h
  · exact qrLocalCol_block2039 L o.1 _

/-- Same local marked block: its actual first flattened Cartesian
    coordinate is exactly its true fixed marked product. -/
theorem qrRawRadialMark_zero2039 (h:M)
    (j:QRLD2039 (qrLayoutPairSpec2039 L hk hf (.inl h) (.inl h))) (hj:j.val=0):
    qrPairTarget2039 L hk hf (.inl h) (.inl h) j=qrRawRadialCell2039 L hk hf (.inl h) := by
  let p:=qrLayoutPairSpec2039 L hk hf (.inl h) (.inl h)
  have hc:qrlCp p=0:=by simp [qrlCp,qrlsame,p,qrLayoutPairSpec2039]
  have pair: qrlocalRecvA p j=⟨qrlCp p,(qrl_shape_gates p).2.2.2.2.2.2.1⟩ ∧
      (qrlocalRecvB p j).val=0:=(qrLocalMarkedCell2039 p j).mpr (by simp [hj,hc])
  change (qrLayoutPairAE2039 L hk (.inl h) (.inl h) (qrlocalRecvA p j),
    qrLocalCol2039 L (.inl h) (qrlocalRecvB p j))=
      (qrAxisAE2039 L (.inl h),qrAxisBE2039 L (.inl h))
  have ea:=congrArg (fun z:Fin a=>qrLayoutPairAE2039 L hk (.inl h) (.inl h) z) pair.1
  exact Prod.ext (ea.trans (qrPairTargetMarkedA2039 L hk hf (.inl h) (.inl h) rfl)) (qrLayoutMarkB_read2039 L (.inl h) rfl _ pair.2)

theorem qrRawRadialCell_inj2039 : Function.Injective (qrRawRadialCell2039 L hk hf):=by
  intro v w h
  have hb:=congrArg (fun d:Fin a×Fin b=>qrBlockB2039 L d.2) h
  rw [qrRawRadialCell_block2039,qrRawRadialCell_block2039] at hb
  rcases v with m|⟨i,j⟩ <;> rcases w with n|⟨i',j'⟩
  · exact congrArg Sum.inl (Sum.inl.inj hb)
  · change Sum.inl m=i' at hb
    subst i'
    let o:O:=⟨.inl m,j'⟩
    let p:=qrLayoutPairSpec2039 L hk hf (.inl m) (.inl m)
    let z:QRLD2039 p:=⟨0,by
      have ha:=L.ka
      have hm:=L.width_pos (.inl m)
      change 0<a*L.width (.inl m)
      exact Nat.mul_pos (by omega) hm⟩
    have eq:=qrRawRadialMark_zero2039 L hk hf m z rfl
    change qrRawRadialCell2039 L hk hf (.inl m)=
      qrPairTarget2039 L hk hf (.inl m) (.inl m) (qrOrdCoordinateIndex2039 L hk hf o) at h
    rw [←eq] at h
    have v:=congrArg Fin.val (qrPairTarget_inj2039 L hk hf (.inl m) (.inl m) h)
    change 0=j'.val+1 at v
    omega
  · change i=Sum.inl n at hb
    subst i
    let o:O:=⟨.inl n,j⟩
    let p:=qrLayoutPairSpec2039 L hk hf (.inl n) (.inl n)
    let z:QRLD2039 p:=⟨0,by
      have ha:=L.ka
      have hm:=L.width_pos (.inl n)
      change 0<a*L.width (.inl n)
      exact Nat.mul_pos (by omega) hm⟩
    have eq:=qrRawRadialMark_zero2039 L hk hf n z rfl
    change qrPairTarget2039 L hk hf (.inl n) (.inl n) (qrOrdCoordinateIndex2039 L hk hf o)=
      qrRawRadialCell2039 L hk hf (.inl n) at h
    rw [←eq] at h
    have v:=congrArg Fin.val (qrPairTarget_inj2039 L hk hf (.inl n) (.inl n) h)
    change j.val+1=0 at v
    omega
  · change i=i' at hb
    subst i'
    have v:=qrPairTarget_inj2039 L hk hf i i h
    have q:=congrArg Fin.val v
    change j.val+qrMarked2039 i=j'.val+qrMarked2039 i at q
    have eq:j=j':=Fin.ext (by omega)
    rw [eq]

def qrActualRadialCell2039 (l:Fin r):Fin a×Fin b:=
  qrRawRadialCell2039 L hk hf ((qrTagE2039 L).symm l)

theorem qrActualRadialCell_inj2039 : Function.Injective (qrActualRadialCell2039 L hk hf):=
  (qrRawRadialCell_inj2039 L hk hf).comp (qrTagE2039 L).symm.injective

include hk hf in
theorem qrActualRadialSample2039 :
    ∃x:Var→ℂ,Function.Surjective ((qrRadialPoly2039 L).map (eval x)).mulVec := by
  classical
  let x:Var→ℂ:=Sum.elim
    (fun oa=>if oa.2=(qrRawRadialCell2039 L hk hf (.inr oa.1)).1 then 1 else 0)
    (fun ob=>if ob.2=(qrRawRadialCell2039 L hk hf (.inr ob.1)).2 then 1 else 0)
  have hx (o:O) (a0:Fin a):eval x (qrXPoly2039 L o a0)=
      if a0=(qrRawRadialCell2039 L hk hf (.inr o)).1 then 1 else 0:=by
    simp [qrXPoly2039,blockXPoly,x]
  have hy (o:O) (b0:Fin b):eval x (qrYPoly2039 L o b0)=
      if b0=(qrRawRadialCell2039 L hk hf (.inr o)).2 then 1 else 0:=by
    by_cases h:qrBlockB2039 L b0=qrBlockO2039 L o
    · simp [qrYPoly2039,blockYPoly,x,h]
    · have ne:b0≠(qrRawRadialCell2039 L hk hf (.inr o)).2:=by
        intro eq
        apply h
        rw [eq,qrRawRadialCell_block2039]
        rfl
      simp [qrYPoly2039,blockYPoly,h,ne]
  have read (l:Fin r) (d:Fin a×Fin b):
      eval x (qrRadialPoly2039 L l d)=
        if d=qrActualRadialCell2039 L hk hf l then 1 else 0:=by
    obtain ⟨z,rfl⟩:∃z:M⊕O,qrTagE2039 L z=l:=(qrTagE2039 L).surjective l
    rcases z with z|o
    · by_cases ha:d.1=qrAxisAE2039 L (.inl z) <;> by_cases hb:d.2=qrAxisBE2039 L (.inl z) <;>
        simp [qrRadialPoly2039,ambientRadial,qrRadialXPoly2039,qrRadialYPoly2039,
          qrActualRadialCell2039,qrRawRadialCell2039,physicalFixedCell,physicalCellEquiv,physicalCellCore,
          Prod.ext_iff,ha,hb]
    · simp only [qrRadialPoly2039,ambientRadial,map_mul,qrRadialXPoly2039,qrRadialYPoly2039,
        Equiv.symm_apply_apply,qrActualRadialCell2039,hx,hy]
      by_cases ha:d.1=(qrRawRadialCell2039 L hk hf (.inr o)).1 <;>
        by_cases hb:d.2=(qrRawRadialCell2039 L hk hf (.inr o)).2 <;> simp [ha,hb,Prod.ext_iff]
  refine ⟨x,qrOntoOfUnitColumns2039 _ (qrActualRadialCell2039 L hk hf) ?_⟩
  intro l l'
  change eval x (qrRadialPoly2039 L l' (qrActualRadialCell2039 L hk hf l))=_
  rw [read]
  by_cases h:l'=l
  · subst l';simp
  · have ne:qrActualRadialCell2039 L hk hf l≠qrActualRadialCell2039 L hk hf l':=
      fun eq=>h ((qrActualRadialCell_inj2039 L hk hf eq).symm)
    simp [h,ne]

#print axioms qrRawRadialCell_block2039
#print axioms qrRawRadialMark_zero2039
#print axioms qrRawRadialCell_inj2039
#print axioms qrActualRadialSample2039
end
end RectangularH3.FAOriginalQR2039
