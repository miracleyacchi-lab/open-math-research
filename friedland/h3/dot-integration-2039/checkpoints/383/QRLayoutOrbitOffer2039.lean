import QRLayoutLocalIntoGlobal2039
import QRLayoutTrueRadial2039
import FBActualAmbientOrbitFinalV4_2039
import QROriginalNumericalCoreV6_2039

/- Final generic QR all-q original physical orbit from true local
   witnesses at every actual block pair. All local samples and full
   true radial sample meet in ONE common physical polynomial tuple;
   the actual shared generic chart is then applied. Source-only while
   the chart and local physical producer modules are being verified. -/
namespace RectangularH3.FAOriginalQR2039
open Matrix MvPolynomial RectangularH3.FBOriginalV24 RectangularH3.PaperPencil
noncomputable section
variable {a b r k u c:ℕ} (L:QRLayout2039 a b r k u)
variable (hk:2≤k) (hf:∀i,0<L.width i-qrMarked2039 i)
local notation "O" => qrOrdLabels2039 L
local notation "Var" => BlockFactorVars O (Fin a) (Fin b)

theorem qrLayoutOrbitOffer2039 (hr:r≤a*b)
    (localWitness:∀i j:QRBlock k u,QRLocalWitness2039 (qrLayoutPairSpec2039 L hk hf i j)):
    ∃mark:Fin k↪Fin r,
      QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
        (R:=Fin (a-k)) (B:=Fin (b-k)) mark := by
  classical
  obtain ⟨x,_,hM,hR⟩:=common_supported_ambient_with_radial
    (qrRowTag2039 L) (qrColTag2039 L) (qrAmbientPoly2039 L) (qrRadialPoly2039 L)
    (qrAmbientSupport2039 L) (qrAllLocalIntoGlobalSlices2039 L hk hf localWitness)
    (qrActualRadialSample2039 L hk hf) (1:MvPolynomial Var ℂ) one_ne_zero
  let X:O→Fin a→ℂ:=fun o a0=>eval x (qrXPoly2039 L o a0)
  let Y:O→Fin b→ℂ:=fun o b0=>eval x (qrYPoly2039 L o b0)
  let ax:=qrAxisAE2039 L
  let bx:=qrAxisBE2039 L
  let tag:=qrTagE2039 L
  have RX (l:Fin r) (a0:Fin a):eval x (qrRadialXPoly2039 L l a0)=fbRadialX ax tag X l a0:=by
    unfold qrRadialXPoly2039 fbRadialX
    change eval x (match tag.symm l with | .inl j=>if a0=ax (.inl j) then 1 else 0 | .inr o=>qrXPoly2039 L o a0)=_
    rcases hz:tag.symm l with j|o
    · by_cases h:a0=ax (.inl j) <;> simp [hz,h]
    · simp [hz,X]
  have RY (l:Fin r) (b0:Fin b):eval x (qrRadialYPoly2039 L l b0)=fbRadialY bx tag Y l b0:=by
    unfold qrRadialYPoly2039 fbRadialY
    change eval x (match tag.symm l with | .inl j=>if b0=bx (.inl j) then 1 else 0 | .inr o=>qrYPoly2039 L o b0)=_
    rcases hz:tag.symm l with j|o
    · by_cases h:b0=bx (.inl j) <;> simp [hz,h]
    · simp [hz,Y]
  have radEq:(qrRadialPoly2039 L).map (eval x)=ambientRadial (fbRadialX ax tag X) (fbRadialY bx tag Y):=by
    ext l d
    simp [qrRadialPoly2039,ambientRadial,RX,RY]
  rw [radEq] at hR
  have ambEq:(qrAmbientPoly2039 L).map (eval x)=
      ambientPhysicalMatrix X Y (fbRadialX ax tag X) (fbRadialY bx tag Y)
        (physicalFreeCell ax bx) (physicalPrivateCell ax bx)
        (physicalOwnerA ax) (physicalOwnerB bx):=by
    rw [qrAmbientPoly2039,ambientPhysicalMatrix_map]
    have ex: (fun l a0=>eval x (qrRadialXPoly2039 L l a0))=fbRadialX ax tag X:=funext (fun l=>funext (RX l))
    have ey: (fun l b0=>eval x (qrRadialYPoly2039 L l b0))=fbRadialY bx tag Y:=funext (fun l=>funext (RY l))
    rw [ex,ey]
    rfl
  rw [ambEq] at hM
  let e:Fin a×Fin b≃Fin r⊕Fin(a*b-r):=Fintype.equivOfCardEq (by simp [Fintype.card_prod,Fintype.card_sum];omega)
  exact ⟨fbTagMark tag,qrNumericalOrbit_to_poly2039 (c:=c) _
    (fbActualOrbit_of_full_ambient2039 ax bx tag e X Y hR hM)⟩

#print axioms qrLayoutOrbitOffer2039
end
end RectangularH3.FAOriginalQR2039
