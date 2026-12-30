import QRBlockLayoutCoreV2_2039
import FBGlobalAmbientPhysicalV5
import FBPhysicalCellPartitionV2
import FBActualBlockPolynomialFactorsV2
import QRCommonDoubleSupportV4_2039
import Mathlib.Data.Complex.Basic

/- Generic QR physical block layout. One global original rank-one
   polynomial family, true fixed marks, free/private Cartesian cells,
   ordinary radial auxiliary rows, and actual owner directions. Local
   witnesses may use different specializations, but the whole matrix
   and radial rank are obtained simultaneously at one evaluation. -/
namespace RectangularH3.FAOriginalQR2039
open Matrix MvPolynomial RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
variable {a b r k u:ℕ} (L:QRLayout2039 a b r k u)
local notation "O" => qrOrdLabels2039 L
local notation "A" => Fin a
local notation "B" => Fin b
local notation "R" => Fin (a-k)
local notation "BF" => Fin (b-k)
local notation "M" => Fin k
local notation "F" => R×BF
local notation "P" => PhysicalPrivate M R BF
local notation "V" => BlockFactorVars O A B
local notation "Kp" => MvPolynomial V ℂ

def qrXPoly2039 (o:O) (i:A):Kp:=blockXPoly o i
def qrYPoly2039 (o:O) (j:B):Kp:=blockYPoly (qrBlockO2039 L) (qrBlockB2039 L) o j

def qrRadialXPoly2039 (i:Fin r) (z:A):Kp:=
  match (qrTagE2039 L).symm i with
  | .inl j=>if z=qrAxisAE2039 L (.inl j) then 1 else 0
  | .inr o=>qrXPoly2039 L o z

def qrRadialYPoly2039 (i:Fin r) (z:B):Kp:=
  match (qrTagE2039 L).symm i with
  | .inl j=>if z=qrAxisBE2039 L (.inl j) then 1 else 0
  | .inr o=>qrYPoly2039 L o z

def qrOwnerA2039 (p:P):A:=qrAxisAE2039 L (.inl (physicalPrivateOwner p))
def qrOwnerB2039 (p:P):B:=qrAxisBE2039 L (.inl (physicalPrivateOwner p))

def qrRadialPoly2039 :Matrix (Fin r) (A×B) Kp:=
  ambientRadial (qrRadialXPoly2039 L) (qrRadialYPoly2039 L)

def qrAmbientPoly2039 : Matrix (O×(A×B)) (AmbientColumn O A B (Fin r) F P) Kp:=
  ambientPhysicalMatrix (qrXPoly2039 L) (qrYPoly2039 L)
    (qrRadialXPoly2039 L) (qrRadialYPoly2039 L)
    (physicalFreeCell (qrAxisAE2039 L) (qrAxisBE2039 L))
    (physicalPrivateCell (qrAxisAE2039 L) (qrAxisBE2039 L))
    (qrOwnerA2039 L) (qrOwnerB2039 L)

def qrRowTag2039 : O×(A×B)→QRBlock k u×QRBlock k u :=
  ambientRowTag (qrBlockO2039 L) (qrBlockB2039 L)

def qrColTag2039 : AmbientColumn O A B (Fin r) F P→QRBlock k u×QRBlock k u :=
  ambientColumnTag (qrBlockO2039 L) (qrBlockR2039 L) (qrBlockB2039 L)
    (physicalFreeCell (qrAxisAE2039 L) (qrAxisBE2039 L))
    (physicalPrivateCell (qrAxisAE2039 L) (qrAxisBE2039 L))
    (qrOwnerB2039 L)

theorem qrRadialYSupport2039 (i:Fin r) (z:B) (h:qrBlockB2039 L z≠qrBlockR2039 L i):
    qrRadialYPoly2039 L i z=0 := by
  classical
  obtain ⟨j,rfl⟩:∃j:M⊕O,qrTagE2039 L j=i:=(qrTagE2039 L).surjective i
  rcases j with j|o
  · have ne:z≠qrAxisBE2039 L (.inl j):=by
      intro eq
      apply h
      rw [eq,qrBlockB_mark2039,qrBlockR_mark2039]
    simp [qrRadialYPoly2039,ne]
  · rw [qrBlockR_ord2039] at h
    simpa [qrRadialYPoly2039,qrYPoly2039] using
      (blockYPoly_supported (K:=ℂ) (A:=A) (qrBlockO2039 L) (qrBlockB2039 L) o z h)

theorem qrRadialSupport2039 (j:Fin r) (z:A×B)
    (h:qrBlockR2039 L j≠qrBlockB2039 L z.2):
    qrRadialPoly2039 L j z=0 := by
  simp [qrRadialPoly2039,ambientRadial,qrRadialYSupport2039 L j z.2 (Ne.symm h)]

theorem qrAmbientSupport2039 (i:O×(A×B)) (j:AmbientColumn O A B (Fin r) F P)
    (h:qrRowTag2039 L i≠qrColTag2039 L j):
    qrAmbientPoly2039 L i j=0 := by
  exact ambientPhysicalMatrix_supported (qrXPoly2039 L) (qrYPoly2039 L)
    (qrRadialXPoly2039 L) (qrRadialYPoly2039 L)
    (physicalFreeCell (qrAxisAE2039 L) (qrAxisBE2039 L))
    (physicalPrivateCell (qrAxisAE2039 L) (qrAxisBE2039 L))
    (qrOwnerA2039 L) (qrOwnerB2039 L)
    (qrBlockO2039 L) (qrBlockR2039 L) (qrBlockB2039 L)
    (fun o z ne=>blockYPoly_supported _ _ o z ne) (qrRadialYSupport2039 L) i j h

/-- These are exactly the geometry obligations consumed by the generic
    common-open. Later local certificates must prove this true ambient
    slice type, not an unrelated full-rank numerical matrix. -/
def QRLocalAmbientOffer2039 (ij:QRBlock k u×QRBlock k u):Prop :=
  ∃ x:V→ℂ,Function.Surjective
    (((qrAmbientPoly2039 L).submatrix (fun q:TaggedRows (qrRowTag2039 L) ij=>q.val) id).map (eval x)).mulVec

def QRLocalRadialOffer2039 (j:QRBlock k u):Prop :=
  ∃ x:V→ℂ,Function.Surjective
    (((qrRadialPoly2039 L).submatrix (fun q:TaggedRows (qrBlockR2039 L) j=>q.val) id).map (eval x)).mulVec

theorem qrWholeLayoutCommon2039
    (eachM:∀ij,QRLocalAmbientOffer2039 L ij)
    (eachR:∀j,QRLocalRadialOffer2039 L j):
    ∃ x:V→ℂ,Function.Surjective ((qrAmbientPoly2039 L).map (eval x)).mulVec ∧
      Function.Surjective ((qrRadialPoly2039 L).map (eval x)).mulVec := by
  classical
  obtain ⟨x,_,hM,hR⟩:=common_double_supported_ambient2039
    (qrRowTag2039 L) (qrColTag2039 L) (qrBlockR2039 L) (fun z:A×B=>qrBlockB2039 L z.2)
    (qrAmbientPoly2039 L) (qrRadialPoly2039 L) (qrAmbientSupport2039 L) (qrRadialSupport2039 L)
    eachM eachR (1:Kp) one_ne_zero
  exact ⟨x,hM,hR⟩

#print axioms qrRadialYSupport2039
#print axioms qrRadialSupport2039
#print axioms qrAmbientSupport2039
#print axioms qrWholeLayoutCommon2039
end
end RectangularH3.FAOriginalQR2039
