import FiniteQRNativeSummedSamePeakV8_2039
import QRActualNativeArmCycleOfOfferV3_2039
import QRActualNativeSummedB2V27_2039
import FBStrong50FullRosterSelectedV7_2039

/- SOURCE ONLY. Exact assembly of the original same-peak raw profile,
   true physical orbit offer, native full/low cycle strong50, and actual
   ordered shared-row summed B2. No extra geometry presumed. The arm cap
   follows from the TRUE terminal owner spaces at one actual q=1 point.
   The remaining producer obligation is precisely the original orbit
   offer at the SAME chosen mark set/profile; not a synthetic matrix. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.DotFiniteNarrow2039
open Matrix Module LinearMap MvPolynomial RectangularH3.PaperPencil
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- Combine exactly the same max-rank profile with the genuine original
    numerical-width/physical orbit seed. The extra cycle-length gate is
    literal: 2k−3+(k−1)≤L. No implication from width numbers alone. -/
theorem qrNativeSummedSamePeakOfOffer2039
    {a b c r t k mu p0 w p:ℕ}
    (ha:7≤a)(ab:a≤b)(hr:0<r)(rb:r≤a*b)(cr:c≤r)(br:b≤r)
    (ht:2≤t)(ta:t≤a)(tb:t≤b)(tr:t≤r)(tk:t≤k)
    (ka:k≤a)(kb:k≤b)(len:2*k-3+(k-1)≤a+b-2)
    (mass:a*b-r≤t*(a+b-2-t+1))
    (minimal:∀j,0<j→j<t→j*(a+b-2-j+1)<a*b-r)
    (rL:t+2≤a+b)(room:a*b-r+(t+1)≤r)
    (Er:a*b-r≤r)(budget:c*(a*b-r)≤r*(a+b-2))
    (E0:0<a*b-r)(top:r=expected a b c)(edge:a+b-2+5≤c)
    (bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ)(pc:p0≤c)(wp:w≤p)(pe:p≤a*b-r)
    (fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,
      ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
        ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx j)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
        ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx j)
    (mark:Fin k↪Fin r)
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
      (R:=Fin (a-k)) (B:=Fin (b-k)) mark) :
    QRNativeSummedSamePeakOutput2039 a b c r t k := by
  obtain ⟨wL,arm,hNative⟩:=qrActualNativeArmCycleOfOffer2039 ha ab hr rb cr br ht ta tb tr tk ka kb len
    mass minimal rL room Er budget E0 top edge bad mx pc wp pe fix cap peak ub att mark offer
  have hSum:=qrActualNativeSummedB2_2039 hr rb cr ht tk ta tb ka kb wL.le
    mass rL room E0 bad mx pc wp pe fix cap peak ub att mark offer
  exact ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,arm,hNative,hSum⟩

#print axioms qrNativeSummedSamePeakOfOffer2039
end
end RectangularH3.DotFiniteNarrow2039
