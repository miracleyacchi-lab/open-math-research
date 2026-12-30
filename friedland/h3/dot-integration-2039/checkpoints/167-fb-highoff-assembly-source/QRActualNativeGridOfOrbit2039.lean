import QRActualNativeSamePeakOfOffer2039
import QROriginalWeakRowsV7_2039

/- SOURCE ONLY. Shortest actual QR route from a genuine physical orbit
   offer to literal GridSpan. Use the original weak B2 all-q theorem
   ONLY to obtain its real common mu,p0,w,p,mx profile; its weaker scalar
   inequality is discarded. Native cycle and summed B2 then apply to
   that same profile. No new profile choice or arbitrary mark matrix. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.DotFiniteNarrow2039
open Matrix MvPolynomial RectangularH3.PaperPencil
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- Actual bad→same-profile necessary record. The original arbitrary
    weak-row theorem supplies a real raw maximum and all-subset profile
    at one genuine orbit; no assertion that its weaker B2 closes QR. -/
theorem qrNativeSummedRecordOfOrbit2039 {a b c r t k:ℕ}
    (ha:7≤a)(ab:a≤b)(hr:0<r)(rb:r≤a*b)(cr:c≤r)(br:b≤r)
    (ht:2≤t)(ta:t≤a)(tb:t≤b)(tr:t≤r)(tk:t≤k)
    (ka:k≤a)(kb:k≤b)(len:2*k-3+(k-1)≤a+b-2)
    (mass:a*b-r≤t*(a+b-2-t+1))
    (minimal:∀j,0<j→j<t→j*(a+b-2-j+1)<a*b-r)
    (rL:t+2≤a+b)(room:a*b-r+(t+1)≤r)
    (Er:a*b-r≤r)(budget:c*(a*b-r)≤r*(a+b-2))
    (E0:0<a*b-r)(top:r=expected a b c)(edge:a+b-2+5≤c)
    (bad:¬GridSpan a b c r)
    (mark:Fin k↪Fin r)
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
      (R:=Fin (a-k)) (B:=Fin (b-k)) mark) :
    QRNativeSummedSamePeakOutput2039 a b c r t k := by
  classical
  cases k with
  | zero => omega
  | succ h =>
    let K:=Fin (h+1)
    let R:=Fin (a-(h+1))
    let B:=Fin (b-(h+1))
    let J:=Fin h
    let peer:K→J↪K:=fun i=>i.succAboveEmb
    have other(i:K)(j:J):peer i j≠i:=Fin.succAbove_ne i j
    let n:=Fintype.card ((B⊕R)⊕J)
    let e:Fin n≃((B⊕R)⊕J):=(Fintype.equivFin _).symm
    obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,_⟩:=
      qrOriginalOrbit_B2_2039 hr rb cr E0 bad mark peer other e offer
    exact qrNativeSummedSamePeakOfOffer2039 ha ab hr rb cr br ht ta tb tr tk ka kb len
      mass minimal rL room Er budget E0 top edge bad mx pc wp pe fix cap peak ub att mark offer

/-- Exact original expected-rank GridSpan. Once the genuine original
    physical all-q orbit is available for a literal width, every other
    input is the explicit scalar/size test, not a geometric premise.
    This is NOT a proof of that orbit or of all FA widths. -/
theorem grid_of_qr_native_orbit2039 {a b c t k:ℕ}
    (ha:7≤a)(ab:a≤b)
    (hr:0<expected a b c)(rb:expected a b c≤a*b)
    (cr:c≤expected a b c)(ar:a≤expected a b c)(br:b≤expected a b c)
    (ht:2≤t)(ta:t≤a)(tb:t≤b)(tr:t≤expected a b c)(tg:2*(t-1)≤a-1)
    (tk:t≤k)(ka:k≤a)(kb:k≤b)(len:2*k-3+(k-1)≤L a b)
    (width:L a b≤deficit a b c)(mass:deficit a b c≤t*(L a b-t+1))
    (minimal:∀j,0<j→j<t→j*(L a b-j+1)<deficit a b c)
    (rL:t+2≤a+b)(room:deficit a b c+(t+1)≤expected a b c)
    (Er:deficit a b c≤expected a b c)
    (budget:c*deficit a b c≤expected a b c*L a b)
    (E0:0<deficit a b c)(edge:L a b+5≤c)
    (ok:FAHall2039.qrNativeCycleSummedScan2039 b (L a b) (deficit a b c) c (expected a b c) t k=true)
    (mark:Fin k↪Fin (expected a b c))
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
      (R:=Fin (a-k)) (B:=Fin (b-k)) mark) :
    GridSpan a b c (expected a b c) := by
  apply grid_of_qr_native_summed_same_peak2039 ha ab hr rb cr ar br ht ta tb tr tg
    width mass minimal rL room Er budget E0 edge ok
  intro bad
  exact qrNativeSummedRecordOfOrbit2039 ha ab hr rb cr br ht ta tb tr tk ka kb len
    mass minimal rL room Er budget E0 rfl edge bad mark offer

#print axioms qrNativeSummedRecordOfOrbit2039
#print axioms grid_of_qr_native_orbit2039
end
end RectangularH3.DotFiniteNarrow2039
