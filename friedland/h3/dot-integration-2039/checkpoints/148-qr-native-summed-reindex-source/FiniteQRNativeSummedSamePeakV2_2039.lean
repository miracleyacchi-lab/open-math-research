import QRActualAlways49FromPeak2039
import QRNativeCycleSummedArithmetic2039

/- SOURCE ONLY: exact stronger native cycle (50) and weaker variable
   ordered-overlap (50) route. Do NOT feed weaker summed overlap into
   the older uniform B2/scan consumer. Both actual inequalities concern
   the SAME max p,w,mx profile. The new scalar scan uses certified
   clamped vertices on the two literal qCost branches. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.DotFiniteNarrow2039
open Matrix MvPolynomial RectangularH3.PaperPencil
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- Actual same profile, original arm bound, real full/low cycle count,
    and the true total ordered-overlap (not pair-uniform) count.
    No explicit positive g or g≤E−L premise remains; these follow from
    the actual original physical profile via qrActualAlways49FromPeak. -/
def QRNativeSummedSamePeakOutput2039 (a b c r t k:ℕ) : Prop :=
  ∃ (mu p0 w p : ℕ) (mx : Fin (r+1)→ℕ),
    (∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,
      ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu) ∧
    HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w ∧
    p0≤c ∧ w≤p ∧ p≤a*b-r ∧
    p=a*b-r+r*w+r-mx 0 ∧
    (∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
        ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx j) ∧
    (∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(j:Fin (r+1))(s:Fin j.val↪Fin r),
        ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx j) ∧
    p-w≤(t-1)*w ∧
    (1+r*w-c*p)+k*(a+b-2-w-FAHall2039.nativeCycleLoss2039 k w)*(p-w)≤p*(a*b-r-p) ∧
    (1+r*w-c*p)+k*(a+b-2-w)*(p-w)≤p*(a*b-r-p)+FAHall2039.summedOverlapCap2039 k t (p-w)

/-- Direct contradiction from the actual original same-peak data and
    the new exact native-cycle + variable-summed-overlap scan. -/
theorem reject_qr_native_summed_same_peak2039 {a b c r t k:ℕ}
    (ha:7≤a)(ab:a≤b)(hr:0<r)(rb:r≤a*b)(cr:c≤r)(ar:a≤r)(br:b≤r)
    (ht:2≤t)(ta:t≤a)(tb:t≤b)(tr:t≤r)(tg:2*(t-1)≤a-1)
    (width:a+b-2≤a*b-r)(mass:a*b-r≤t*(a+b-2-t+1))
    (minimal:∀j,0<j→j<t→j*(a+b-2-j+1)<a*b-r)
    (rL:t+2≤a+b)(room:a*b-r+(t+1)≤r)
    (Er:a*b-r≤r)(budget:c*(a*b-r)≤r*(a+b-2))
    (E0:0<a*b-r)(top:r=expected a b c)(edge:a+b-2+5≤c)
    (bad:¬GridSpan a b c r)
    (ok:FAHall2039.qrNativeCycleSummedScan2039 b (a+b-2) (a*b-r) c r t k=true)
    (data:QRNativeSummedSamePeakOutput2039 a b c r t k) : False := by
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,arm,hNative,hSum⟩:=data
  let l:=a+b-2
  let E:=a*b-r
  let g:=p-w
  let D:=1+r*w-c*p
  have cond:=qrActualAlways49FromPeak2039 ha ab hr rb cr ar br ht ta tb tr tg
    width mass minimal rL room Er budget E0 top edge bad
    mx pc wp pe fix cap peak ub att
  change 0<w ∧ w<l ∧ 0<g ∧ w+g≤E ∧ 1+r*w≤D+c*(w+g) ∧
    g≤E-l ∧ ((D:ℤ)+g*((l:ℤ)-w-FAHall2039.alwaysDelta2039 b (l-w) t)≤
      w*((E:ℤ)-(w+g))) at cond
  obtain ⟨hw,wL,hg,pe',cost,dim,h49⟩:=cond
  have gp:w+g=p:=Nat.add_sub_of_le wp
  have native:D+k*(l-w-FAHall2039.nativeCycleLoss2039 k w)*g≤(w+g)*(E-(w+g)):=by
    rw [gp]
    exact hNative
  have summed:D+k*(l-w)*g≤(w+g)*(E-(w+g))+FAHall2039.summedOverlapCap2039 k t g:=by
    rw [gp]
    exact hSum
  have signed:(D:ℤ)+g*((l:ℤ)-w-FAHall2039.qrNativeDelta2039 b (l-w) t)≤w*((E:ℤ)-(w+g)):=by
    simpa only [FAHall2039.qrNativeDelta2039,FAHall2039.alwaysDelta2039] using h49
  exact FAHall2039.qrNativeCycleSummedReject2039 (by dsimp only [l];omega) cr ht hw wL hg
    pe' cost dim arm signed native summed ok

/-- Exact original GridSpan endpoint conditional only on the actual
    native+summed geometry producer and the literal arithmetic gates. -/
theorem grid_of_qr_native_summed_same_peak2039 {a b c t k:ℕ}
    (ha:7≤a)(ab:a≤b)
    (hr:0<expected a b c)(rb:expected a b c≤a*b)
    (cr:c≤expected a b c)(ar:a≤expected a b c)(br:b≤expected a b c)
    (ht:2≤t)(ta:t≤a)(tb:t≤b)(tr:t≤expected a b c)(tg:2*(t-1)≤a-1)
    (width:L a b≤deficit a b c)(mass:deficit a b c≤t*(L a b-t+1))
    (minimal:∀j,0<j→j<t→j*(L a b-j+1)<deficit a b c)
    (rL:t+2≤a+b)(room:deficit a b c+(t+1)≤expected a b c)
    (Er:deficit a b c≤expected a b c)
    (budget:c*deficit a b c≤expected a b c*L a b)
    (E0:0<deficit a b c)(edge:L a b+5≤c)
    (ok:FAHall2039.qrNativeCycleSummedScan2039 b (L a b) (deficit a b c) c (expected a b c) t k=true)
    (geometry:¬GridSpan a b c (expected a b c)→
      QRNativeSummedSamePeakOutput2039 a b c (expected a b c) t k) :
    GridSpan a b c (expected a b c) := by
  classical
  by_contra bad
  exact reject_qr_native_summed_same_peak2039 ha ab hr rb cr ar br ht ta tb tr tg
    width mass minimal rL room Er budget E0 rfl edge bad ok (geometry bad)

#print axioms reject_qr_native_summed_same_peak2039
#print axioms grid_of_qr_native_summed_same_peak2039
end RectangularH3.DotFiniteNarrow2039

