import QRActualNativeJointRowSupplyV10_2039
import QRActualTerminalArmBound2039
import FBStrong50FullRosterSelectedV7_2039
import QRLoss49FromOriginalMxV4_2039

/- SOURCE ONLY split of already required final same-profile proof.
   All dependencies now actual: native joint row+lambda, terminal arm,
   full/low cycle 50, and strict w<L from low49. Literal loss is exactly
   nativeCycleLoss's Nat definition, independent of pending B2/scan.
   No new maximum, no new rank witness, same original physical orbit. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.DotFiniteNarrow2039
open Matrix Module LinearMap MvPolynomial RectangularH3.PaperPencil
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

theorem qrActualNativeArmCycleOfOffer2039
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
    let loss := if 2*(k-1)≤w then 0 else (k-1)-(w/2-(k%2)*((w/2)%2))
    w<a+b-2 ∧ p-w≤(t-1)*w ∧
      1+r*w-c*p+k*(a+b-2-w-loss)*(p-w)≤p*(a*b-r-p) := by
  classical
  intro loss
  have ht0:0<t:=lt_of_lt_of_le (by decide:0<2) ht
  have wL: w<a+b-2:=(qrLoss49FromOriginalMx2039 hr rb cr ht0 ta tb mass minimal
    rL room bad mx pc wp pe fix cap peak ub att Er budget).1
  let E:=a*b-r
  let D:=1+r*w-c*p
  obtain ⟨_,Z,Owner,_,_,dimZ,_,inc,dimOwner,terminal,_⟩:=
    qrActualNativeJointRowSupply2039 hr rb cr ht0 ta tb mass rL room bad
      mx pc wp pe fix cap peak ub att mark offer
      (1:MvPolynomial (QRFullJointOutput2039 E p D (Fin k) (Fin (a-k)) (Fin (b-k))) ℂ) (by simp)
  have arm:p-w≤(t-1)*w:=
    FAHall2039.qrTerminalOwnerArmBound2039 ht0 tr wp Z Owner dimZ inc dimOwner terminal
  have hNative:D+k*(a+b-2-w-loss)*(p-w)≤p*(E-p):=by
    cases k with
    | zero => exact False.elim (lt_irrefl (0:ℕ) (lt_of_lt_of_le ht0 tk))
    | succ h =>
      by_cases big:2*h≤w
      · have high:=fbStrong50FullRoster2039 hr rb cr br ka kb bad mx pc wp pe fix
          cap peak ub att E0 top ha ab edge big wL mark offer
        simpa [D,E,loss,big] using high
      · have small:w<2*h:=by omega
        have len':2*(h+1)-3+h≤a+b-2:=len
        have low:=fbFlexibleCycle704_2039 hr rb cr br ka kb bad mx pc wp pe fix
          cap peak ub att E0 top ha ab edge small len' mark offer
        simpa [D,E,loss,RectangularH3.Bank29.count30,big] using low
  exact ⟨wL,arm,hNative⟩


#print axioms qrActualNativeArmCycleOfOffer2039
end
end RectangularH3.DotFiniteNarrow2039
