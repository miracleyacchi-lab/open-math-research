import FiniteQRAlwaysScalar2039
import FiniteQR49LossCast2039
import FiniteStrong49FromPeak2039V5
import QRLoss49FromOriginalMxV4_2039
import QRTerminalB2Min2039
import QRActualSamePeakPositiveGAndDimV3_2039

/- SOURCE ONLY: consumes an actual single same-peak profile and its actual
   B1/terminal-overlap B2 bounds, using strong (49) for high w and original live-H
   constant-loss (49) for low w. No bank or geometric output is manufactured.
   Existing strong49 V5 is accepted; low-loss and always-delta arithmetic
   are separate candidate dependencies until exact strict/type/K. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.DotFiniteNarrow2039
open Matrix MvPolynomial
open RectangularH3.AppendixV
open RectangularH3.PaperPencil

/-- The literal actual common profile and remaining exact geometry
    obligations at one failed GridSpan. B1 and B2 are both inequalities
    for this single p,w, not independently chosen peaks. -/
def QRActualSamePeakOutput2039 (a b c r t k : ℕ) : Prop :=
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
    (1+r*w-c*p)+k*(a+b-2-w)*(p-w)≤p*(a*b-r-p)+B1 k w (p-w) ∧
    (1+r*w-c*p)+k*(a+b-2-w)*(p-w)≤p*(a*b-r-p)+FAHall2039.qrTerminalB2_2039 k t (p-w)

/-- Actual same-peak geometric data imply the weaker sufficient scalar
    record. The low-weight loss is exactly t−2 because the marked-row
    width bound forces b−1−(L−w)=0 in that branch. -/
theorem qr_always_record_of_same_peak2039 {a b c r t k : ℕ}
    (ha : 7≤a) (ab : a≤b) (hr : 0<r) (rb : r≤a*b) (cr : c≤r)
    (ar : a≤r) (br : b≤r)
    (ht : 2≤t) (ta : t≤a) (tb : t≤b) (tr : t≤r)
    (tg : 2*(t-1)≤a-1)
    (hk : 2≤k) (terminalGate : (t-2)*(2*k-3)≤(a*b-r)+2-2*(a+b-2))
    (width : a+b-2≤a*b-r)
    (mass : a*b-r≤t*(a+b-2-t+1))
    (minimal : ∀j,0<j→j<t→j*(a+b-2-j+1)<a*b-r)
    (rL : t+2≤a+b) (room : a*b-r+(t+1)≤r)
    (Er : a*b-r≤r) (budget : c*(a*b-r)≤r*(a+b-2))
    (E0 : 0<a*b-r) (top : r=expected a b c) (edge : a+b-2+5≤c)
    (bad : ¬GridSpan a b c r)
    (data : QRActualSamePeakOutput2039 a b c r t k) :
    QRAlwaysRecord2039 b (a+b-2) (a*b-r) c r t k := by
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,arm,hB1,hB2⟩ := data
  obtain ⟨hw,hwp,dim⟩:=qrActualSamePeakPositiveGAndDim2039 hr rb cr
    (by omega : 0<t) ta tb width mass minimal rL room bad mx pc wp pe fix cap peak ub att Er budget
  let l := a+b-2
  let E := a*b-r
  let g := p-w
  let D := 1+r*w-c*p
  have hg : 0<g := by dsimp only [g];omega
  have gp : w+g=p := Nat.add_sub_of_le wp
  have pe' : w+g≤E := by rw [gp];exact pe
  have nat49 : w<l ∧
      D+g*((l-FAHall2039.alwaysDelta2039 b (l-w) t)-w)≤w*(E-p) := by
    by_cases high : 2*(t-1)≤w
    · have s := fb_strong49_samePeak_withoutOffer2039
        (τ:=t) (h:=t-1) hr rb cr ar br (by omega) ta tb (by omega)
        (by omega) (by omega) (by omega) width mass rL room bad mx
        pc wp pe fix cap peak ub att Er budget E0 top ha ab edge high
      change w<l ∧ D+g*(l-w)≤w*(E-p) at s
      refine ⟨s.1,?_⟩
      have sub : (l-FAHall2039.alwaysDelta2039 b (l-w) t)-w≤l-w :=
        Nat.sub_le_sub_right (Nat.sub_le _ _) _
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left g sub) D).trans s.2
    · have loss : FAHall2039.alwaysDelta2039 b (l-w) t=t-2 := by
        unfold FAHall2039.alwaysDelta2039 l
        omega
      have s:=qrLoss49FromOriginalMx2039 hr rb cr
        (by omega : 0<t) ta tb mass minimal rL room bad mx pc wp pe fix
        cap peak ub att Er budget
      change w<l ∧ D+g*((l-(t-2))-w)≤w*(E-p) at s
      rw [loss]
      exact s
  have signed49 := signed49_of_same_peak_nat_loss2039
    (l:=l) (E:=E) (w:=w) (p:=p) (D:=D)
    (δ:=FAHall2039.alwaysDelta2039 b (l-w) t) wp pe nat49.2
  have cost : 1+r*w≤D+c*(w+g) := by
    rw [gp]
    dsimp only [D]
    omega
  have h1 : D+k*(l-w)*g≤(w+g)*(E-(w+g))+B1 k w g := by
    rw [gp]
    exact hB1
  have h2 : D+k*(l-w)*g≤(w+g)*(E-(w+g))+FAHall2039.qrTerminalB2_2039 k t g := by
    rw [gp]
    exact hB2
  have h50 := FAHall2039.qrTerminalB2Combine2039 ht hk arm terminalGate h1 h2
  exact ⟨w,g,D,hw,nat49.1,hg,pe',cost,dim,arm,signed49,h50⟩

/-- Direct original GridSpan endpoint conditional on actual all-q/B1/B2
    producer at this same profile. All numerical mass/terminal conditions
    and the old scan plus new prefix/fallback must be supplied literally. -/
theorem grid_of_qr_actual_same_peak2039 {a b c t k : ℕ}
    (ha : 7≤a) (ab : a≤b)
    (hr : 0<expected a b c) (rb : expected a b c≤a*b)
    (cr : c≤expected a b c) (ar : a≤expected a b c) (br : b≤expected a b c)
    (ht : 2≤t) (ta : t≤a) (tb : t≤b) (tr : t≤expected a b c)
    (tg : 2*(t-1)≤a-1) (kg : 2*(k-1)≤a-1)
    (hk : 2≤k) (terminalGate : (t-2)*(2*k-3)≤deficit a b c+2-2*L a b)
    (width : L a b≤deficit a b c)
    (mass : deficit a b c≤t*(L a b-t+1))
    (minimal : ∀j,0<j→j<t→j*(L a b-j+1)<deficit a b c)
    (rL : t+2≤a+b) (room : deficit a b c+(t+1)≤expected a b c)
    (Er : deficit a b c≤expected a b c)
    (budget : c*deficit a b c≤expected a b c*L a b)
    (E0 : 0<deficit a b c) (edge : L a b+5≤c)
    (test : QRAlwaysTest2039 b (L a b) (deficit a b c) c (expected a b c) t k)
    (geometry : ¬GridSpan a b c (expected a b c) →
      QRActualSamePeakOutput2039 a b c (expected a b c) t k) :
    GridSpan a b c (expected a b c) := by
  apply grid_of_qr_always_scalar2039 (by omega) ab kg test
  intro bad
  exact qr_always_record_of_same_peak2039 ha ab hr rb cr ar br ht ta tb tr tg hk terminalGate
    width mass minimal rL room Er budget E0 rfl edge bad (geometry bad)

#print axioms qr_always_record_of_same_peak2039
#print axioms grid_of_qr_actual_same_peak2039
end RectangularH3.DotFiniteNarrow2039

