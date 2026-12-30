import FiniteQR49LossCastV3_2039
import FiniteStrong49FromPeak2039V5
import QRLoss49FromOriginalMxV4_2039
import QRActualSamePeakPositiveGAndDimV5_2039

/- SOURCE ONLY: the actual same-peak necessary width/g/cost/signed49
   scalar conditions, independent of the particular (50) counting/test
   route. This is reusable by the new variable-overlap arithmetic
   consumer, rather than silently strengthening its overlap bound. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.DotFiniteNarrow2039
open Matrix MvPolynomial
open RectangularH3.PaperPencil
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

theorem qrActualNative49FromPeak2039
    {a b c r t mu p0 w p:ℕ}
    (ha:7≤a)(ab:a≤b)(hr:0<r)(rb:r≤a*b)(cr:c≤r)(ar:a≤r)(br:b≤r)
    (ht:2≤t)(ta:t≤a)(tb:t≤b)(_tr:t≤r)(tg:2*(t-1)≤a-1)
    (width:a+b-2≤a*b-r)(mass:a*b-r≤t*(a+b-2-t+1))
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
        ((paperRawSubsetPolyP60 a b r j.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx j) :
    let l:=a+b-2;let E:=a*b-r;let g:=p-w;let D:=1+r*w-c*p
    0<w ∧ w<l ∧ 0<g ∧ w+g≤E ∧ 1+r*w≤D+c*(w+g) ∧
    g≤E-l ∧ ((D:ℤ)+g*((l:ℤ)-w-((t-2-(b-1-(l-w)):ℕ):ℤ))≤
      w*((E:ℤ)-(w+g))) := by
  intro l E g D
  obtain ⟨hw,hwp,dim⟩:=qrActualSamePeakPositiveGAndDim2039 hr rb cr
    (by omega : 0<t) ta tb width mass minimal rL room bad mx pc wp pe fix cap peak ub att Er budget
  have hg : 0<g := by dsimp only [g];omega
  have gp : w+g=p := Nat.add_sub_of_le wp
  have pe' : w+g≤E := by rw [gp];exact pe
  have nat49 : w<l ∧
      D+g*((l-(t-2-(b-1-(l-w))))-w)≤w*(E-p) := by
    by_cases high : 2*(t-1)≤w
    · have s := fb_strong49_samePeak_withoutOffer2039
        (τ:=t) (h:=t-1) hr rb cr ar br (by omega) ta tb (by omega)
        (by omega) (by omega) (by omega) width mass rL room bad mx
        pc wp pe fix cap peak ub att Er budget E0 top ha ab edge high
      change w<l ∧ D+g*(l-w)≤w*(E-p) at s
      refine ⟨s.1,?_⟩
      have sub : (l-(t-2-(b-1-(l-w))))-w≤l-w :=
        Nat.sub_le_sub_right (Nat.sub_le _ _) _
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left g sub) D).trans s.2
    · have loss : (t-2-(b-1-(l-w)))=t-2 := by
        unfold l
        omega
      have s:=qrLoss49FromOriginalMx2039 hr rb cr
        (by omega : 0<t) ta tb mass minimal rL room bad mx pc wp pe fix
        cap peak ub att Er budget
      change w<l ∧ D+g*((l-(t-2))-w)≤w*(E-p) at s
      rw [loss]
      exact s
  have signed49 := signed49_of_same_peak_nat_loss2039
    (l:=l) (E:=E) (w:=w) (p:=p) (D:=D)
    (δ:=(t-2-(b-1-(l-w)))) wp pe nat49.2
  have cost : 1+r*w≤D+c*(w+g) := by
    rw [gp]
    dsimp only [D]
    omega
  exact ⟨hw,nat49.1,hg,pe',cost,dim,signed49⟩

#print axioms qrActualNative49FromPeak2039
end RectangularH3.DotFiniteNarrow2039

