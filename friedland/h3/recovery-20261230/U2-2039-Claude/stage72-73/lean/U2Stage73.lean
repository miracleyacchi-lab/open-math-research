import U2Lower72
import U2Stage71
open RectangularH3.SmallW.Raw RectangularH3.PaperPencil RectangularH3.SharedSpine RectangularH3.ThirdV
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.SmallW.Raw.SharedBB
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
variable {a b c h e p g l d r:ℕ}

theorem lower73 (hb:96≤b) (hl:l=b+5) (eq:e=l+d) (lo:l≤d+1) (up:d≤l+5)
    (bound:37*(l+3-d)+40≤l) (sum:r+e=7*b)
    (cost:c*e≤r*l) (hc:h+c=r) (hg:0<g) (gp:g≤p) (gd:g≤d) (pc:p≤c) (pe:p≤e) (room:p-g≤l)
    (high:1+h*p-r*g≤p*(d-g)):
    Margin p g (l-(p-g)) e (1+h*p-r*g) (37*(l+3-d)):=by
  have low:1+r*(p-g)≤1+h*p-r*g+c*p:=by
    have t:=congrArg (fun x=>x*p) hc
    have y:=Nat.mul_le_mul_left r gp
    rw [Nat.mul_sub]
    simp only [add_mul] at t
    omega
  have pos:1≤l-(p-g):=by
    by_contra bad
    have pg:p-g=l:=by omega
    have y:=high.trans (Nat.mul_le_mul_right (d-g) pc)
    rw [pg] at low
    rw [show e=p+(d-g) by omega,Nat.mul_add] at cost
    omega
  intro t H z th tp dz
  generalize hD:1+h*p-r*g=D at low ⊢
  generalize hm:l-(p-g)=m at pos dz
  generalize hs:37*(l+3-d)=s at bound ⊢
  zify [pe,tp] at cost ⊢
  have low':1+(r:ℤ)*(p-g)≤D+(c:ℤ)*p:=by
    zify [gp] at low
    exact low
  exact margin72 (u:=(e:ℤ)-2*l) (m:=m) (by omega) (by omega) (by omega)
    (by omega) (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) cost low'

theorem seven73 (st:Strict 7 b c) (hb:96≤b)
    (lo:2*b+9≤deficit 7 b c) (hi:deficit 7 b c≤2*b+15)
    (pay:37*(2*b+13-deficit 7 b c)+35≤b):
    GridSpan 7 b c (expected 7 b c):=by
  have hl:L 7 b=b+5:=by unfold L;omega
  have eq:deficit 7 b c=L 7 b+(deficit 7 b c-L 7 b):=by omega
  obtain ⟨vol,cost,_⟩:=Reduction980.volume (c:=c) st.first st.ordered₁ (by omega)
  exact grid67 (by omega) (by omega) (by omega) (by omega) eq vol cost
    (tests7Of Cert.answerBB77001) (lower73 hb hl eq (by omega) (by omega) (by omega) vol cost)

def finite73 (a b c:ℕ):Prop:=
  finite71 a b c ∧ (a=7→96≤b→
    (deficit a b c=2*b+9 ∧ b≤182) ∨
    (deficit a b c=2*b+10 ∧ b≤145) ∨
    (deficit a b c=2*b+11 ∧ b≤108))

theorem finiteStep73 (st:Strict a b c) (old:finite71 a b c)
    (bad:¬GridSpan a b c (expected a b c)):finite73 a b c:=by
  refine ⟨old,?_⟩
  rintro rfl hb
  obtain ⟨_,lo,hi⟩:=old.2.1 rfl hb
  have no:¬37*(2*b+13-deficit 7 b c)+35≤b:=fun pay=>bad (seven73 st hb lo hi pay)
  omega

theorem target73 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base large71) ∧ secondPort1113 (onBand base finite73):=
  target71.trans (and_congr Iff.rfl
    (step71 (fun _ _ _ h=>h.1) (fun st old _=>finiteStep73 st old)))
#print axioms lower73
#print axioms seven73
#check target73
#print axioms target73
end RectangularH3.U2Jan
