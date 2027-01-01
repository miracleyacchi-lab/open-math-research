import U2Stage52
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
variable {a b c d l r e j t:ℕ}

def mark53 (e d l:ℕ):ℕ:=if e+1=d*d then d else (e*e-1)/(d*l)

def Can53 (a b l e d r j t:ℕ):Prop:=
  0<j ∧ j+1<a ∧ j+1+t≤r ∧ t≤a-(j+1) ∧
  e≤2*((b-(j+1))+(a-(j+1)-t)) ∧
  (j+1)*e≤r ∧ e*e≤r*min d l ∧
  (e*e≤(j+1)*d*l ∨ (j=d ∧ e+1=d*d)) ∧
  Hall19.Feasible a b (e+t) j

instance decCan53 : Decidable (Can53 a b l e d r j t):=by
  unfold Can53 Hall19.Feasible
  infer_instance

def corr53 (a b l e d r:ℕ):Prop:=
  let k:=max ((e*e+(d*l-1))/(d*l)) ((e*r+(d*(r-e)-1))/(d*(r-e)))
  let t:=(k+(a-2-1))/(a-2)
  let D:=d+(a-2)
  d≤l ∧ 2*e≤r ∧ t*D≤b-k ∧ D+t*d≤b-k
instance decCorr53 : Decidable (corr53 a b l e d r):=by unfold corr53;infer_instance

def covers53 (a b l e d r:ℕ):Bool:=
  let j:=mark53 e d l
  let t:=j*j+2-(e+j)
  decide (Can53 a b l e d r j t) || decide (corr53 a b l e d r)

theorem convert53 (eq:deficit a b c=L a b+d) (hd:2≤d) (ha:5≤a) (ab:a≤b)
    (h:corr53 a b (L a b) (deficit a b c) d (expected a b c)) :
    ThirdV.Corr715 a b (deficit a b c) (expected a b c) d (L a b):=by
  have ll:0<L a b:=by unfold L;omega
  have hi:2*deficit a b c≤expected a b c:=h.2.1
  have div (x y:ℕ) (hy:0<y) : x ⌈/⌉ y=(x+(y-1))/y:=by
    rw [Nat.ceilDiv_eq_add_pred_div,show x+y-1=x+(y-1) by omega]
  unfold ThirdV.Corr715 ThirdV.K715
  rw [div _ (d*L a b) (by positivity),div _ (d*(expected a b c-deficit a b c))
    (Nat.mul_pos (by omega) (by omega))]
  simp only [div _ (a-2) (by omega)]
  exact h

theorem justified53 (st:Strict a b c) (eq:deficit a b c=L a b+d) (hd:2≤d)
    (yes:Can53 a b (L a b) (deficit a b c) d (expected a b c) j t):
    GridSpan a b c (expected a b c):=by
  obtain ⟨hj,ka,kr,tr,sz,wide,rm,pr,fit0⟩:=yes
  have fit:=hall_iff.mp fit0
  rcases pr with pr|⟨rfl,sq⟩
  · exact paid47 st eq (by omega) hj ka kr tr sz fit wide rm pr
  have ab:=st.ordered₁
  obtain ⟨vol,cost,_⟩:=Reduction980.volume (c:=c) st.first ab (by omega)
  have ll:0<L a b:=by have :=st.first;unfold L;omega
  have cr:c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ ll
    exact (Nat.mul_le_mul_left c (show L a b≤deficit a b c by omega)).trans cost
  have hr:0<expected a b c:=by omega
  have rb:expected a b c≤a*b:=by omega
  have room:=rm.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  by_contra bad
  obtain ⟨w,p,wp,pe,wl,cut⟩:=cut46 hr rb cr (by omega) hj ka ab kr tr sz fit cost wide room bad
  exact scalar52 hd eq sq cost wide wp pe wl cut

theorem pass53 (st:Strict a b c) (h:base a b c) (eq:deficit a b c=L a b+d) (hd:2≤d)
    (yes:covers53 a b (L a b) (deficit a b c) d (expected a b c)=true):
    GridSpan a b c (expected a b c):=by
  simp only [covers53,Bool.or_eq_true,decide_eq_true_eq] at yes
  rcases yes with u|v
  · exact justified53 st eq hd u
  have hp:=firstFacts (project h)
  have val:=convert53 eq hd hp.2.1 st.ordered₁ v
  rw [show d=deficit a b c-L a b by omega] at val
  exact (hp.2.2.2.1 ⟨by omega,val⟩).elim
#print axioms justified53
#print axioms pass53
end RectangularH3.U2Jan
