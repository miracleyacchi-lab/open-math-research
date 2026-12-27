import U5ActualLow192PairGridWithTheVerifiedOriginalSharpPriceDec27
import SlimFifthDegree13ArithmeticDec27
import U5Original25CacheLowDegreePhaseAndPhysicalFrameOnActual395Dec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2800000
variable {a b c : ℕ}


theorem splitCost28 {a b t m d D : ℕ}
    (hb : 192≤b) (ha : 13≤a) (hd : 8≤d) (g : 10≤d ∨ 232≤b)
    (h : 2*m=b+D) (sm : D<14) (delta : d≤D+1)
    (wide : a+t≤3*d+5) : H3Split28.Fits a b t m D := by
  have top : max (a+b-2+t-b-D) (2*m+2-b) ≤ 2*D+6 := by omega
  have bot : 7≤D := by omega
  have bound : 4*D*(2*D+6)+(m+2*(2*b+t+a)+2) ≤ 2*D*m := by
    interval_cases D <;> omega
  exact ⟨by omega,le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ top) _) bound⟩

theorem lowRatio28 {a b t d : ℕ} (ha : 13≤a) (hb : 192≤b)
    (hd : 8≤d) (g : 2*d≤t) (wide : a+t≤3*d+5)
    (hh : a*d*(2*b+(2*a+t-4))<a*b*t+2*(2*b+(2*a+t-4))) :
    10≤d ∨ 232≤b := by
  by_contra! bad
  have big : 304≤d*(2*a+t-4) :=
    Nat.mul_le_mul hd (by omega : 38≤2*a+t-4)
  have u:=Nat.mul_le_mul_left a big
  by_cases e : d=8
  · have v:=Nat.mul_le_mul_left (a*b) (show t≤2*d by omega)
    have bound : 2*(2*b+(2*a+t-4))≤1030 := by omega
    nlinarith only [hh,u,v,bound,ha]
  have big' : 360≤d*(2*a+t-4) := Nat.mul_le_mul (by omega : 9≤d) (by omega : 40≤2*a+t-4)
  have u':=Nat.mul_le_mul_left a big'
  have v:=Nat.mul_le_mul_left (a*b) (show t≤2*d+1 by omega)
  have bound : 2*(2*b+(2*a+t-4))≤1030 := by omega
  have z:=Nat.mul_le_mul_left a (show b≤231 by omega)
  nlinarith only [hh,u',v,bound,z,ha]

theorem lowWide28 (ha : 13≤a) (ua : a≤24) (hb' : 192≤b)
    (lo : L a b+13≤c) (small : 2*(expected a b c/a)-b<14) :
    pairScope28 a b c ∨ H3Split28.Ready a b c := by
  have hb:100≤b:=by omega
  let t:=c-L a b
  let W:=a+b-2+c
  let r:=expected a b c
  let m:=r/a
  let d:=2*r/a-b
  let k:=cap28 a b c
  let sig:=r*W-a*b*c
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have tl : 13≤t := by unfold t;omega
  have ap : 0<a := by omega
  have wp : 0<W := by unfold W;omega
  have wt : W+t=2*c := by unfold W;omega
  obtain ⟨bot,top⟩ := native_rank_slack_738 a b c (by omega) (by omega)
  change a*b*c≤r*W at bot
  change r*W<a*b*c+W at top
  have low : b+5≤2*r/a := by
    have u:=Nat.mul_le_mul_left b tl
    have y:=Nat.mul_le_mul_left (t-13) hb
    rw [Nat.mul_comm _ b,Nat.mul_sub b t 13] at y
    have bt : 5*W≤b*t := by unfold W;omega
    rw [Nat.le_div_iff_mul_le ap]
    apply Nat.le_of_mul_le_mul_right _ wp
    nlinarith only [bot,Nat.mul_le_mul_left a bt,congrArg (fun z:ℕ=>a*b*z) wt]
  have hi : 4*r<a*(2*b+t)+4 := by
    have eq : a*(2*b+t)*W=4*(a*b*c)+a*t*(2*a+t-4) := by
      have l : W=2*b+(2*a+t-4) := by unfold W;omega
      nlinarith only [congrArg (fun z:ℕ=>a*b*z) wt,congrArg (fun z:ℕ=>a*t*z) l]
    apply Nat.lt_of_mul_lt_mul_right (a:=W)
    nlinarith only [top,eq,Nat.zero_le (a*t*(2*a+t-4))]
  have du : 2*(2*r/a)≤2*b+t := by
    by_contra! bad
    have v:=Nat.mul_le_mul_left a (show 2*b+t+1≤2*(2*r/a) by omega)
    nlinarith only [v,hi,ha,Nat.div_mul_le_self (2*r) a]
  have ml : 2*m≤2*r/a := by
    rw [Nat.le_div_iff_mul_le ap]
    unfold m
    nlinarith only [Nat.div_mul_le_self r a]
  have mu : 2*r/a≤2*m+1 := by
    by_contra! bad
    have u:=Nat.mul_le_mul_right a (show 2*m+2≤2*r/a by omega)
    have y : r<(m+1)*a := (Nat.div_lt_iff_lt_mul ap).mp (Nat.lt_succ_self _)
    nlinarith only [u,y,Nat.div_mul_le_self (2*r) a]
  have eq : 2*r/a=b+d ∧ k=d+1 := by
    change _ ∧ 2*r/a+1-b=d+1
    unfold d
    omega
  let D:=2*m-b
  change D<14 at small
  have hD : 2*m=b+D := by unfold D;omega
  have wide:=hb
  have price13:=(degree13 ha (show 0<b by omega) hc (show expected a b c=r from rfl)
    (show r/a=m from rfl)).1
  have lt : b*t<(D+2)*W := by
    have z := Nat.mul_le_mul_right W (show 2*m+2 ≤ b+(D+2) by omega)
    rw [Nat.add_mul b] at z
    change b*t+b*W < (2*m+2)*W at price13
    omega
  have tu : t≤D+32 := by
    by_contra! y
    have h : b*t<2*b*(D+2)+15*(2*a+t-4) := by
      have w : W=2*b+(2*a+t-4) := by unfold W;omega
      rw [w,Nat.mul_add,Nat.mul_comm (D+2) (2*b)] at lt
      exact lt.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : D+2≤15)) _)
    have h2 := Nat.mul_le_mul_right (t-(D+33)) wide
    rw [Nat.mul_sub 100,Nat.mul_sub b,Nat.mul_add b D,Nat.mul_add 100 D] at h2
    have h3 := Nat.mul_le_mul_left b (show D+33≤t by omega)
    rw [Nat.mul_add] at h3
    have h4 := Nat.mul_le_mul_left b (show D≤13 by omega)
    rw [Nat.mul_add, Nat.mul_assoc 2 b D] at h
    omega
  by_cases room : 3*k+1≤c-b
  · left
    have cost : 52*a+13*(m-52)≤r := by
      have h:=Nat.mul_le_mul_left (m-52) ha
      have e:=congrArg (fun v:ℕ=>v*a) (Nat.sub_add_cancel (show 52≤m by omega))
      have u : m*a≤r := Nat.div_mul_le_self r a
      rw [Nat.add_mul] at e
      rw [Nat.mul_comm 13]
      omega
    have flow : 2*b+t+a≤m*d := by
      by_cases h : 6≤d
      · have u:=Nat.mul_le_mul_left m h
        omega
      have u:=Nat.mul_le_mul_left m (show 5≤d by omega)
      have y:=lt.trans_le (Nat.mul_le_mul_right W (show D+2≤7 by omega))
      have v:=Nat.mul_le_mul_right (t-13) hb
      rw [Nat.mul_sub 100 t 13, Nat.mul_sub b t 13] at v
      unfold W at y
      omega
    have cell : r-b-d≤(b-(m+1))*(c-b-k) := by
      let q:=b-(m+1)
      let v:=t-d-3
      have e : c-b-k=a+v := by unfold v;omega
      have f : 2*b+t≤4*q+(16+4*v) := by unfold q v;omega
      have h:=Nat.mul_le_mul_left a f
      have j:=Nat.mul_le_mul_right v (show a≤q by unfold q;omega)
      have i : 16*a+4≤4*b := by omega
      change r-b-d≤q*(c-b-k)
      rw [e]
      nlinarith only [hi,h,j,i,show r-b-d+b+d≤r by omega]
    have cash : 2*(m+1)+(c-b-d-1)*15+(sig/a+1)≤r-b-k := by
      have h : sig<W := by unfold sig;omega
      have e:=Nat.mul_le_mul_left (sig/a) ha
      have := Nat.div_mul_le_self sig a
      unfold W at h
      unfold t at *
      omega
    exact ⟨ha,by omega,by omega,small,show 2≤d by omega,show k≤15 by omega,
      show 3*k+2≤m by omega,room,flow,cell,cash⟩
  right
  have wide : a+t≤3*d+5 := by omega
  have dh : 8≤d := by omega
  have eqW : W=2*b+(2*a+t-4) := by unfold W;omega
  have ratio : a*d*W<a*b*t+2*W := by
    have y:=Nat.div_mul_le_self (2*r) a
    rw [eq.1] at y
    nlinarith only [Nat.mul_le_mul_right W y,top,congrArg (fun z:ℕ=>a*b*z) wt]
  rw [eqW] at ratio
  have y:=lowRatio28 ha hb' dh (by omega) wide ratio
  have hfit:=splitCost28 hb' ha dh y hD small (by omega) wide
  exact ⟨ha,by omega,by omega,by omega,show 100*t≤43*b by omega,show 2≤D by omega,hfit⟩

theorem lowWideLongGridAtActual192Dec27 (ha : 13≤a) (ua : a≤24) (hb : 192≤b)
  (lo : L a b+13≤c) (small : 2*(expected a b c/a)-b<14)
  (e : 3*b<deficit a b c) : GridSpan a b c (expected a b c) := by
 rcases lowWide28 ha ua hb lo small with v|v
 · exact pairGrid28 v
 exact H3Split28.grid v e
#print axioms lowWideLongGridAtActual192Dec27
end RectangularH3.V24Central
