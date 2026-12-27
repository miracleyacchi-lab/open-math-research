import U5V24AuthenticAbbreviationAttributesFor562OriginalValuesDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2800000
variable {a b c : ℕ}

/-- The four-recipient placement covers the whole low strip, including
the offsets where the two-recipient flux estimate is insufficient. -/
theorem lowUniform28 (ha : 13≤a) (ua : a≤24) (hb : 100≤b)
    (lo : L a b+5≤c) (up : c≤L a b+12) : lowScope28 a b c := by
  let t:=c-L a b
  let W:=a+b-2+c
  let r:=expected a b c
  let m:=r/a
  let d:=2*r/a-b
  let k:=cap28 a b c
  let sig:=r*W-a*b*c
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have tl : 5≤t := by unfold t;omega
  have tu : t≤12 := by unfold t;omega
  have ap : 0<a := by omega
  have wp : 0<W := by unfold W;omega
  have wt : W+t=2*c := by unfold W;omega
  obtain ⟨bot,top⟩ := native_rank_slack_738 a b c (by omega) (by omega)
  change a*b*c≤r*W at bot
  change r*W<a*b*c+W at top
  have low : b+2≤2*r/a := by
    have u:=Nat.mul_le_mul_left b tl
    have y:=Nat.mul_le_mul_left (t-5) hb
    rw [Nat.mul_comm _ b,Nat.mul_sub b t 5] at y
    have bt : 2*W≤b*t := by unfold W;omega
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
  have cost : 13*m≤r := by
    have u:=Nat.mul_le_mul_left m ha
    exact le_trans (by rw [Nat.mul_comm 13];exact u) (Nat.div_mul_le_self r a)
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
  have cash : 4*(m+1)+(c-b-d-1)*k+(sig/a+1)≤r-b-k := by
    have h : sig<W := by unfold sig;omega
    have e:=Nat.mul_le_mul_left (sig/a) ha
    have := Nat.div_mul_le_self sig a
    have y:=Nat.mul_le_mul (show c-b-d-1≤31 by omega) (show k≤7 by omega)
    unfold W at h
    omega
  have u:=Nat.mul_le_mul_left m (show 2≤d by omega)
  exact ⟨ha,by omega,lo,show 2≤d by omega,show k≤15 by omega,
    show 7*k+4≤m by omega,show 3*k+1≤c-b by omega,show 2*b+t+a≤3*(m*d) by omega,cell,cash⟩

#print axioms lowUniform28
end RectangularH3.V24Central
