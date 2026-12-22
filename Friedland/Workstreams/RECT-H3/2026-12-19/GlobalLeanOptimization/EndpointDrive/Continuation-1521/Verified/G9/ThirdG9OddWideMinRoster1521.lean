import ThirdG9OddWideValid1444

namespace RectangularH3.Backwards107
open scoped Nat

/-- There is no empty, isolated-singleton, or lone-pair roster in the
genuine wide odd branch at the exact critical ceiling. -/
theorem g9_odd_wide_at_least_three1521 {a b c u q v t : ℕ}
    (hR : expected a b c=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2) (hv : (L a b-t+1)/2≤v)
    (ha : 2*t+1≤a) (hab : a≤b) (hL : L a b+2=a+b)
    (hFour : 4*t≤L a b) (hGap : expected a b c+t*(L a b-t+1)=a*b)
    (hOdd : ((t-1)*(L a b-t))%2=1) : 3≤u := by
  let R := expected a b c
  let l := L a b
  change 4*t≤l at hFour
  change l+2=a+b at hL
  change R=u+(t-q)+v*t at hR
  have hlt : t≤l := by omega
  have hq' : q≤t := by omega
  have hpos : 0<R := by
    change R=u+(t-q)+v*t at hR
    omega
  have hden : 0<l+c := by omega
  have hDenEq : a+b+c-2=l+c := by omega
  have hc0 : 0<c := by omega
  have hCeil : (R-1)*(l+c)<a*b*c := by
    by_contra hn
    have hh : a*b*c≤(l+c)*(R-1) := by rw [Nat.mul_comm (l+c) (R-1)]; omega
    have hbad : a*b*c ⌈/⌉ (l+c) ≤ R-1 := (_root_.ceilDiv_le_iff_le_mul hden).2 hh
    have he : R = a*b*c ⌈/⌉ (l+c) := by
      change expected a b c = _
      unfold expected
      rw [hDenEq]
    rw [←he] at hbad
    omega
  have htEven : t%2=0 := by
    by_contra hf
    have hh : (t-1)%2=0 := by omega
    rw [Nat.mul_mod,hh] at hOdd
    simp at hOdd
  have hwEven : (l-t+1)%2=0 := by
    by_contra hf
    have hh : (l-t)%2=0 := by omega
    change ((t-1)*(l-t))%2=1 at hOdd
    rw [Nat.mul_mod,hh] at hOdd
    simp at hOdd
  have hv2 : l-t+1≤2*v := by
    change (l-t+1)/2≤v at hv
    omega
  have hCeilZ : ((R:ℤ)-1)*((l:ℤ)+c)<(a:ℤ)*b*c := by
    have hh : (((R-1)*(l+c):ℕ):ℤ)<((a*b*c:ℕ):ℤ) := by exact_mod_cast hCeil
    push_cast [Nat.cast_sub (by omega : 1≤R)] at hh
    exact hh
  have hGapZ : (R:ℤ)+t*((l:ℤ)-t+1)=(a:ℤ)*b := by
    have hh := congrArg (fun n : ℕ => (n:ℤ)) hGap
    change (((R+t*(l-t+1):ℕ):ℤ))=((a*b:ℕ):ℤ) at hh
    push_cast [Nat.cast_sub hlt] at hh
    exact hh
  have hRosterZ : (R:ℤ)=(t:ℤ)*c-(((t:ℤ)-1)*u+q) := by
    have hh := congrArg (fun n : ℕ => (n:ℤ)) hR
    change (R:ℤ)=((u+(t-q)+v*t:ℕ):ℤ) at hh
    push_cast [Nat.cast_sub hq'] at hh
    have hcz : (c:ℤ)=u+1+v := by exact_mod_cast hc
    rw [hcz]
    nlinarith only [hh]
  let F : ℤ := (t:ℤ)*((t:ℤ)-1)-1
  let B : ℤ := ((t:ℤ)-1)*u+q
  have hBound : F*(c:ℤ)<(B+1)*l := by
    rw [←hGapZ,hRosterZ] at hCeilZ
    dsimp [F,B]
    nlinarith only [hCeilZ]
  have htZ : (6:ℤ)≤t := by exact_mod_cast ht
  have hqZ : (q:ℤ)≤t-2 := by omega
  have hlZ : 0<(l:ℤ) := by omega
  have hFpos : 0<F := by
    dsimp [F]
    have hh := mul_nonneg (show 0≤(t:ℤ)-6 by omega) (show 0≤(t:ℤ)-1 by omega)
    nlinarith only [hh,htZ]
  have hc8 : 3*(l:ℤ)<8*(c:ℤ) := by omega
  have hProd := mul_lt_mul_of_pos_right hc8 hFpos
  by_contra hU
  have hu2 : u≤2 := by omega
  by_cases hU1 : u≤1
  · have hB : B+1≤2*((t:ℤ)-1) := by
      dsimp [B]
      have hh := mul_nonneg (show 0≤(t:ℤ)-1 by omega) (show 0≤1-(u:ℤ) by omega)
      nlinarith only [hh,hqZ]
    have hF : 16*((t:ℤ)-1)≤3*F := by
      dsimp [F]
      have hh := mul_nonneg (show 0≤(t:ℤ)-6 by omega) (show 0≤(t:ℤ)-1 by omega)
      nlinarith only [hh,htZ]
    have hx := mul_le_mul_of_nonneg_right hB hlZ.le
    have hy := mul_le_mul_of_nonneg_right hF hlZ.le
    nlinarith only [hBound,hProd,hx,hy]
  have hu : u=2 := by omega
  subst u
  have hB : B+1≤3*((t:ℤ)-1) := by dsimp [B]; omega
  by_cases ht10 : 10≤t
  · have hF : 24*((t:ℤ)-1)≤3*F := by
      dsimp [F]
      have hh := mul_nonneg (show 0≤(t:ℤ)-10 by omega) (show 0≤(t:ℤ)-1 by omega)
      have hz : (10:ℤ)≤t := by exact_mod_cast ht10
      nlinarith only [hh,hz]
    have hx := mul_le_mul_of_nonneg_right hB hlZ.le
    have hy := mul_le_mul_of_nonneg_right hF hlZ.le
    nlinarith only [hBound,hProd,hx,hy]
  have hsmall : t=6 ∨ t=8 := by omega
  rcases hsmall with h6|h8
  · subst t
    have hc2 : (l:ℤ)+1≤2*(c:ℤ) := by omega
    have hh : 29*(c:ℤ)<(11+(q:ℤ))*l := by
      dsimp [F,B] at hBound
      linarith only [hBound]
    have hq4 : q=4 := by
      by_contra hneq
      have hx : (q:ℤ)≤3 := by omega
      have hy := mul_le_mul_of_nonneg_right hx hlZ.le
      linarith only [hh,hy,hc2,hlZ]
    subst q
    have hh' : 29*(c:ℤ)<15*(l:ℤ) := by norm_num at hh ⊢; exact hh
    have hl29 : 29<(l:ℤ) := by linarith only [hc2,hh']
    have hmn : ((a:ℤ)-6)*((b:ℤ)-6)=6*(c:ℤ)-20 := by
      have hnL : (l:ℤ)+2=a+b := by omega
      norm_num at hGapZ hRosterZ
      nlinarith only [hGapZ,hRosterZ,hnL]
    have hmnLo := mul_nonneg (show 0≤(a:ℤ)-13 by omega) (show 0≤(b:ℤ)-13 by omega)
    have hnL : (l:ℤ)+2=a+b := by omega
    nlinarith only [hmn,hmnLo,hnL,hh',hl29]
  · subst t
    have hc2 : (l:ℤ)-1≤2*(c:ℤ) := by omega
    have hl32 : (32:ℤ)≤l := by omega
    have hx := mul_le_mul_of_nonneg_right hB hlZ.le
    dsimp [F] at hBound
    norm_num at hx hBound
    linarith only [hBound,hx,hc2,hl32]

/-- Exact same region as the accepted hit; the bin-count premise is now
derived from the exact rank, not imported as a separate hypothesis. -/
def thirdG9OddWideHitNoMin1521 (a b c : ℕ) : Prop :=
  ∃ u q v t : ℕ,
    expected a b c = u+(t-q)+v*t ∧ c=u+1+v ∧
    6≤t ∧ 1≤q ∧ q≤t-2 ∧ (L a b-t+1)/2≤v ∧
    2*t+1≤a ∧ a≤b ∧ t≤expected a b c ∧ L a b+2=a+b ∧
    4*t≤L a b ∧ expected a b c+t*(L a b-t+1)=a*b ∧
    a*b*c≤expected a b c*(L a b+c) ∧ ((t-1)*(L a b-t))%2=1 ∧ u%2=0

theorem thirdG9OddWideHitNoMin_iff1521 (a b c : ℕ) :
    thirdG9OddWideHitNoMin1521 a b c ↔ thirdG9OddWideHit1444 a b c := by
  constructor
  · rintro ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCritical,hOdd,hu⟩
    have hm := g9_odd_wide_at_least_three1521 hR hc ht hq hqt hv ha hab hL hFour hGap hOdd
    exact ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCritical,hOdd,hu,by omega⟩
  · rintro ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCritical,hOdd,hu,_⟩
    exact ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCritical,hOdd,hu⟩

theorem valid_third_g9_odd_wide_no_min1521 {a b c : ℕ} (hs : Strict a b c)
    (h : thirdG9OddWideHitNoMin1521 a b c) : GridSpan a b c (expected a b c) :=
  valid_third_g9_odd_wide1444 hs ((thirdG9OddWideHitNoMin_iff1521 a b c).mp h)

end RectangularH3.Backwards107
