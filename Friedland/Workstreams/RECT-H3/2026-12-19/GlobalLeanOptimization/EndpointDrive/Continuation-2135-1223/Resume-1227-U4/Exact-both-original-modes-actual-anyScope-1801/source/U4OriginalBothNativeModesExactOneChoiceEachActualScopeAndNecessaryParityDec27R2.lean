import U4OriginalV24BothGenuinePhysicalParityAndSliceModesOnTheActualTwoPrefixesDec27
import ActualLiteral679FA47TrueNineUpperAndShortFiveDegreeFourteenDec26
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000

/-- Choose the maximal actual volume that can satisfy the original parity bill.
There is no table and no bound on the axes or number of marks. -/
def largestParityDeficitDec27 (l r c : ℕ) : ℕ :=
  let m := r*l/c
  if l%2=0 then m-m%2 else m

def bestParityDec27 (a b c r : ℕ) : Prop :=
  let l := L a b
  let e := largestParityDeficitDec27 l r c
  let lo := e/l-1
  let hi := (e+2*l+(r*l-c*e)-1)/l
  let p := min lo (a-2*hi)
  Parity a b c r e lo hi p

/-- Exact decision reduction for all original parity certificates. Maximise the
admissible parity deficit, maximise lo, minimise hi, then maximise p.
The original physical Grid provider is unchanged. -/
theorem original_parity_certificate_iff_unique_best_choice_dec27
 {a b c r:ℕ} :
 (∃ e lo hi p, Parity a b c r e lo hi p) ↔ bestParityDec27 a b c r := by
 constructor
 · rintro ⟨e,lo,hi,p,h⟩
   obtain ⟨hc,ha,ab,pp,pl,room,vol,rank,par,bot,top,cap⟩:=h
   let l:=L a b
   let m:=r*l/c
   let f:=largestParityDeficitDec27 l r c
   let x:=f+2*l+(r*l-c*f)
   let u:=f/l-1
   let v:=(x-1)/l
   let z:=min u (a-2*v)
   have cp:0<c:=by omega
   have lp:0<l:=by unfold l L;omega
   change c*e≤r*l at rank
   change l%2=1 ∨ e%2=0 at par
   change (lo+1)*l≤e at bot
   change e+2*l+(r*l-c*e)≤(hi+1)*l at top
   change hi*(hi-1)+2*l≤p*(p-1)+lo*(lo-1) at cap
   have me:e≤m:=by unfold m;rw[Nat.le_div_iff_mul_le cp];simpa only [Nat.mul_comm] using rank
   have fm:f≤m:=by
     unfold f largestParityDeficitDec27
     change (if l%2=0 then m-m%2 else m)≤m
     split_ifs
     · exact Nat.sub_le _ _
     · exact le_rfl
   have ef:e≤f:=by
     unfold f largestParityDeficitDec27
     change e≤(if l%2=0 then m-m%2 else m)
     split_ifs with even
     · have pe:e%2=0:=par.resolve_left (by omega)
       omega
     · exact me
   have fpar:l%2=1 ∨ f%2=0:=by
     unfold f largestParityDeficitDec27
     change l%2=1 ∨ (if l%2=0 then m-m%2 else m)%2=0
     split_ifs <;> omega
   have fr:c*f≤r*l:=by
     have y:=Nat.mul_le_mul_left c fm
     have z:=Nat.div_mul_le_self (r*l) c
     unfold m at y
     rw[Nat.mul_comm c (r*l/c)] at y
     exact y.trans z
   have xd:e+2*l+(r*l-c*e)≥x:=by
     have dd := Nat.sub_add_cancel ef
     have id := congrArg (fun n:ℕ=>c*n) dd
     rw[Nat.mul_add] at id
     have pay := Nat.mul_le_mul_right (f-e) (show 1≤c by omega)
     simp only [one_mul] at pay
     have e0:=Nat.sub_add_cancel rank
     have f0:=Nat.sub_add_cancel fr
     unfold x
     omega
   have xp:0<x:=by unfold x;omega
   have uu:lo≤u:=by
     have bb:(lo+1)≤f/l:=(Nat.le_div_iff_mul_le lp).mpr (bot.trans ef)
     unfold u;omega
   have vv:v≤hi:=by
     have bound:x-1<(hi+1)*l:=by omega
     have h0: (x-1)/l<hi+1 := (Nat.div_lt_iff_lt_mul lp).mpr bound
     unfold v;omega
   have pz:p≤z:=by exact le_min (pl.trans uu) (by omega)
   have zu:z≤u:=min_le_left _ _
   have zr:z≤a-2*v:=min_le_right _ _
   have qr:u+1≤f/l:=by
     have h0:=pl.trans uu
     unfold u at *;omega
   have zbot:(u+1)*l≤f:=(Nat.le_div_iff_mul_le lp).mp qr
   have ztop:x≤(v+1)*l:=by
     have h0:(x-1)<(v+1)*l:=(Nat.div_lt_iff_lt_mul lp).mp (by unfold v;omega)
     omega
   have hmon:v*(v-1)≤hi*(hi-1):=Nat.mul_le_mul vv (Nat.sub_le_sub_right vv 1)
   have pmon:p*(p-1)≤z*(z-1):=Nat.mul_le_mul pz (Nat.sub_le_sub_right pz 1)
   have lmon:lo*(lo-1)≤u*(u-1):=Nat.mul_le_mul uu (Nat.sub_le_sub_right uu 1)
   change Parity a b c r f u v z
   exact ⟨hc,ha,ab,by omega,zu,by omega,by omega,fr,fpar,zbot,ztop,by omega⟩
 · intro h
   unfold bestParityDec27 at h
   exact ⟨_,_,_,_,h⟩
#check @original_parity_certificate_iff_unique_best_choice_dec27
#print axioms original_parity_certificate_iff_unique_best_choice_dec27

theorem original_best_parity_actual_grid_dec27 {a b c r:ℕ}
 (w:bestParityDec27 a b c r) : GridSpan a b c r := by
 obtain ⟨e,lo,hi,p,h⟩:=original_parity_certificate_iff_unique_best_choice_dec27.mpr w
 exact parityGrid h
#print axioms original_best_parity_actual_grid_dec27
end RectangularH3.V24Central

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000

/-- Least denominator which pays the original low receiver bill.
The numerator uses the actual unrounded rank r and residual h=r%c. -/
def leastSliceDenominatorDec27 (a b c r : ℕ) : ℕ :=
  let h:=r%c
  let n:=r/c
  let need:=(a*b-(r+L a b*n)+1)/2
  max 1 ((need*c+h-1)/h)

def bestSliceDec27 (a b c r : ℕ) : Prop :=
  let n:=r/c
  let d:=leastSliceDenominatorDec27 a b c r
  let p:=min n (a-2*(n+1))
  Slice a b c r d p

/-- Exactly the original existential V24 Slice, reduced to one deterministic
candidate. For h=0 a nonzero missing low budget cannot be paid by any d.
The high receiver bill becomes easier as d decreases because the rounded
flow grows by at most one per unit d. -/
theorem original_slice_certificate_iff_unique_best_choice_dec27
 {a b c r:ℕ} : (∃ d p, Slice a b c r d p) ↔ bestSliceDec27 a b c r := by
 constructor
 · rintro ⟨D,P,old⟩
   obtain ⟨hc,ab,nn,DD,PN,room,cap,low,high⟩:=old
   let n:=r/c
   let h:=r%c
   let l:=L a b
   let need:=(a*b-(r+l*n)+1)/2
   let t:=need*c+h-1
   let q:=t/h
   let d:=leastSliceDenominatorDec27 a b c r
   let p:=min n (a-2*(n+1))
   have cp:0<c:=by omega
   have hh:h<c:=Nat.mod_lt r cp
   change 1≤n at nn
   change P≤n at PN
   change 2*(n+1)+P≤a at room
   change 2*(D+n-1)≤P*(P-1) at cap
   change a*b≤r+l*n+2*(D*h/c) at low
   change a*b+2*D≤r+l*(n+1)+2*(D*h/c) at high
   have needD:need≤D*h/c:=by unfold need;omega
   have dc:need*c≤D*h:=(Nat.le_div_iff_mul_le cp).mp needD
   have dform:d=max 1 q:=rfl
   have dp:1≤d:=by rw[dform];exact le_max_left _ _
   have dD:d≤D:=by
     rw[dform]
     apply max_le DD
     by_cases hz:h=0
     · unfold q;rw[hz];simp
     have hp:0<h:=by omega
     have tl:t<(D+1)*h:=by rw[Nat.add_mul,one_mul];unfold t;omega
     have qt:q<D+1:=(Nat.div_lt_iff_lt_mul hp).mpr tl
     omega
   have dpays:need*c≤d*h:=by
     by_cases hz:h=0
     · rw[hz,mul_zero] at dc ⊢
       exact dc
     have hp:0<h:=by omega
     have tq:q*h+t%h=t:=by unfold q;rw[Nat.mul_comm];exact Nat.div_add_mod t h
     have rem:t%h<h:=Nat.mod_lt t hp
     have qh:need*c≤q*h:=by
       have h0:1≤need*c+h:=by omega
       have t1:t+1=need*c+h:=Nat.sub_add_cancel h0
       omega
     have qd:q≤d:=by rw[dform];exact le_max_right _ _
     exact qh.trans (Nat.mul_le_mul_right h qd)
   have nlow:need≤d*h/c:=(Nat.le_div_iff_mul_le cp).mpr dpays
   have low':a*b≤r+l*n+2*(d*h/c):=by unfold need at nlow;omega
   have df:=Nat.sub_add_cancel dD
   have dd:=congrArg (fun x:ℕ=>x*h) df
   rw[Nat.add_mul] at dd
   have mm := Nat.mul_le_mul_left (D-d) hh.le
   have lb:d*h<((d*h/c)+1)*c:=(Nat.div_lt_iff_lt_mul cp).mp (by omega)
   have ub:D*h<((d*h/c)+1+(D-d))*c:=by rw[Nat.add_mul];omega
   have growth:D*h/c≤d*h/c+(D-d):=by
     have z:= (Nat.div_lt_iff_lt_mul cp).mpr ub
     omega
   have high':a*b+2*d≤r+l*(n+1)+2*(d*h/c):=by omega
   have Pp:P≤p:=le_min PN (by omega)
   have pn:p≤n:=min_le_left _ _
   have pr:p≤a-2*(n+1):=min_le_right _ _
   have cap':2*(d+n-1)≤p*(p-1):=by
     have mon:=Nat.mul_le_mul Pp (Nat.sub_le_sub_right Pp 1)
     omega
   change Slice a b c r d p
   exact ⟨hc,ab,nn,dp,pn,by omega,cap',low',high'⟩
 · intro h
   unfold bestSliceDec27 at h
   exact ⟨_,_,h⟩

theorem original_best_slice_actual_grid_dec27 {a b c r:ℕ}
 (w:bestSliceDec27 a b c r) : GridSpan a b c r := by
 obtain ⟨d,p,h⟩:=original_slice_certificate_iff_unique_best_choice_dec27.mpr w
 exact sliceGrid h
#check @original_slice_certificate_iff_unique_best_choice_dec27
#print axioms original_slice_certificate_iff_unique_best_choice_dec27
#print axioms original_best_slice_actual_grid_dec27
end RectangularH3.V24Central

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Backwards107.YearEnd

/-- The *entire* original V24 two physical modes, no arbitrary bounded
search, no additional unproved supply and no aspect restriction. -/
def OriginalU4ExactTwoPhysicalModesDec27 (a b c:ℕ):Prop :=
  let r:=expected a b c
  V24Central.bestParityDec27 a b c r ∨ V24Central.bestSliceDec27 a b c r

theorem original_U4_two_physical_modes_exact_iff_one_choice_each_dec27
 {a b c:ℕ} :
 OriginalU4ExactTwoPhysicalModesDec27 a b c ↔
 (∃ e l h p, V24Central.Parity a b c (expected a b c) e l h p) ∨
 (∃ d p, V24Central.Slice a b c (expected a b c) d p) := by
 unfold OriginalU4ExactTwoPhysicalModesDec27
 exact or_congr V24Central.original_parity_certificate_iff_unique_best_choice_dec27.symm
       V24Central.original_slice_certificate_iff_unique_best_choice_dec27.symm

theorem original_U4_two_physical_modes_exact_valid_dec27 : Valid OriginalU4ExactTwoPhysicalModesDec27 :=by
 intro a b c _ p
 rcases p with p|p
 · exact V24Central.original_best_parity_actual_grid_dec27 p
 · exact V24Central.original_best_slice_actual_grid_dec27 p

theorem fourth_at_every_actual_scope_exactly_outside_both_complete_original_physical_modes_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198
 (fun a b c=>P a b c ∧ ¬OriginalU4ExactTwoPhysicalModesDec27 a b c) :=by
 constructor
 · intro h a b c s g
   exact h s ⟨g.1.1,g.2⟩
 · intro h a b c s g lo hi ha no hard
   classical
   by_cases paid:OriginalU4ExactTwoPhysicalModesDec27 a b c
   · exact original_U4_two_physical_modes_exact_valid_dec27 s paid
   · exact h s ⟨⟨g.1,paid⟩,g.2⟩ lo hi ha no hard

#check @original_U4_two_physical_modes_exact_iff_one_choice_each_dec27
#print axioms original_U4_two_physical_modes_exact_iff_one_choice_each_dec27
#print axioms original_U4_two_physical_modes_exact_valid_dec27
#check @fourth_at_every_actual_scope_exactly_outside_both_complete_original_physical_modes_dec27
#print axioms fourth_at_every_actual_scope_exactly_outside_both_complete_original_physical_modes_dec27
end RectangularH3.Backwards107.YearEnd

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Central
set_option maxHeartbeats 1200000

/-- Genuine arithmetic obstruction of both original even-grade two-prefix modes.
It is not an obstruction to GridSpan or H3 itself. -/
theorem original_parity_or_slice_whole_geometry_requires_extra_rank_when_L_even_E_odd_dec27
 {a b c r E:ℕ}(er:r+E=a*b)(even:L a b%2=0)(odd:E%2=1)
 (h:(∃ e l h p,Parity a b c r e l h p) ∨ (∃ d p,Slice a b c r d p)) :
 c*(E+1)≤r*L a b:=by
 rcases h with ⟨e,l,v,p,h⟩|⟨d,p,h⟩
 · obtain ⟨hc,ha,ab,pp,pl,room,vol,rank,par,bot,top,cap⟩:=h
   have ee:e%2=0:=par.resolve_left (by omega)
   exact (Nat.mul_le_mul_left c (show E+1≤e by omega)).trans rank
 · let l:=L a b
   let n:=r/c
   let h0:=r%c
   let u:=d*h0/c
   obtain ⟨hc,ab,nn,dd,pn,room,cap,lo,hi⟩:=h
   have cp:0<c:=by omega
   have hc0:h0<c:=Nat.mod_lt r cp
   change l%2=0 at even
   change a*b≤r+l*n+2*u at lo
   change a*b+2*d≤r+l*(n+1)+2*u at hi
   have ln:(l*n)%2=0:=by rw[Nat.mul_mod,even,zero_mul,Nat.zero_mod]
   have lp:(l*(n+1))%2=0:=by rw[Nat.mul_mod,even,zero_mul,Nat.zero_mod]
   have lo1:E+1≤l*n+2*u:=by omega
   have hi1:E+1+2*d≤l*(n+1)+2*u:=by omega
   have sum:c-h0+h0=c:=Nat.sub_add_cancel hc0.le
   have stock:n*c+h0=r:=by unfold n h0;rw[Nat.mul_comm];exact Nat.div_add_mod r c
   have ru:u*c≤d*h0:=Nat.div_mul_le_self (d*h0) c
   have lo2:=Nat.mul_le_mul_right (c-h0) lo1
   have hi2:=Nat.mul_le_mul_right h0 hi1
   have x:=congrArg (fun z:ℕ=>(E+1)*z) sum
   have y:=congrArg (fun z:ℕ=>(l*n+2*u)*z) sum
   have z:=congrArg (fun z:ℕ=>l*z) stock
   change c*(E+1)≤r*l
   nlinarith only [lo2,hi2,x,y,z,ru]
#check @original_parity_or_slice_whole_geometry_requires_extra_rank_when_L_even_E_odd_dec27
#print axioms original_parity_or_slice_whole_geometry_requires_extra_rank_when_L_even_E_odd_dec27
end RectangularH3.V24Central

namespace RectangularH3.Backwards107.YearEnd
theorem either_original_two_prefix_mode_is_impossible_on_the_actual_parity_slack_exception_dec27
 {a b c:ℕ}(s:Strict a b c)
 (even:L a b%2=0)(odd:deficit a b c%2=1)
 (lack:expected a b c*L a b<c*(deficit a b c+1)):
 ¬OriginalU4ExactTwoPhysicalModesDec27 a b c :=by
 intro h
 have er:deficit a b c+expected a b c=a*b:=Nat.sub_add_cancel (strict_rank_range0143 s).2.le
 have req:=V24Central.original_parity_or_slice_whole_geometry_requires_extra_rank_when_L_even_E_odd_dec27
   (by omega:expected a b c+deficit a b c=a*b) even odd
   (original_U4_two_physical_modes_exact_iff_one_choice_each_dec27.mp h)
 omega
#print axioms either_original_two_prefix_mode_is_impossible_on_the_actual_parity_slack_exception_dec27
end RectangularH3.Backwards107.YearEnd
