import U4OriginalNearSquareTwoBillsPhysicalSliceGridDec27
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
     have qh:need*c≤q*h:=by unfold t at tq;omega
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
