import U4OriginalNearSquarePhysicalParityGridDec27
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
   have fm:f≤m:=by unfold f largestParityDeficitDec27 m;split_ifs <;> omega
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
