import Target
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace RectangularH3
/-- On the exact official ceiling definition, not its real-valued relaxation.
The upper six-mark stock constraint is therefore disjoint from the V38 dynamic49
window for every fourth-input dimension. -/
theorem original_fourth_six_mark_stock_excludes_even_c_le_two_seams_dec27
 {a b c : ℕ} (ha : 48≤a) (ab : a≤b) (cp : 0<c)
 (stock : 2*deficit a b c ≤ 7*(b-6)) : 2*L a b < c := by
 let l := L a b
 let r := expected a b c
 let E := deficit a b c
 let s := l+c
 have ln : l+2=a+b := by dsimp[l,L];omega
 have sp : 0<s := by dsimp[s];omega
 have dp : a+b+c-2=s := by dsimp[s];omega
 have rarea:r≤a*b:=by
   unfold r expected
   rw[dp,ceilDiv_le_iff_le_mul sp]
   calc
     a*b*c≤a*b*s:=Nat.mul_le_mul_left _ (by dsimp[s];omega)
     _=s*(a*b):=Nat.mul_comm _ _
 have area:E+r=a*b:=Nat.sub_add_cancel rarea
 have vol:a*b*c≤s*r:=by
   unfold r expected
   rw[dp]
   exact (ceilDiv_le_iff_le_mul sp).mp le_rfl
 have rp:0<r:=by
   by_contra! neg
   have rz:r=0:=by omega
   rw[rz,Nat.mul_zero] at vol
   have ap:0<a:=by omega
   have bp:0<b:=by omega
   exact (Nat.not_lt_of_ge vol) (Nat.mul_pos (Nat.mul_pos ap bp) cp)
 have prev:(r-1)*s<a*b*c:=by
   by_contra! bad
   have rev:a*b*c≤s*(r-1):=by simpa [Nat.mul_comm] using bad
   have bound:expected a b c≤r-1:=by
     unfold expected
     rw[dp,ceilDiv_le_iff_le_mul sp]
     exact rev
   change r≤r-1 at bound
   omega
 have paid:(r-1)*s+(E+1)*s=a*b*s:=by
   rw[←Nat.add_mul]
   congr 1
   omega
 have scale:a*b*s=a*b*l+a*b*c:=by dsimp[s];ring
 have size:a*b*l<(E+1)*s:=by omega
 by_contra! small
 have t0:s≤3*l:=by dsimp[s];omega
 have e0:E+1≤4*b:=by change 2*E≤7*(b-6) at stock;omega
 have ax:12≤a:=by omega
 have rhs:(E+1)*s≤a*b*l:=calc
   _ ≤ (4*b)*(3*l):=Nat.mul_le_mul e0 t0
   _ = 12*b*l:=by ring
   _ ≤ a*b*l:=Nat.mul_le_mul_right l (Nat.mul_le_mul_right b ax)
 exact (not_lt_of_ge rhs) size

theorem original_fourth_six_mark_stock_has_no_dynamic49_parameter_dec27
 {a b c t:ℕ} (ha:48≤a) (ab:a≤b) (cp:0<c)
 (stock:2*deficit a b c≤7*(b-6)) (shape:c=L a b+t) : ¬100*t≤49*b :=by
 have h:=original_fourth_six_mark_stock_excludes_even_c_le_two_seams_dec27 ha ab cp stock
 have l:L a b+2=a+b:=by unfold L;omega
 omega
#print axioms original_fourth_six_mark_stock_excludes_even_c_le_two_seams_dec27
#print axioms original_fourth_six_mark_stock_has_no_dynamic49_parameter_dec27
end RectangularH3
