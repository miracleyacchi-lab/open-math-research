import U2TheHalfOpenIntegerRankLineAtTheExactOneUnitOfClipRoomFactorisesTheEntireLowerSideWithoutASlopeOrAnInteriorVertexDec27
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace RectangularH3.U2RealRankLineDec27
/-- Only integer data from the actual width and the original rank appear.
The first side of the slope disjunction says that every low integer p equals
w; an inhomogeneous 1 in (50) then matters when E=r-c+1. -/
theorem every_original_integer_fifty_at_a_width_is_paid_by_one_rank_bill_regardless_of_the_slope_or_the_actual_cut_dec27
 {E L c r w p B:ℕ}(cp:0<c)(cr:c<r)(wl:w≤L)(wp:w≤p)(pe:p≤E)
 (rank:c*E≤r*L)(room:E≤r-c+1)(m2:r≤2*c)
 (bill:r^2*(L-w)≤B*c*(r-c)):
 p*(E-p)<1+r*w-c*p+B*(p-w):=by
 let M:ℝ:=(r:ℝ)/c
 have C:(0:ℝ)<c:=by exact_mod_cast cp
 have R:(c:ℝ)<r:=by exact_mod_cast cr
 have m:(1:ℝ)<M:=(lt_div_iff₀ C).mpr (by simpa using R)
 have cM:(c:ℝ)*M=r:=by dsimp[M];field_simp
 have cap:(E:ℝ)≤M*L:=by
  have g:(c:ℝ)*E≤r*L:=by exact_mod_cast rank
  exact (mul_le_mul_iff_of_pos_left C).mp (by calc
   (c:ℝ)*E≤r*L:=g
   _=c*(M*L):=by rw [←mul_assoc,cM])
 have d0:(0:ℝ)≤w:=by positivity
 have hBill:(r:ℝ)^2*((L:ℝ)-w)≤B*c*((r:ℝ)-c):=by
  have t:((r^2*(L-w):ℕ):ℝ)≤((B*c*(r-c):ℕ):ℝ):=by exact_mod_cast bill
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub wl,Nat.cast_sub cr.le] using t
 have Mbound:M^2*((L:ℝ)-w)≤B*(M-1):=by
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos C)).mp
  have l:M^2*((L:ℝ)-w)*(c:ℝ)^2=r^2*((L:ℝ)-w):=by dsimp[M];field_simp
  have right:((B:ℝ)*(M-1))*(c:ℝ)^2=B*c*((r:ℝ)-c):=by dsimp[M];field_simp;ring
  rw[l,right];exact hBill
 by_cases low:c*p≤r*w
 · have z:(p:ℝ)≤M*w:=by
    apply (mul_le_mul_iff_of_pos_left C).mp
    rw[←mul_assoc,cM];exact_mod_cast low
   have natLow:p*(E-p)≤r*w-c*p+B*(p-w):=by
    let s:=M-1
    have sp:0<s:=by dsimp[s];linarith
    have one:1+s=M:=by dsimp[s];ring
    have mLe:M≤2:=(div_le_iff₀ C).mpr (by exact_mod_cast m2)
    have sLe:s≤1:=by dsimp[s];linarith
    have hroom:(E:ℝ)≤(r:ℝ)-c+1:=by
      have t:((E:ℕ):ℝ)≤((r-c+1:ℕ):ℝ):=by exact_mod_cast room
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sub cr.le] using t
    have eqS:(c:ℝ)*s=r-c:=by dsimp[s];rw[mul_sub,cM,mul_one]
    have prem:(p:ℝ)≤(1+s)*w:=by simpa only [one] using z
    have lower:=all_original_integer_lower_cuts_are_paid_with_one_unit_even_above_the_old_flat_room_without_a_slope_hypothesis sp sLe wp prem
      (by rw[one];exact cap) (by rw[eqS];exact hroom) (by rw[one];exact Mbound)
    rw [one,mul_sub,←mul_assoc,cM] at lower
    exact_mod_cast (show ((p*(E-p):ℕ):ℝ)≤((r*w-c*p+B*(p-w):ℕ):ℝ) by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub pe,Nat.cast_sub wp,Nat.cast_sub low] using lower)
   omega
 · have z:M*w<(p:ℝ):=by
    apply (mul_lt_mul_iff_of_pos_left C).mp
    rw[←mul_assoc,cM];exact_mod_cast (show r*w<c*p by omega)
   have fin:=the_high_side_of_actual_receiver_fifty_is_strict_for_every_point_above_the_true_rank_line m d0 (by exact_mod_cast pe:(p:ℝ)≤E) cap z Mbound
   have out:p*(E-p)<B*(p-w):=by exact_mod_cast (show ((p*(E-p):ℕ):ℝ)<((B*(p-w):ℕ):ℝ) by simpa only [Nat.cast_mul,Nat.cast_sub pe,Nat.cast_sub wp] using fin)
   omega
end RectangularH3.U2RealRankLineDec27
