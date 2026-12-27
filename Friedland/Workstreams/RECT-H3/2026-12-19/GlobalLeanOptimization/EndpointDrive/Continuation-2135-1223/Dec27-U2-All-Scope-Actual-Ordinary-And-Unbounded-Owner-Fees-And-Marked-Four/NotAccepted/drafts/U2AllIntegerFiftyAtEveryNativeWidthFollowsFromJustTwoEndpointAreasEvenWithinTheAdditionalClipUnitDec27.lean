import U2TheOriginalIntegerFiftyAtEveryPFromAQuadraticWeightBillAloneOnTheTrueRankWithTheAdditionalUnitOfPhysicalRoomDec27
namespace RectangularH3.U2RealRankLineDec27
/-- The original low-row support threshold is T=(k-1)+(a-1);
the head before that threshold loses exactly j=k−1 private weights.
The minimum room L−w in this range is N=L−(T−1). -/
theorem every_allowed_integer_profile_for_every_pre_threshold_and_full_support_width_is_paid_by_two_endpoint_areas_only_dec27
 {E L c r k j T N:ℕ}(cp:0<c)(cr:c<r)(rc:r≤2*c)
 (rank:c*E≤r*L)(room:E≤r-c+1)(length:T+j≤L)
 (endAt:N=L-(T-1))
 (high1:r^2≤k*c*(r-c))(high0:r^2*N≤k*c*(r-c)*(N-j)):
 ∀w:Fin L,∀p:ℕ,w.val≤p→p≤E→
 p*(E-p)<1+r*w.val-c*p+
  ((if T≤w.val then k*(L-w.val) else k*(L-w.val-j))*(p-w.val)):=by
 intro w p wp pe
 let x:=w.val
 have xl:x<L:=w.isLt
 let H:=k*c*(r-c)
 have h1:r^2≤H:=high1
 have h0:r^2*N≤H*(N-j):=high0
 change p*(E-p)<1+r*x-c*p+(if T≤x then k*(L-x) else k*(L-x-j))*(p-x)
 apply every_original_integer_fifty_at_a_width_is_paid_by_one_rank_bill_regardless_of_the_slope_or_the_actual_cut_dec27 cp cr xl.le wp pe rank room rc
 · by_cases mix:T≤x
   · rw[if_pos mix];calc
      r^2*(L-x)≤H*(L-x):=Nat.mul_le_mul_right _ h1
      _=k*(L-x)*c*(r-c):=by dsimp[H];ring
   · rw [if_neg mix]
     have nx:N≤L-x:=by omega
     have jn:j≤N:=by omega
     have add:L-x=N+((L-x)-N):=by omega
     have diff:L-x-j=(N-j)+((L-x)-N):=by omega
     calc
      r^2*(L-x)=r^2*N+r^2*((L-x)-N):=by rw [←Nat.mul_add,←add]
      _≤H*(N-j)+H*((L-x)-N):=Nat.add_le_add h0 (Nat.mul_le_mul_right _ h1)
      _=H*(L-x-j):=by rw [←Nat.mul_add,←diff]
      _=k*(L-x-j)*c*(r-c):=by dsimp[H];ring
end RectangularH3.U2RealRankLineDec27
