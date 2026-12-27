import U4MiddleTwoOriginalWholeGridDec27
open RectangularH3
namespace RectangularH3.V24Central
open RectangularH3.Backwards107 RectangularH3.PaperPencil
/-- On the entire original 2a≤b<4a short middle band through offset32,
the original low degree condition follows from the genuine ceiling.
No upper bound on a is introduced. -/
theorem whole_original_short2_through_offset32_without_any_first_axis_or_degree_cap_dec27
 {a b c:ℕ}(ha:25≤a)(bw:2*a≤b)(bu:b<4*a)(hb:100≤b)
 (lo:L a b+14≤c)(cap:c≤L a b+32)(choose:3*a≤b ∨ L a b+20≤c):
 GridSpan a b c (expected a b c):=by
 let t:=c-L a b
 let W:=a+b-2+c
 let r:=expected a b c
 let m:=r/a
 let D:=2*m-b
 have hc:a+b-2+t=c:=by unfold t L at *;omega
 have tl:14≤t:=by unfold t;omega
 have tu:t≤32:=by unfold t;omega
 have ub:2*m*W<b*t+(b+1)*W:=(degree13 (by omega) (by omega) hc (show expected a b c=r from rfl) (show r/a=m from rfl)).2
 have small:D<14:=by
   by_contra! h
   have eq:2*m=b+D:=by unfold D at *;omega
   rw[eq] at ub
   simp only[Nat.add_mul,Nat.one_mul] at ub
   have n:5*b≤2*W:=by unfold W;omega
   have p:=Nat.mul_le_mul_right t n
   have q:=Nat.mul_le_mul_left (2*W) tu
   have v:=Nat.mul_le_mul_right W h
   nlinarith only[ub,p,q,v,show 0<W by unfold W;omega]
 exact short2 ha bw bu hb lo choose (by change D<14;exact small) (by change t≤D+32;omega)
#check @whole_original_short2_through_offset32_without_any_first_axis_or_degree_cap_dec27
#print axioms whole_original_short2_through_offset32_without_any_first_axis_or_degree_cap_dec27
end RectangularH3.V24Central
