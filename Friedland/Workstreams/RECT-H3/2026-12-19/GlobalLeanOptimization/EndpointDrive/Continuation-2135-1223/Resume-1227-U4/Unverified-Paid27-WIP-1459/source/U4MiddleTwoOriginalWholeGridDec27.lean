import U4MiddleTwoOriginalArithmeticDec27
import SlimFifthDegree13ArithmeticDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000


/-- Lower widths. Use the column cost with the actual smaller owner
degree, keeping the very same balanced marks and the same two directions. -/
theorem short2 {a b c : ℕ} (ha : 25≤a) (bw : 2*a≤b) (upper : b<4*a) (hb : 100≤b)
    (lo : L a b+14≤c) (z : 3*a≤b ∨ L a b+20≤c)
    (small : 2*(expected a b c/a)-b<14)
    (cut : c-L a b ≤ 2*(expected a b c/a)-b+32) :
    GridSpan a b c (expected a b c) := by
  let t := c-L a b
  let r := expected a b c
  let m := r/a
  let D := 2*m-b
  let W := a+b-2+c
  let S := b/6
  let sig := r*W-a*b*c
  let A := 2*b+t+a
  let n := (m-3)/16
  let l := c-b-D-2
  let K := b-(m+1)
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have ht : 14≤t := by unfold t;omega
  have hl : 3*a≤b ∨ 20≤t := by unfold t;omega
  change D<14 at small
  change t≤D+32 at cut
  have many : ∃ q, 5≤q ∧ q*W≤b*t ∧ (q=5 → 3*a≤b ∧ t<20) := by
    by_cases h : 20≤t
    · have v := Nat.mul_le_mul_right (t-20) hb
      rw [Nat.mul_sub 100, Nat.mul_sub b] at v
      have := Nat.mul_le_mul_left b h
      exact ⟨6,by omega,by unfold W;omega,by omega⟩
    have v := Nat.mul_le_mul_right (t-14) hb
    rw [Nat.mul_sub 100, Nat.mul_sub b] at v
    have := Nat.mul_le_mul_left b ht
    exact ⟨5,le_rfl,by unfold W;omega,by omega⟩
  obtain ⟨q,q5,fit,qcase⟩:=many
  have de : b+q≤2*r/a := by
    have e := (native_rank_slack_738 a b c (by omega) (by omega)).1
    change a*b*c ≤ r*W at e
    have wt : W+t = 2*c := by unfold W;omega
    rw [Nat.le_div_iff_mul_le (by omega)]
    apply Nat.le_of_mul_le_mul_right _ (show 0<W by unfold W;omega)
    nlinarith only [e,Nat.mul_le_mul_left a fit,congrArg (fun z:ℕ=>a*b*z) wt]
  have ml : m*a ≤ r := Nat.div_mul_le_self r a
  have mh : r < (m+1)*a := (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp (Nat.lt_succ_self _)
  have dl : b+4≤2*m := by
    have p := (Nat.le_div_iff_mul_le (by omega)).mp de
    by_contra! h
    have u := Nat.mul_le_mul_right a (show 2*m+2≤b+q by omega)
    nlinarith only [mh,p,u]
  have hd : 2*m=b+D := by unfold D;omega
  have p : 5*D≤2*t := heightRatio ha (by omega) hc ht rfl rfl hd (by omega) (by decide) (by decide) (by omega)
  have q8 : b<3*a → 8*D≤3*t := fun _=>heightRatio ha (by omega) hc ht rfl rfl hd
    (by omega) (by decide) (by decide) (by omega)
  have pay : r-b-D≤(b-(m+1))*l := by
    have y := seats2 ha bw hb ht hl hd (show K=b-(m+1) from rfl) small p q8
    have e : K+D+1=m := by unfold K;omega
    have eq : K*a+a*D+a=a*m := by rw [←e];ring
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm m] at mh
    change r-b-D≤K*l
    rw [show l=a+(t-D-4) by unfold l;omega,Nat.mul_add]
    rw [Nat.add_mul,Nat.mul_comm D a] at y
    omega
  have lower : A≤q*m := by
    by_cases h : q=5
    · have := qcase h
      subst q;unfold A;omega
    have := Nat.mul_le_mul_right m (show 6≤q by omega)
    unfold A;omega
  have sl : sig/a+1≤S := by
    have x := (native_rank_slack_738 a b c (by omega) (by omega)).2
    change r*W<a*b*c+W at x
    have u : sig<W := by unfold sig;omega
    have := Nat.div_mul_le_self sig a
    have := Nat.mul_le_mul_left (sig/a) ha
    unfold W at u
    unfold S
    omega
  have ln : a≤l := by unfold l;omega
  have nl : m+1≤n*l := by
    have u := Nat.mul_le_mul_left n (show 25≤l by omega)
    unfold n at *;omega
  have len : n*(D+3)+3 ≤ m := by
    have u := Nat.mul_le_mul_left n (show D+3≤16 by omega)
    unfold n at *;omega
  have am := Nat.mul_le_mul_left (m-15) ha
  rw [Nat.sub_mul,Nat.sub_mul] at am
  have am' := Nat.mul_le_mul_right a (show 15≤m by omega)
  exact gridCut100 (t:=t) (m:=m) (D:=D) (sig:=sig) (A:=A) (S:=S) (n:=n) (l:=l)
    rfl ⟨by omega,hb,hc,rfl,hd,rfl,sl,sharpA13 (by omega),by omega,small,.inr ⟨q,lower,de⟩,
     by unfold l;omega,by omega,by unfold l;omega,by unfold l;omega,by unfold n;omega,len,nl,pay,
     by unfold S;omega⟩
#print axioms short2
end RectangularH3.V24Central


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
