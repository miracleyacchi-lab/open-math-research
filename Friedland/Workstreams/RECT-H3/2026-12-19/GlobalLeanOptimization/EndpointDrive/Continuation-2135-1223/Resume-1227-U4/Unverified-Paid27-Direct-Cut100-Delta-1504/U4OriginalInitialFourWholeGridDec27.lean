import U4OriginalCut100PhysicalDec27
import U4OriginalMidFourAllWidthDec27
import SlimFifthDegree13ArithmeticDec27
import FC16OriginalSharpAFromSameCachedPolynomialInequalityDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000


theorem beyond27 {a b c : ℕ} (ha : 25≤a) (bw : 4*a≤b)
    (lo : L a b+28≤c) (small : 2*(expected a b c/a)-b<14) :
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
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have ht : 28≤t := by unfold t;omega
  have hb : 100≤b := by omega
  change D<14 at small
  have bl := (degree13 (by omega) (by omega) hc (show expected a b c=r from rfl)
      (show r/a=m from rfl)).1
  change b*t+b*W<(2*m+2)*W at bl
  have lt : b*t<(D+2)*W := by
    have z := Nat.mul_le_mul_right W (show 2*m+2 ≤ b+(D+2) by unfold D;omega)
    rw [Nat.add_mul b] at z
    omega
  have dl : 9≤D := by
    by_contra! y
    have x := Nat.mul_le_mul_right W (show D+2≤10 by omega)
    have p := Nat.mul_le_mul_right (t-28) hb
    rw [Nat.mul_sub 100,Nat.mul_sub b] at p
    have := Nat.mul_le_mul_left b ht
    unfold W at *
    omega
  have hd : 2*m=b+D := by unfold D at *;omega
  have tu : t≤D+32 := by
    by_contra! y
    have h : b*t<2*b*(D+2)+15*(2*a+t-4) := by
      have w : W=2*b+(2*a+t-4) := by unfold W;omega
      rw [w,Nat.mul_add,Nat.mul_comm (D+2) (2*b)] at lt
      exact lt.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : D+2≤15)) _)
    have h2 := Nat.mul_le_mul_right (t-(D+33)) hb
    rw [Nat.mul_sub 100,Nat.mul_sub b,Nat.mul_add b D,Nat.mul_add 100 D] at h2
    have h3 := Nat.mul_le_mul_left b (show D+33≤t by omega)
    rw [Nat.mul_add] at h3
    have h4 := Nat.mul_le_mul_left b (show D≤13 by omega)
    rw [Nat.mul_add, Nat.mul_assoc 2 b D] at h
    omega
  have sl : sig/a+1≤S := by
    have z := (native_rank_slack_738 a b c (by omega) (by omega)).2
    change r*W<a*b*c+W at z
    have u : sig<W := by unfold sig;omega
    have := Nat.div_mul_le_self sig a
    have := Nat.mul_le_mul_left (sig/a) ha
    unfold W at u
    unfold S
    omega
  have ml : m*a ≤ r := Nat.div_mul_le_self r a
  have mh : r < (m+1)*a := (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp (Nat.lt_succ_self _)
  have am := Nat.mul_le_mul_right m ha
  rw [Nat.mul_comm a m] at am
  have ln : a+11 ≤ l := by unfold l;omega
  have nl : m+1≤n*l := by
    have u := Nat.mul_le_mul_left n (show 25≤l by omega)
    unfold n at *;omega
  have len : n*(D+3)+3 ≤ m := by
    have u := Nat.mul_le_mul_left n (show D+3≤16 by omega)
    unfold n at *;omega
  have pay : r-b-D ≤ (b-(m+1))*l := by
    have z := Nat.mul_le_mul_left a (show m≤b-(m+1)+14 by omega)
    have x := Nat.mul_le_mul_left (b-(m+1)) ln
    nlinarith only [mh,z,x,show 4*a≤b from bw,ha,Nat.zero_le D,Nat.zero_le ((b-(m+1))*l),
      show r-b-D+b+D≤r by omega,show a≤b-(m+1) by omega]
  have cost : A≤m*D := by
    have := Nat.mul_le_mul_left m dl
    unfold A
    omega
  -- The original Two100 wrapper only injects this left branch into Cut100.
  -- Consume actual physical gridCut100 directly; do not recreate Two100.
  exact gridCut100 (t:=t) (m:=m) (D:=D) (sig:=sig) (A:=A) (S:=S) (n:=n) (l:=l)
    rfl ⟨by omega,hb,hc,rfl,hd,rfl,sl,sharpA13 (by omega),by omega,small,.inl cost,
     by unfold l;omega,by omega,by unfold l;omega,by unfold l;omega,by unfold n;omega,len,nl,pay,
     by unfold S;omega⟩

theorem initial4 {a b c : ℕ} (ha : 25≤a) (bw : 4*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27 ∨ 2*(expected a b c/a)-b<14) :
    GridSpan a b c (expected a b c) := by
  by_cases small : c≤L a b+12
  · exact first4Grid ha ⟨bw,.inr (by omega)⟩ lo (by omega)
  by_cases mid : c≤L a b+27
  · exact mid4 ha bw (by omega) mid
  exact beyond27 ha bw (by omega) (cap.resolve_left mid)
#print axioms beyond27
#print axioms initial4
end RectangularH3.V24Central


namespace RectangularH3.Backwards107.YearEnd
/-- One actual valid supplier for both the fourth input and finite boxes;
all original initial4 assumptions are kept. -/
def OriginalInitialFourActualPaidScopeDec27 (a b c:ℕ):Prop :=
  25≤a ∧ 4*a≤b ∧ L a b+5≤c ∧ (c≤L a b+27 ∨ 2*(expected a b c/a)-b<14)

theorem original_initial_four_actual_paid_is_valid_dec27 :
 Valid OriginalInitialFourActualPaidScopeDec27:=by
 intro a b c _s h
 exact V24Central.initial4 h.1 h.2.1 h.2.2.1 h.2.2.2

theorem fourth_at_every_actual_scope_is_exactly_nonpay_for_original_initial_four_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198 (fun a b c=>P a b c ∧ ¬OriginalInitialFourActualPaidScopeDec27 a b c):=by
 constructor
 · intro h a b c st g
   exact h st ⟨g.1.1,g.2⟩
 · intro h a b c st g lo hi ha no hard
   classical
   by_cases paid:OriginalInitialFourActualPaidScopeDec27 a b c
   · exact original_initial_four_actual_paid_is_valid_dec27 st paid
   · exact h st ⟨⟨g.1,paid⟩,g.2⟩ lo hi ha no hard
#print axioms original_initial_four_actual_paid_is_valid_dec27
#print axioms fourth_at_every_actual_scope_is_exactly_nonpay_for_original_initial_four_dec27
end RectangularH3.Backwards107.YearEnd
