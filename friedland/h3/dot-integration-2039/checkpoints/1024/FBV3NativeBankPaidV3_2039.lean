import FBV3NativeBankSupplyV3_2039
import FBFormerBankBridge2039
import QRNativeRosterArithmetic2039
import FinitePostDPGridPaidChecksOr2039

/- SOURCE ONLY. General FB keys, no FA 24/64 caps, no V.4 block template.
   Check only sufficient actual original supplies and scalar tests; every
   seven-condition exact Box193 row antecedent remains unchanged. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039 FAHall2039
set_option Elab.async false
set_option maxHeartbeats 3000000

abbrev FBV3NativeBounds2039 (x:RankRow2039) (j t:Nat) : Prop :=
  let a:=x.a;let b:=x.b;let r:=x.r;let c:=rankHighNumeric2039 a b r
  let l:=a+b-2;let E:=a*b-r
  25≤a ∧ a≤b ∧ 0<r ∧ r≤a*b ∧ c≤r ∧ a≤r ∧ b≤r ∧ 3*b<E ∧
  2≤t ∧ t≤a ∧ t≤b ∧ t≤r ∧ 2*(t-1)≤a-1 ∧
  2≤j ∧ j+1<a ∧ t≤j+1 ∧ 2*(j+1)-3+j≤l ∧
  l≤E ∧ E≤t*(l-t+1) ∧ E≤(j+1)*(l-(j+1)+1) ∧
  t+2≤a+b ∧ E+(j+2)≤r ∧ E≤r ∧ c*E≤r*l ∧ 0<E ∧ l+5≤c

def fbV3NativeKey2039 (x:RankRow2039) (j t:Nat) : QRNativeRosterKey2039 :=
  ⟨x.a,x.b,rankHighNumeric2039 x.a x.b x.r,x.r,t,j+1⟩

def fbV3NativeBankHit2039 (x:RankRow2039) (j t:Nat) : Bool :=
  decide (FBV3NativeBounds2039 x j t) &&
  (qrNativeMinimalOK2039 (fbV3NativeKey2039 x j t) &&
    ((FormerBankNumeric.check101 x.a x.b (x.a*x.b-x.r) j ||
      FormerBankNumeric.check103 x.a x.b (x.a*x.b-x.r) j) &&
      qrNativeKeyScan2039 (fbV3NativeKey2039 x j t)))

theorem fbV3NativeBankHit_sound2039 {B:Scope} (x:RankRow2039) (j t:Nat)
    (hit:fbV3NativeBankHit2039 x j t=true) : ExactGridRowCover2039 B x := by
  unfold fbV3NativeBankHit2039 at hit
  obtain ⟨bounds,rest⟩:=Bool.and_eq_true_iff.mp hit
  obtain ⟨hm,rest'⟩:=Bool.and_eq_true_iff.mp rest
  obtain ⟨marks,scan⟩:=Bool.and_eq_true_iff.mp rest'
  rcases of_decide_eq_true bounds with ⟨ha,ab,hr,rb,cr,ar,br,_high,ht,ta,tb,tr,tg,hj,ka,tk,len,
    width,mass,bmass,rL,room,Er,budget,E0,edge⟩
  have minimal:∀i,0<i→i<t→i*(x.a+x.b-2-i+1)<x.a*x.b-x.r:=by
    intro i hi0 hit
    unfold qrNativeMinimalOK2039 at hm
    have h:=List.all_eq_true.mp hm i (List.mem_range.mpr hit)
    rcases of_decide_eq_true h with h0|h
    · omega
    · exact h
  intro guard
  let c:=smallRankHigh0225 x.a x.b x.r
  have ceq:rankHighNumeric2039 x.a x.b x.r=c:=rankHighNumeric_eq2039 x.a x.b x.r
  obtain ⟨ha0,ab0,hr0,rb0,interval,_,_,_⟩:=guard.2.1
  have er:expected x.a x.b c=x.r:=(direct_rank_top_window0711 ha0 ab0 hr0 rb0 interval).2
  have de:deficit x.a x.b c=x.a*x.b-x.r:=by unfold deficit;rw [er]
  rw [ceq] at cr budget edge
  rw [formerCheck101_eq2039,formerCheck103_eq2039] at marks
  have marks' : Bank29.check101 x.a x.b (deficit x.a x.b c) j=true ∨
      Upper.Move.check103 x.a x.b (deficit x.a x.b c) j=true := by
    rw [de]
    exact (Bool.or_eq_true_iff.mp marks)
  unfold qrNativeKeyScan2039 fbV3NativeKey2039 at scan
  dsimp only at scan
  rw [ceq] at scan
  have grid:GridSpan x.a x.b c (expected x.a x.b c):=
    grid_of_v3NativeBankChecks2039 (t:=t) (j:=j) (by omega) ab
      (by simpa only [er] using hr) (by simpa only [er] using rb)
      (by simpa only [er] using cr) (by simpa only [er] using ar) (by simpa only [er] using br)
      ht ta tb (by simpa only [er] using tr) tg hj ka tk (by simpa only [L] using len)
      (by simpa only [L,de] using width) (by simpa only [L,de] using mass)
      (by simpa only [L,de] using bmass) (by simpa only [L,de] using minimal)
      rL (by simpa only [de,er] using room) (by simpa only [de,er] using Er)
      (by simpa only [L,de,er] using budget) (by simpa only [de] using E0)
      (by simpa only [L] using edge) marks' (by simpa only [L,de,er] using scan)
  change GridSpan x.a x.b c x.r
  rw [←er]
  exact grid

/-- All marked counts and terminal counts are searched by sufficient tests,
    only if a separately authorized bounded width checker evaluates it. -/
def fbV3NativeBankRowCheck2039 (x:RankRow2039) : Bool :=
  (List.range x.a).any fun j=> (List.range (j+2)).any fun t=>fbV3NativeBankHit2039 x j t

theorem fbV3NativeBankRowCheck_sound2039 {B:Scope} (x:RankRow2039)
    (h:fbV3NativeBankRowCheck2039 x=true) : ExactGridRowCover2039 B x := by
  obtain ⟨j,_,hj⟩:=List.any_eq_true.mp h
  obtain ⟨t,_,ht⟩:=List.any_eq_true.mp hj
  exact fbV3NativeBankHit_sound2039 x j t ht

def fbV3NativeBankPaid2039 (B:Scope) : GridPaidSoundChecker2039 B :=
  ⟨fbV3NativeBankRowCheck2039,fbV3NativeBankRowCheck_sound2039⟩

#print axioms fbV3NativeBankHit_sound2039
#print axioms fbV3NativeBankRowCheck_sound2039
#print axioms fbV3NativeBankPaid2039
end RectangularH3.DotFiniteNarrow2039
