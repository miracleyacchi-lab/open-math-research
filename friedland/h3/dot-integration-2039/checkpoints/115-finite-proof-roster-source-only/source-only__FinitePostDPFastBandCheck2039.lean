import FinitePostDPFastShardCheck2039
import FinitePostDPWidthShardData2039

/-! SOURCE-ONLY optional efficiency bridge: short-circuit across ranks and
    widths. It returns the exact existing WidthShard checked proposition,
    never an unverified replacement for local certificate soundness. -/
namespace RectangularH3.DotFiniteCoverage2039

def widthBandPass2039 (keep oldCheck paidCheck : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) (rCap a lo hi : Nat) : Bool :=
  (closedRange2039 lo hi).all fun b =>
    widthShardPass2039 keep (fun x=>oldCheck x || paidCheck x) wit rCap a b

theorem widthBandPass_sound2039 (keep oldCheck paidCheck : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) {rCap a lo hi : Nat}
    (pass : widthBandPass2039 keep oldCheck paidCheck wit rCap a lo hi=true) :
    widthBandCheck2039 keep oldCheck paidCheck wit rCap a lo hi=true := by
  unfold widthBandCheck2039
  apply List.all_eq_true.mpr
  intro b hb
  unfold widthBandPass2039 at pass
  exact widthShardPass_sound2039 keep (fun x=>oldCheck x || paidCheck x) wit
    (List.all_eq_true.mp pass b hb)

def widthShard_of_fastPass2039 (keep oldCheck paidCheck : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039) (rCap a lo hi : Nat)
    (pass : widthBandPass2039 keep oldCheck paidCheck wit rCap a lo hi=true) :
    WidthShard2039 keep oldCheck paidCheck wit rCap :=
  ⟨a,lo,hi,widthBandPass_sound2039 keep oldCheck paidCheck wit pass⟩

#print axioms widthBandPass_sound2039
#print axioms widthShard_of_fastPass2039
end RectangularH3.DotFiniteCoverage2039
