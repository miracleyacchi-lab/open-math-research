import P45RankTopScope1059
import FiveNineTrueTop1059
namespace RectangularH3.Backwards107
def FiveGap5Candidate1059 (b c : ℕ) : Prop :=
  (b=5∧c=10) ∨ ∃m, (m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) ∧ b=2*m ∧ c=2*m+5
theorem five_gap5_candidate_rank1059 {b c : ℕ} (h : FiveGap5Candidate1059 b c) :
    Strict 5 b c ∧ c=smallRankHigh0225 5 b (expected 5 b c) := by
  rcases h with ⟨rfl,rfl⟩|⟨m,hm,rfl,rfl⟩
  · obtain ⟨hs,hr,ht⟩:=five_5_10_true_top1059
    exact ⟨hs,by simpa only [hr] using ht⟩
  · rcases hm with h|h|h|h|h|h|h|h
    · subst m
      obtain ⟨hs,hr,ht⟩:=five_20_25_true_top1059
      exact ⟨hs,by simpa only [hr] using ht⟩
    · subst m
      obtain ⟨hs,hr,ht⟩:=five_22_27_true_top1059
      exact ⟨hs,by simpa only [hr] using ht⟩
    · subst m
      obtain ⟨hs,hr,ht⟩:=five_24_29_true_top1059
      exact ⟨hs,by simpa only [hr] using ht⟩
    · subst m
      obtain ⟨hs,hr,ht⟩:=five_26_31_true_top1059
      exact ⟨hs,by simpa only [hr] using ht⟩
    · subst m
      obtain ⟨hs,hr,ht⟩:=five_30_35_true_top1059
      exact ⟨hs,by simpa only [hr] using ht⟩
    · subst m
      obtain ⟨hs,hr,ht⟩:=five_32_37_true_top1059
      exact ⟨hs,by simpa only [hr] using ht⟩
    · subst m
      obtain ⟨hs,hr,ht⟩:=five_36_41_true_top1059
      exact ⟨hs,by simpa only [hr] using ht⟩
    · subst m
      obtain ⟨hs,hr,ht⟩:=five_42_47_true_top1059
      exact ⟨hs,by simpa only [hr] using ht⟩
#print axioms five_gap5_candidate_rank1059
end RectangularH3.Backwards107
