import FiveGap5EightActual1140
import P49RankTopScope1140
namespace RectangularH3.Backwards107

theorem five_gap5_eight_p48_actual1140 {m : Nat}
    (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) :
    Strict 5 (2*m) (2*m+5) ∧ (2*m+5)=smallRankHigh0225 5 (2*m) (expected 5 (2*m) (2*m+5)) ∧
    scopeAfterBalancedExact1140 5 (2*m) (2*m+5) ∧ Cap scopeAfterBalancedExact1140 5 (2*m) (2*m+5) := by
  obtain ⟨hs,ht,hp,hcap⟩:=five_gap5_eight_p47_actual1140 hm
  have hn : ¬balancedExactHit1140 5 (2*m) (2*m+5) := by
    rintro ⟨n,p,t,ha,_⟩
    omega
  exact ⟨hs,ht,⟨hp,hcap,hn⟩,fun u hu=>hcap u hu.1⟩
theorem five_gap5_eight_p49_actual1140 {m : Nat}
    (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) :
    Strict 5 (2*m) (2*m+5) ∧ (2*m+5)=smallRankHigh0225 5 (2*m) (expected 5 (2*m) (2*m+5)) ∧
    scopeAfterFourB9C151140 5 (2*m) (2*m+5) ∧ Cap scopeAfterFourB9C151140 5 (2*m) (2*m+5) := by
  obtain ⟨hs,ht,hp,hcap⟩:=five_gap5_eight_p48_actual1140 hm
  have hn : ¬fourB9C15MultirowHit1059 5 (2*m) (2*m+5) := by
    unfold fourB9C15MultirowHit1059
    omega
  exact ⟨hs,ht,⟨hp,hcap,hn⟩,fun u hu=>hcap u hu.1⟩
#print axioms five_gap5_eight_p49_actual1140
#print axioms five_gap5_eight_p48_actual1140
end RectangularH3.Backwards107
