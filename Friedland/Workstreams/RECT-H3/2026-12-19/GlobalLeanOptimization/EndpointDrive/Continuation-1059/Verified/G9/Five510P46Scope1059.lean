import Five510P45Scope1059
import P46RankTopScope1059
namespace RectangularH3.Backwards107

theorem five_5_10_p46_actual1059 :
    Strict 5 5 10 ∧ expected 5 5 10=14 ∧
    10=smallRankHigh0225 5 5 14 ∧ scopeAfterBalancedVariable1059 5 5 10 ∧
    Cap scopeAfterBalancedVariable1059 5 5 10 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩:=five_5_10_p45_actual1059
  have hn : ¬balancedVariableHit1059 5 5 10 := by
    rintro ⟨m,p,t,ha,_⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun u hn=>hcap u hn.1⟩
#print axioms five_5_10_p46_actual1059
end RectangularH3.Backwards107
