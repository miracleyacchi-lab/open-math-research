import P46RankTopScope1059
import P43VariableAllScope1015
namespace RectangularH3.Backwards107

/-- Exactly the newly consumed hit, at the original coordinates. Thus each
remaining fixed positive diagonal has a polynomial width bound. -/
theorem p46_positive_width1059 {a b c : ℕ}
    (ha : 7≤a) (hc : L a b+6≤c)
    (hp : scopeAfterBalancedVariable1059 a b c) :
    b/2<a*(c-L a b)*(2*a-4+(c-L a b))+4*(a*a) := by
  let m:=b/2
  let p:=b%2
  let t:=c-L a b
  have hb : b=2*m+p := by dsimp[m,p];omega
  have hp' : p≤1 := by dsimp[p];omega
  have ht : 6≤t := by dsimp[t];omega
  have hc' : c=b+a-2+t := by dsimp[t];unfold L at *;omega
  by_contra! h
  exact hp.2.2 ⟨m,p,t,ha,hp',ht,hb,hc',h⟩

theorem p46_outer_positive_width1059 {a b c : ℕ}
    (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b)
    (hc : L a b+6≤c) (hp : scopeAfterBalancedVariable1059 a b c) :
    L a b+9≤c ∧ b<2*(a*(c-L a b)*(2*a-4+(c-L a b))+4*(a*a)) := by
  have h := p46_positive_width1059 (by omega) hc hp
  refine ⟨?_,by omega⟩
  by_contra! hsmall
  exact p43_outer_through_eight_no_scope1015 ha ha' hb hc (by omega) hp.1.1.1

#print axioms p46_positive_width1059
#print axioms p46_outer_positive_width1059
end RectangularH3.Backwards107
