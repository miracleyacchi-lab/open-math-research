import EvenPairSingleton0005

namespace RectangularH3.ShortPencil.Wide

/-- Here t is the owner count of a *pair*. The internal matching cycle
has t/2 owners per singleton plane. Separate singleton owners are used
only when the ambient third dimension is odd. -/
def EvenPencilGate0005 (a b c r : ℕ) : Prop :=
  a ≤ b ∧ 2 ≤ c ∧ ∃ t u : ℕ, 2 ≤ t ∧ t%2=0 ∧ t ≤ a ∧
    (c/2)*t+u ≤ r ∧ 2*(a*b) ≤ 2*r+t*L a b ∧
    (c%2=0 ∨ u≤a ∧ (a-u)*(b-u)≤r-u)

theorem grid_even_pencil_gate_0005 {a b c r : ℕ} (h : EvenPencilGate0005 a b c r) :
    GridSpan a b c r := by
  rcases h with ⟨hab,hc,t,u,ht,he,hta,hm,hB,hu⟩
  have hL : 2≤a+b := by omega
  have ht' : 2*(t/2)=t := by omega
  have hprod : (2*(c/2))*(t/2)=(c/2)*t := by
    rw [← ht']; ring
  have hmatch : a*b ≤ r+(t/2)*L a b := by
    have htl : 2*((t/2)*L a b)=t*L a b := by rw [← Nat.mul_assoc,ht']
    omega
  by_cases hp : c%2=0
  · have hc' : 2*(c/2)=c := by omega
    have heq : c*(t/2)=(c/2)*t := by rwa [hc'] at hprod
    apply Boundary.Matching.grid_of_matching_budget (t:=t/2)
      (by omega) (by omega) hc hL ?_ hmatch
    omega
  · obtain ⟨hua,hus⟩ := hu.resolve_left hp
    have hcc : 2*(c/2)+1=c := by omega
    rw [← hcc]
    apply Boundary.Matching.grid_matching_and_singleton_0005 (t:=t/2) (u:=u)
      (by omega) (by omega) (by omega) ?_
      (Boundary.Matching.finite_budget (by omega) (by omega) hL hmatch)
      hua (hua.trans hab) hus
    omega

#print axioms grid_even_pencil_gate_0005
end RectangularH3.ShortPencil.Wide
