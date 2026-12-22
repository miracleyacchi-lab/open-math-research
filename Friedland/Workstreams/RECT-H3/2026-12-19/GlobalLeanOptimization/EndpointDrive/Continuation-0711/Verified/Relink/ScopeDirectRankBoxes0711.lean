import ScopeDirectLeaves0711
namespace RectangularH3.Backwards107

/-- Same three (a,b,r) boxes; the guard is the actual Scope and true top,
not an expanded list of ancestor predicates. -/
def DirectFiniteRankBox0711 (a b r : ℕ) : Prop :=
  (13≤a ∧ a≤24 ∧ b≤64 ∧ r≤1343) ∨
  (25≤a ∧ a≤47 ∧ b<4*a ∧ b≤187 ∧ r≤8227) ∨
  (25≤a ∧ a≤47 ∧ 4*a≤b ∧ b<400*a ∧ b≤18799 ∧ r≤827155)

def DirectFiniteRankBoxInputs0711 (P : Scope) : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<a*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    DirectFiniteRankBox0711 a b r →
    L a b+5≤smallRankHigh0225 a b r →
    3*b<a*b-r →
    P a b (smallRankHigh0225 a b r) →
    GridSpan a b (smallRankHigh0225 a b r) r

theorem direct_rank_top_window0711 {a b r : ℕ}
    (ha : 4≤a) (hb : a≤b) (hr : 0<r) (hE : r<a*b)
    (hne : smallRankLow0225 a b r≤smallRankHigh0225 a b r) :
    Strict a b (smallRankHigh0225 a b r) ∧
    expected a b (smallRankHigh0225 a b r)=r := by
  have hlo : b+1≤smallRankHigh0225 a b r := (le_max_left _ _).trans hne
  have hup : smallRankHigh0225 a b r≤Upper a b-1 := min_le_left _ _
  have hUpPos : 0<Upper a b := by
    unfold Upper
    have h1 : 0<a-1 := by omega
    have h2 : 0<b-1 := by omega
    exact Nat.mul_pos h1 h2
  have hs : Strict a b (smallRankHigh0225 a b r) := ⟨ha,hb,by omega,by omega⟩
  exact ⟨hs,(small_deficit_plateau_interval0143 hs hr hE).mpr
    ⟨(le_max_right _ _).trans hne,min_le_right _ _⟩⟩

theorem direct_finite_rank_box_inputs_iff0711 (P : Scope) :
    DirectFiniteLeafInputs0711 (ScopeRankTopGuard0711 P) ↔
      DirectFiniteRankBoxInputs0711 P := by
  constructor
  · intro h a b r ha hb hr hE hne hbox hl hd hp
    obtain ⟨hs,he⟩ := direct_rank_top_window0711 ha hb hr hE hne
    have hguard : ScopeRankTopGuard0711 P a b (smallRankHigh0225 a b r) :=
      ⟨hp,by rw [he]⟩
    have hreg : DirectFiniteLeafRegion0711 a b := by
      rcases hbox with ⟨ha,hA,hb,_⟩|⟨ha,hA,hB,_,_⟩|⟨ha,hA,_,hB,_,_⟩
      · exact .inl ⟨ha,hA,hb⟩
      · exact .inr ⟨ha,hA,by omega⟩
      · exact .inr ⟨ha,hA,hB⟩
    have hdef : 3*b<deficit a b (smallRankHigh0225 a b r) := by
      unfold deficit
      rwa [he]
    have hg := h hs hguard hl hdef hreg
    rwa [he] at hg
  · intro h a b c hs hg hl hd hreg
    let r := expected a b c
    have hRange : 0<r ∧ r<a*b := strict_rank_range0143 hs
    have hwin := (small_deficit_plateau_interval0143 hs hRange.1 hRange.2).mp (rfl : expected a b c=r)
    have hlow : smallRankLow0225 a b r≤c := max_le (by have := hs.ordered₂; omega) hwin.1
    have htop : c=smallRankHigh0225 a b r := hg.2
    have hbox : DirectFiniteRankBox0711 a b r := direct_finite_leaf_rank_bounds0711 hs hd hreg
    have hdef : 3*b<a*b-r := hd
    have H := h a b r hs.first hs.ordered₁ hRange.1 hRange.2
      (htop ▸ hlow) hbox (by rwa [←htop]) hdef (by rw [←htop]; exact hg.1)
    change GridSpan a b c r
    rwa [←htop] at H

theorem scope_rank_top_iff_direct_boxes0711 (P : Scope) :
    ScopeRankTopInputs0711 P ↔
      DirectUnboundedInputs0711 (ScopeRankTopGuard0711 P) ∧
      DirectFiniteRankBoxInputs0711 P :=
  (scope_rank_top_iff_direct_leaves0711 P).trans
    (and_congr_right fun _ => direct_finite_rank_box_inputs_iff0711 P)

#print axioms direct_rank_top_window0711
#print axioms direct_finite_rank_box_inputs_iff0711
#print axioms scope_rank_top_iff_direct_boxes0711
end RectangularH3.Backwards107
