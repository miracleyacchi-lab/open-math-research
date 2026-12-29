import Scope990

namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 90000
variable {a b c : ℕ}

theorem wideNecessary (p : Charge101.unmet Unified93.second a b c)
    (ha : 5≤a) (hb : 25000≤b) (w : (2*a-3)*(2*a-3) ≤ b) :
    32≤deficit a b c-L a b ∧ 2*a≤(deficit a b c-L a b)+3 := by
  let d:=deficit a b c-L a b
  obtain ⟨_,small,band⟩:=shortSecond_of_raw p ha
  have hd:32≤d:=by
    by_contra! h
    exact (not_lt_of_ge hb) (small (by change d≤31;omega))
  refine ⟨hd,?_⟩
  change 2*a≤d+3
  by_contra! h
  have u:=Nat.mul_le_mul (show d≤2*a-3 by omega) (show d≤2*a-3 by omega)
  have sq:=u.trans w
  have v:=Nat.mul_le_mul_right d (show 10≤d by omega)
  have t:=Nat.mul_le_mul_right (2*a-3) (show 4≤2*a-3 by omega)
  have e:d*d≤deficit a b c:=by unfold d L at hd sq ⊢;omega
  have bound:2*a≤d+3:=(band (by omega) (by omega) (by change 10*d≤b;omega) e).1
  omega

theorem u2WideClosed : RootPortSecond198 (fun a b c =>
    Charge101.unmet Unified93.second a b c ∧ 5≤a ∧ 25000≤b ∧
      (deficit a b c-L a b≤31 ∨
        ((2*a-3)*(2*a-3)≤b ∧ deficit a b c-L a b<2*a-3))) := by
  intro a b c _ g
  obtain ⟨p,ha,hb,h⟩:=g.1
  exfalso
  rcases h with t | ⟨w,t⟩
  · exact (not_lt_of_ge hb) ((shortSecond_of_raw p ha).2.1 t)
  · have h':=(wideNecessary p ha hb w).2
    omega

theorem u2UniformClosed : RootPortSecond198 (fun a b c =>
    12≤a ∧ 44≤b ∧ (3*L a b≤2*deficit a b c ∨
      ∃ j:ℕ, 5≤j ∧ j+8≤a ∧ 3*j*j+5*j≤2*b ∧ L a b≤(j-2)*(deficit a b c-L a b))) := by
  intro a b c st p lim _ _ _ _ _ _ _ _ _ _ _ _ _ hh
  have strict : deficit a b c < 3*b := by
    by_contra! z
    apply hh
    right;left
    rw [le_antisymm lim z]
    simp
  rcases p.1 with ⟨ha,hb, h | ⟨j,hj,aj,bj,g⟩⟩
  · exact fiveGrid st ha hb h strict
  · exact uniform st hj aj bj g strict

theorem coveredBoxes (P : Scope) : Box193 (fun a b r => P a b r ∧ ¬beyond P a b r) := by
  intro a b r p window
  by_contra fail
  apply p.2
  refine ⟨⟨⟨p.1,?_⟩,?_⟩,?_⟩
  · intro ha hb h
    by_contra! u
    apply fail
    obtain ⟨h4,ab,hr,rb,interval,_,_,he⟩:=window
    obtain ⟨st,eq⟩:=direct_rank_top_window0711 h4 ab hr rb interval
    let c:=smallRankHigh0225 a b r
    have er:expected a b c=r:=eq
    have de:deficit a b c=a*b-r:=by unfold deficit;rw [er]
    rw [←de] at he u
    have lo:3*L a b≤2*deficit a b c:=by unfold L;omega
    intro _ _ _ _ _
    change GridSpan a b c r
    rw [←er]
    rcases h with h|h
    · exact highGrid st h hb lo u
    · exact wideGrid st ha hb lo (by omega) u
  · intro h
    apply fail
    obtain ⟨ha,ab,hr,rb,interval,_⟩:=window
    obtain ⟨st,eq⟩:=direct_rank_top_window0711 ha ab hr rb interval
    let c:=smallRankHigh0225 a b r
    have er:expected a b c=r:=eq
    intro _ _ _ _ _
    change GridSpan a b c r
    rw [←er]
    exact FC.accept985 st h
  · intro grid side
    by_contra! t
    apply fail
    obtain ⟨ha,ab,hr,rb,interval,_,edge,he⟩:=window
    obtain ⟨st,eq⟩:=direct_rank_top_window0711 ha ab hr rb interval
    let c:=smallRankHigh0225 a b r
    have er:expected a b c=r:=eq
    have de:deficit a b c=a*b-r:=by unfold deficit;rw [er]
    rw [←de] at t he
    intro _ _ _ _ _
    change GridSpan a b c r
    rw [←er]
    rcases side with h|h
    · exact boundedFB st h grid.2.1 (grid.2.2.2.2 h) edge he t
    · rw [←de] at h
      exact allIntervals st grid edge he h t

theorem faClosedPart : Box193 (fun a b r =>
    Unified109.finiteA a b r ∧ ¬beyond Unified109.finiteA a b r) := coveredBoxes _

theorem fbClosedPart : Box193 (fun a b r =>
    Charge101.unmetBox Unified93.fb a b r ∧ ¬beyond (Charge101.unmetBox Unified93.fb) a b r) := coveredBoxes _

#print axioms wideNecessary
#print axioms u2WideClosed
#print axioms u2UniformClosed
#print axioms faClosedPart
#print axioms fbClosedPart
end RectangularH3.Reduction980
