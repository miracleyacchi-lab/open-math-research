import P26RankTopCutList0258
import SmallDeficitSaturation0258
import SmallDeficitP26Top0225

namespace RectangularH3.Backwards107

/-- Actual outstanding geometry on the P26 small-deficit leaf. The two
    width parameters remain unbounded. Only the real arithmetic top and
    the 89 definitionally original Hit predicates are used. -/
def P26SmallDeficitPhysicalInputs0258 : Prop :=
  ∀ a b e : Nat, 4≤a → a≤b → L a b≤e → e<a*b → e≤3*b →
    e≤a*b*L a b/(L a b+(b+1)) →
    let r := a*b-e
    let c := smallRankHigh0225 a b r
    smallRankLow0225 a b r≤c →
    (∀ hit ∈ p26OrderedHits0258, ¬hit a b c) →
    GridSpan a b c r

theorem p26_small_deficit_field_iff_physical_inputs0258 :
    (∀ {a b c : Nat}, Strict a b c → p26Guard0225 a b c →
      deficit a b c≤3*b → Goal a b c) ↔ P26SmallDeficitPhysicalInputs0258 := by
  rw [small_deficit_p26_iff_rank_top0225]
  constructor
  · intro h a b e ha hb hLe hE hSmall _hMax
    let r := a*b-e
    let c := smallRankHigh0225 a b r
    have hEpos : 0<e := by unfold L at hLe; omega
    have hRp : 0<r := by dsimp [r]; omega
    have hRt : r<a*b := by dsimp [r]; omega
    have hab : a*b=(a-3)*b+3*b := by rw [←Nat.add_mul]; congr 1; omega
    have hBudget : (a-3)*b≤r := by dsimp [r]; omega
    change smallRankLow0225 a b r≤c →
      (∀ hit ∈ p26OrderedHits0258, ¬hit a b c) → GridSpan a b c r
    intro hNonempty hNoHits
    have ⟨hs,hr,_,_⟩ := (small_deficit_rank_window0225 (Q:=full) ha hb hRp hRt).mpr
      ⟨hBudget,hNonempty,le_rfl,trivial⟩
    have ⟨hp,hCap⟩ := (p26_rank_top_scope_exact0258 hs hRp hRt hr rfl).mpr hNoHits
    exact h a b r ha hb hRp hRt hBudget hNonempty hp hCap
  · intro h a b r ha hb hRp hRt hBudget hNonempty hp hCap
    let c := smallRankHigh0225 a b r
    obtain ⟨hs,hr,hSmall,_⟩ := (small_deficit_rank_window0225 (Q:=full) ha hb hRp hRt).mpr
      ⟨hBudget,hNonempty,le_rfl,trivial⟩
    let e := a*b-r
    have he : deficit a b c=e := by unfold deficit; exact congrArg (a*b-·) hr
    have hBound := deficit_strict_range0258 hs
    rw [he] at hBound hSmall
    have hEq : a*b-e=r := by dsimp [e]; omega
    have hNoHits := (p26_rank_top_scope_exact0258 hs hRp hRt hr rfl).mp ⟨hp,hCap⟩
    have hg := h a b e ha hb hBound.1 (by dsimp [e]; omega) hSmall hBound.2
    dsimp only at hg
    rw [hEq] at hg
    exact hg hNonempty hNoHits

#print axioms p26_small_deficit_field_iff_physical_inputs0258
end RectangularH3.Backwards107
