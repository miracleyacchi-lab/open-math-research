import FBFormerHardNumeric2039
import FBPostDPOldScopeProjection2039
import FinitePostDPExecutableBridge2039

/-! SOURCE-ONLY exact positive original hard-key exclusion.
    Uses selected F arithmetic definitions, not original broad geometry.
    No search, rank evaluation, or scope count asserted. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem formerHardSlots_eq2039 : FormerHardNumeric.slots = ShortPencil.Wide.slots := rfl

theorem formerHardWide_sound2039 {a b c r : Nat}
    (h : FormerHardNumeric.wide a b c r=true) :
      ShortPencil.Wide.Gate a b c r := by
  unfold FormerHardNumeric.wide at h
  have q := of_decide_eq_true h
  rw [formerHardSlots_eq2039,LNumeric_eq2039] at q
  exact q

theorem formerHardOdd_sound2039 {a b c r t u : Nat}
    (h : FormerHardNumeric.oddPay a b c r t u=true) :
      ShortPencil.Wide.OddGate2320 a b c r := by
  unfold FormerHardNumeric.oddPay at h
  have q := of_decide_eq_true h
  rw [LNumeric_eq2039] at q
  obtain ⟨ab,odd,ht,htodd,ta,room,pay,ua,mat⟩ := q
  exact ⟨ab,odd,t,u,ht,htodd,ta,room,pay,ua,mat⟩

theorem formerHardMixed_sound2039 {a b c r t u : Nat}
    (h : FormerHardNumeric.mixedPay a b c r t u=true) :
      ShortPencil.Wide.MixedThreeGate2342 a b c r := by
  unfold FormerHardNumeric.mixedPay at h
  have q := of_decide_eq_true h
  rw [LNumeric_eq2039] at q
  obtain ⟨ab,hc,odd,ht,htodd,ta,room,pay,ua,mat⟩ := q
  exact ⟨ab,hc,odd,t,u,ht,htodd,ta,room,pay,ua,mat⟩

theorem formerHardPencil_sound2039 {a b c r : Nat}
    (h : FormerHardNumeric.pencilHit a b c r=true) :
      CurrentP71.pencil a b c r := by
  unfold FormerHardNumeric.pencilHit at h
  dsimp only at h
  rcases (Bool.or_eq_true _ _).mp h with h|h
  · exact .inl (formerHardWide_sound2039 h)
  rcases (Bool.or_eq_true _ _).mp h with h|h
  · exact .inr (.inl (formerHardOdd_sound2039 h))
  exact .inr (.inr (formerHardMixed_sound2039 h))

theorem formerHardHit_sound2039 (x : RankRow2039)
    (h : FormerHardNumeric.hit2039 x=true)
    (w : literalFiniteWindow0031 x.a x.b x.r) :
    ¬CurrentP71.hard x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r := by
  have er : expected x.a x.b (smallRankHigh0225 x.a x.b x.r)=x.r := by
    obtain ⟨ha,ab,hr,rb,interval,_,_,_⟩ := w
    exact (direct_rank_top_window0711 ha ab hr rb interval).2
  have de : deficit x.a x.b (smallRankHigh0225 x.a x.b x.r)=x.a*x.b-x.r := by
    unfold deficit
    rw [er]
  unfold FormerHardNumeric.hit2039 at h
  dsimp only at h
  rw [rankHighNumeric_eq2039] at h
  intro original
  unfold CurrentP71.hard at original
  apply original
  rcases (Bool.or_eq_true _ _).mp h with hm|hp
  · rcases of_decide_eq_true hm with ha|hb
    · exact .inl (by rw [de]; exact ha)
    · exact .inr (.inl (by rw [de]; exact hb))
  rcases (Bool.or_eq_true _ _).mp hp with h1|hp
  · exact .inr (.inr (.inl (formerHardPencil_sound2039 h1)))
  rcases (Bool.or_eq_true _ _).mp hp with h2|h3
  · exact .inr (.inr (.inr (.inl (formerHardPencil_sound2039 h2))))
  exact .inr (.inr (.inr (.inr (formerHardPencil_sound2039 h3))))

/-- Same accepted original guard type on both current postDP leaves.
    There is NO claim that false means original hard=true. -/
theorem formerHard_oldSound2039 {B : Scope} :
    ∀ x, FormerHardNumeric.hit2039 x=true → ¬ExactRowGuard2039 B x := by
  intro x h guard
  exact originalNotHard_excludes2039 (formerHardHit_sound2039 x h guard.2.1) guard

#print axioms formerHardSlots_eq2039
#print axioms formerHardWide_sound2039
#print axioms formerHardOdd_sound2039
#print axioms formerHardMixed_sound2039
#print axioms formerHardPencil_sound2039
#print axioms formerHardHit_sound2039
#print axioms formerHard_oldSound2039
end RectangularH3.DotFiniteNarrow2039
