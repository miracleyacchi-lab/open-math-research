import NodalPlateau
import SliceBudget
import OddFinal
import ShortPlanes
import FourEven
import OddSlack
import LayeredGate
import PacketDivisible
import PacketDuoAtlas
import PacketShiftGate
import MixedPencilSelect
import NineSixRows
import HighestSevenNine
import EasyShortGrid

/-! One exact checkpoint for Rectangular H3. Only witness-producing paths
are imported. The residual is explicit and is not claimed to be proved. -/
namespace RectangularH3
namespace Submission

def OddBudget (a b c : ℕ) : Prop :=
  let m := (a+b)/2
  5 ≤ a ∧ deficit a b c = L a b+2 ∧ a+b = 2*m+1 ∧
    c ≤ (expected a b c-c)*(m-1)

def FiniteScope (a b c : ℕ) : Prop :=
  (b≤9 ∧ (b=9 → a≤6)) ∨ (a=7 ∧ b=9 ∧ 38≤c ∧ c≤41)

def LowerDivisible (a b c : ℕ) : Prop :=
  13 ≤ a ∧ a ≤ 24 ∧ b ≤ 64 ∧ L a b+5 ≤ c ∧ c+6 ≤ 2*L a b ∧ a ∣ expected a b c

def DivisibleBand (a b c : ℕ) : Prop :=
  L a b≤c ∧ c+6≤2*L a b ∧
    (b ∣ expected a b c ∨ (a ∣ expected a b c ∧ 2*b+2≤a+c))

/-- The single interface left for a future unconditional proof. -/
structure Residual (a b c : ℕ) : Prop where
  pastNodal : L a b+1 < deficit a b c
  notDiagonal : c ≠ L a b
  pastSlice : expected a b c < sliceCount a b (sliceOwners a c (expected a b c))
  notFourShort : a=4 → L a b ≤ c
  notFiniteScope : ¬ FiniteScope a b c
  notEvenBudget : deficit a b c = L a b+2 → ¬ Even (a+b)
  notOddBudget : ¬ OddBudget a b c
  notMixedPencil : ¬ Packing.MixedPencilCheck a b c
  notDivisibleBand : ¬ DivisibleBand a b c
  notLowerDivisible : ¬ LowerDivisible a b c
  notLayered : ¬ Packet.HasLayerCover a b c
  notShift : ¬ ∃ code, Packet.Shift.check a b c code = true
  notShortEasy : ¬ ShortPlateau.EasyShortEight a b c

abbrev Remaining : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → GridSpan a b c (expected a b c)

/-- Compile the remaining obligation into the literal official grid theorem. -/
theorem exact_iff_remaining : H3Exact ↔ Remaining := by
  constructor
  · exact fun h a b c hs _ => exact_iff_grid.mp h a b c hs
  · intro h
    apply exact_iff_grid.mpr
    intro a b c hs
    classical
    by_cases hn : deficit a b c ≤ L a b+1
    · exact Nodal.penultimate_grid hs hn
    by_cases hd : c=L a b
    · have ha : 3 ≤ a := (by decide : 3≤4).trans hs.first
      exact ShortJoint.diagonal_all ha (ha.trans hs.ordered₁) hd
    by_cases hslice : sliceCount a b (sliceOwners a c (expected a b c)) ≤ expected a b c
    · exact grid_of_slice_budget hs.ordered₁ (Nat.zero_lt_of_lt hs.ordered₂) hslice
    by_cases hfour : a=4 ∧ c<L a b
    · obtain ⟨rfl,hh⟩ := hfour
      exact ShortPlanes.four_short_grid b c hs.ordered₁ hs.ordered₂ hh
    by_cases hf : FiniteScope a b c
    · rcases hf with ⟨hb,hlim⟩ | ⟨rfl,rfl,hl,hu⟩
      · exact grid_through_nine_six_rows a b c hs hb hlim
      · exact QuotientBinary.grid_7_9_top_plateau hl hu
    by_cases he : deficit a b c = L a b+2 ∧ Even (a+b)
    · exact Four.even_grid hs he.1 he.2
    by_cases ho : OddBudget a b c
    · obtain ⟨ha,hE,hab,hc⟩ := ho
      exact Four.odd_slack_grid hs ha hE hab hc
    by_cases hp : Packing.MixedPencilCheck a b c
    · exact Packing.grid_of_mixed_pencil_check hs hp
    by_cases hb : DivisibleBand a b c
    · obtain ⟨hl,hu,hdiv | ⟨hdiv,hq⟩⟩ := hb
      · exact Packet.transposed_lower hs hdiv hl hu
      · exact Packet.divisible_lower hs hdiv hl hq hu
    by_cases hl : LowerDivisible a b c
    · obtain ⟨ha,ha',hb',hl',hu,hh⟩ := hl
      exact Packet.lower_divisible_complete hs ha ha' hb' hl' hu hh
    by_cases hL : Packet.HasLayerCover a b c
    · exact Packet.grid_of_layer_cover hs hL
    by_cases hshift : ∃ code, Packet.Shift.check a b c code = true
    · obtain ⟨code,hh⟩ := hshift
      exact Packet.Shift.gate hs.first (Nat.zero_lt_of_lt hs.ordered₂) hh
    by_cases hshort : ShortPlateau.EasyShortEight a b c
    · exact ShortPlateau.grid_of_easy_short_eight hs hshort
    exact h a b c hs ⟨by omega,hd,by omega,
      fun ha => Nat.le_of_not_gt (fun hc => hfour ⟨ha,hc⟩),hf,
      fun hE hev => he ⟨hE,hev⟩,ho,hp,hb,hl,hL,hshift,hshort⟩

theorem inclusive_of_remaining (h : Remaining) {a b c : ℕ} (hi : Inclusive a b c) :
    GridSpan a b c (expected a b c) :=
  Boundary.inclusive_of_exact (exact_iff_remaining.mpr h) hi

#print axioms exact_iff_remaining
#print axioms inclusive_of_remaining
end Submission
end RectangularH3
