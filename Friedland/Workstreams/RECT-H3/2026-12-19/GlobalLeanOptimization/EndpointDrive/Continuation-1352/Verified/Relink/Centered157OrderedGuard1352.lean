import Centered157NativeGates1328

namespace RectangularH3.Backwards107.Centered157Native1352

open ShortPencil.Wide

abbrev PointScope := Nat → Nat → Nat → Prop

-- Byte-for-byte bodies of the original Cap and afterHit, under distinct
-- names so this arithmetic module does not shadow the historical modules.
def PointCap (P : PointScope) (a b c : Nat) : Prop :=
  c + 1 < Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c

def PointAfterHit (P hit : PointScope) : PointScope :=
  fun a b c => P a b c ∧ PointCap P a b c ∧ ¬hit a b c

def PointCuts (P : PointScope) : List PointScope → PointScope
  | [] => P
  | hit::hits => PointCuts (PointAfterHit P hit) hits

inductive Guard
  | gap | otherA | otherB47 | seven | pencilSpare | matching
  | low | second | half | wide | static | quota | remainder | odd | mixed

/-- Only the necessary guard at the literal point is needed.  The
dominance direction is original Hit → guard, not the converse. -/
def guard : Guard → Prop
  | .gap => (157 : Nat) = 25+76+1
  | .otherA => (25 : Nat) ≠ 25
  | .otherB47 => (76 : Nat) = 47
  | .seven => (76 : Nat) = 26 ∨ (25 : Nat) = 41 ∨ (25 : Nat) = 42
  | .pencilSpare =>
      ShortPencil.Wide.Certified 25 76 157 ∨
      76*157 ≤ 1166+(1166/25)*L 76 157 ∨
      25*157 ≤ 1166+(1166/76)*L 25 157
  | .matching => Boundary.Matching.Covers 25 76 157
  | .low => deficit 25 76 157 ≤ L 25 76+9
  | .second => deficit 25 76 157 = L 25 76+2
  | .half => 2*deficit 25 76 157 ≤ 3*76
  | .wide => (350 : Nat) ≤ 76
  | .static => deficit 25 76 157 ≤ 2*L 25 76
  | .quota => (348 : Nat) ≤ 76/2
  | .remainder => 2*(deficit 25 76 157 - L 25 76) ≤ L 25 76
  | .odd => OddGate2320 25 76 157 1166 ∨ OddGate2320 25 157 76 1166 ∨
      OddGate2320 76 157 25 1166
  | .mixed => MixedThreeGate2342 25 76 157 1166 ∨ MixedThreeGate2342 25 157 76 1166 ∨
      MixedThreeGate2342 76 157 25 1166

theorem guard_refuted1352 (g : Guard) : ¬ guard g := by
  have he := centered_157_absolute_data1328.2.2.2.2
  cases g with
  | pencilSpare =>
      exact fun x => x.elim centered_157_not_pencil_or_matching1328.1
        (fun x => x.elim centered_157_not_spare_integer1328.1 centered_157_not_spare_integer1328.2)
  | matching => exact centered_157_not_pencil_or_matching1328.2
  | odd => exact centered_157_not_odd_pencil1328
  | mixed => exact centered_157_not_mixed_pencil1328
  | low | second | half | static | remainder =>
      simp only [guard,he]
      decide +kernel
  | gap | otherA | otherB47 | seven | wide | quota =>
      simp only [guard]
      decide +kernel

/-- Absolute rank change, not a test that silently assumes the next
point survives any earlier cut. -/
theorem absolute_cap1352 (P : PointScope) : PointCap P 25 76 157 := by
  intro _ _
  rw [centered_157_absolute_data1328.2.2.2.1,centered_157_absolute_data1328.2.2.1]
  decide

inductive NecessaryAt157 : List PointScope → List Guard → Prop where
  | nil : NecessaryAt157 [] []
  | cons {H : PointScope} {g : Guard} {Hs : List PointScope} {gs : List Guard}
      (h : H 25 76 157 → guard g) (tail : NecessaryAt157 Hs gs) :
      NecessaryAt157 (H::Hs) (g::gs)

theorem survives_pointcuts1352 {P : PointScope} {hits : List PointScope} {gs : List Guard}
    (ancestry : NecessaryAt157 hits gs) (hP : P 25 76 157) :
    PointCuts P hits 25 76 157 ∧ PointCap (PointCuts P hits) 25 76 157 := by
  induction ancestry generalizing P with
  | nil => exact ⟨hP,absolute_cap1352 _⟩
  | cons h _ ih =>
      apply ih
      exact ⟨hP,absolute_cap1352 _,fun hH => guard_refuted1352 _ (h hH)⟩

/-- One guard for each original P37 cut, in source order. The .otherA
code intentionally over-removes every a≠25, known safe at this point. -/
def p37OrderedGuards1352 : List Guard :=
  [.gap,.gap,.gap,.gap,.otherA,.otherA,.otherA,.gap,.gap,.gap,
   .gap,.otherA,.gap,.otherA,.otherA,.otherA,.otherA,.otherA,.seven,.pencilSpare,
   .pencilSpare,.matching,.otherA,.otherA,.otherA,.otherA,.otherA,.otherA,.otherA,.low,
   .second,.half,.otherA,.second,.otherA,.otherA,.otherA,.otherA,.wide,.half,
   .static,.otherA,.otherA,.otherA,.quota,.otherA,.quota,.second,.remainder,.second,
   .odd,.mixed,.otherA,.otherA,.otherA,.otherA,.otherB47,.otherA]

theorem p37_ordered_guard_count1352 : p37OrderedGuards1352.length = 58 := rfl

theorem original_ancestor_consumer1352 {hits : List PointScope}
    (ancestry : NecessaryAt157 hits p37OrderedGuards1352) :
    Strict 25 76 157 ∧ PointCuts (fun _ _ _ => True) hits 25 76 157 ∧
      PointCap (PointCuts (fun _ _ _ => True) hits) 25 76 157 :=
  ⟨centered_157_absolute_data1328.1,survives_pointcuts1352 ancestry trivial⟩

end RectangularH3.Backwards107.Centered157Native1352
