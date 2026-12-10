import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule27
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35
import ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37
import ResearchVerification.Friedland.SquareH2.SatelliteRawIntegration
import ResearchVerification.Friedland.UniversalSquareGrowth

/-! Exact dispatch of the 508 existing odd arithmetic schedules
through the original normalized overmark and pair geometry.
The eleven literal exceptions and the two infinite analytic
regions remain explicitly stated inputs. This module does not
re-run the schedule search or introduce new tensor witnesses. -/

namespace ResearchVerification.Friedland.SquareH2.OddFiniteIntegration

open SquareWidthAnchors
open scoped Nat

/-- The exact eleven literal exceptions of the retained odd paper.
Their existing GF(1009) proof certificates have not yet been
ported to this theorem. -/
def exceptions : List (ℕ × ℕ) :=
  [(15,15),(15,17),(15,26),(17,18),(17,35),(19,23),(21,23),(21,26),(23,23),(23,24),(23,26)]

def LiteralExceptions : Prop :=
  ∀ a m : ℕ,(a,m) ∈ exceptions → BoundedSquare a m

/-- One previously stored arithmetic configuration gives the
literal bounded integer witness, with its original quantifiers. -/
theorem of_valid (s m : ℕ) (hs : 0 < s) (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (rows : Array (Array ℕ)) (h : OddCountSchedule.Valid s m hs rows) :
    BoundedSquare (2*s+1) m :=
  OddHeadScheduleIntegration.bounded_of_valid
    SatelliteRawIntegration.normalized_overmark s m hs ha hm rows h

/-- Exhaustive finite arithmetic enumeration using the previously
proved coarse cutoff. It does not evaluate any tensor certificate. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_15 : ∀ w : Fin 2552,
    15 ≤ w.val → (w.val < 17 ∨ expected 15 w.val < expected 15 (w.val-2)+15) →
    w.val ∈ [15,16,17,18,19,20,21,22,23,24,25,26,29,30,33,36,39,42,45,50,55,62,69,78,91,110,135,176,247,416,1261] := by
  decide +kernel

theorem anchor_15 (hex : LiteralExceptions) (m : ℕ) (ha : Anchor 15 m)
    (hm : m ≤ 2551) : BoundedSquare 15 m := by
  have hmem : m ∈ [15,16,17,18,19,20,21,22,23,24,25,26,29,30,33,36,39,42,45,50,55,62,69,78,91,110,135,176,247,416,1261] :=
    anchor_list_15 ⟨m,by omega⟩ ha.1 ha.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hex 15 15 (by decide)
  · exact of_valid 7 16 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w16 OddFiniteSchedule15.valid_16
  · exact hex 15 17 (by decide)
  · exact of_valid 7 18 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w18 OddFiniteSchedule15.valid_18
  · exact of_valid 7 19 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w19 OddFiniteSchedule15.valid_19
  · exact of_valid 7 20 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w20 OddFiniteSchedule15.valid_20
  · exact of_valid 7 21 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w21 OddFiniteSchedule15.valid_21
  · exact of_valid 7 22 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w22 OddFiniteSchedule15.valid_22
  · exact of_valid 7 23 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w23 OddFiniteSchedule15.valid_23
  · exact of_valid 7 24 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w24 OddFiniteSchedule15.valid_24
  · exact of_valid 7 25 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w25 OddFiniteSchedule15.valid_25
  · exact hex 15 26 (by decide)
  · exact of_valid 7 29 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w29 OddFiniteSchedule15.valid_29
  · exact of_valid 7 30 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w30 OddFiniteSchedule15.valid_30
  · exact of_valid 7 33 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w33 OddFiniteSchedule15.valid_33
  · exact of_valid 7 36 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w36 OddFiniteSchedule15.valid_36
  · exact of_valid 7 39 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w39 OddFiniteSchedule15.valid_39
  · exact of_valid 7 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w42 OddFiniteSchedule15.valid_42
  · exact of_valid 7 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w45 OddFiniteSchedule15.valid_45
  · exact of_valid 7 50 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w50 OddFiniteSchedule15.valid_50
  · exact of_valid 7 55 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w55 OddFiniteSchedule15.valid_55
  · exact of_valid 7 62 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w62 OddFiniteSchedule15.valid_62
  · exact of_valid 7 69 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w69 OddFiniteSchedule15.valid_69
  · exact of_valid 7 78 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w78 OddFiniteSchedule15.valid_78
  · exact of_valid 7 91 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w91 OddFiniteSchedule15.valid_91
  · exact of_valid 7 110 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w110 OddFiniteSchedule15.valid_110
  · exact of_valid 7 135 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w135 OddFiniteSchedule15.valid_135
  · exact of_valid 7 176 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w176 OddFiniteSchedule15.valid_176
  · exact of_valid 7 247 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w247 OddFiniteSchedule15.valid_247
  · exact of_valid 7 416 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w416 OddFiniteSchedule15.valid_416
  · exact of_valid 7 1261 (by decide) (by decide) (by decide)
      OddFiniteSchedule15.w1261 OddFiniteSchedule15.valid_1261

theorem all_15 (hex : LiteralExceptions) (m : ℕ) (hm : 15 ≤ m) :
    BoundedSquare 15 m := by
  apply all_widths_of_anchors 15 (by decide) (BoundedSquare 15) _ _ m hm
  · intro w hw hb
    exact anchor_15 hex w hw (by exact hb)
  · intro w hw he h
    exact UniversalSquareGrowth.odd_width_step 7 w (by decide) hw he h

/-- Exhaustive finite arithmetic enumeration using the previously
proved coarse cutoff. It does not evaluate any tensor certificate. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_17 : ∀ w : Fin 3844,
    17 ≤ w.val → (w.val < 19 ∨ expected 17 w.val < expected 17 (w.val-2)+17) →
    w.val ∈ [17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,38,41,42,45,48,51,56,59,64,69,76,85,94,105,120,141,168,205,266,375,630,1905] := by
  decide +kernel

theorem anchor_17 (hex : LiteralExceptions) (m : ℕ) (ha : Anchor 17 m)
    (hm : m ≤ 3843) : BoundedSquare 17 m := by
  have hmem : m ∈ [17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,38,41,42,45,48,51,56,59,64,69,76,85,94,105,120,141,168,205,266,375,630,1905] :=
    anchor_list_17 ⟨m,by omega⟩ ha.1 ha.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_valid 8 17 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w17 OddFiniteSchedule17.valid_17
  · exact hex 17 18 (by decide)
  · exact of_valid 8 19 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w19 OddFiniteSchedule17.valid_19
  · exact of_valid 8 20 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w20 OddFiniteSchedule17.valid_20
  · exact of_valid 8 21 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w21 OddFiniteSchedule17.valid_21
  · exact of_valid 8 22 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w22 OddFiniteSchedule17.valid_22
  · exact of_valid 8 23 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w23 OddFiniteSchedule17.valid_23
  · exact of_valid 8 24 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w24 OddFiniteSchedule17.valid_24
  · exact of_valid 8 25 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w25 OddFiniteSchedule17.valid_25
  · exact of_valid 8 26 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w26 OddFiniteSchedule17.valid_26
  · exact of_valid 8 27 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w27 OddFiniteSchedule17.valid_27
  · exact of_valid 8 28 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w28 OddFiniteSchedule17.valid_28
  · exact of_valid 8 29 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w29 OddFiniteSchedule17.valid_29
  · exact of_valid 8 30 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w30 OddFiniteSchedule17.valid_30
  · exact of_valid 8 33 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w33 OddFiniteSchedule17.valid_33
  · exact of_valid 8 34 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w34 OddFiniteSchedule17.valid_34
  · exact hex 17 35 (by decide)
  · exact of_valid 8 38 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w38 OddFiniteSchedule17.valid_38
  · exact of_valid 8 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w41 OddFiniteSchedule17.valid_41
  · exact of_valid 8 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w42 OddFiniteSchedule17.valid_42
  · exact of_valid 8 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w45 OddFiniteSchedule17.valid_45
  · exact of_valid 8 48 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w48 OddFiniteSchedule17.valid_48
  · exact of_valid 8 51 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w51 OddFiniteSchedule17.valid_51
  · exact of_valid 8 56 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w56 OddFiniteSchedule17.valid_56
  · exact of_valid 8 59 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w59 OddFiniteSchedule17.valid_59
  · exact of_valid 8 64 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w64 OddFiniteSchedule17.valid_64
  · exact of_valid 8 69 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w69 OddFiniteSchedule17.valid_69
  · exact of_valid 8 76 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w76 OddFiniteSchedule17.valid_76
  · exact of_valid 8 85 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w85 OddFiniteSchedule17.valid_85
  · exact of_valid 8 94 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w94 OddFiniteSchedule17.valid_94
  · exact of_valid 8 105 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w105 OddFiniteSchedule17.valid_105
  · exact of_valid 8 120 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w120 OddFiniteSchedule17.valid_120
  · exact of_valid 8 141 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w141 OddFiniteSchedule17.valid_141
  · exact of_valid 8 168 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w168 OddFiniteSchedule17.valid_168
  · exact of_valid 8 205 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w205 OddFiniteSchedule17.valid_205
  · exact of_valid 8 266 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w266 OddFiniteSchedule17.valid_266
  · exact of_valid 8 375 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w375 OddFiniteSchedule17.valid_375
  · exact of_valid 8 630 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w630 OddFiniteSchedule17.valid_630
  · exact of_valid 8 1905 (by decide) (by decide) (by decide)
      OddFiniteSchedule17.w1905 OddFiniteSchedule17.valid_1905

theorem all_17 (hex : LiteralExceptions) (m : ℕ) (hm : 17 ≤ m) :
    BoundedSquare 17 m := by
  apply all_widths_of_anchors 17 (by decide) (BoundedSquare 17) _ _ m hm
  · intro w hw hb
    exact anchor_17 hex w hw (by exact hb)
  · intro w hw he h
    exact UniversalSquareGrowth.odd_width_step 8 w (by decide) hw he h

/-- Exhaustive finite arithmetic enumeration using the previously
proved coarse cutoff. It does not evaluate any tensor certificate. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_19 : ∀ w : Fin 5512,
    19 ≤ w.val → (w.val < 21 ∨ expected 19 w.val < expected 19 (w.val-2)+19) →
    w.val ∈ [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,40,41,42,45,46,49,50,53,56,59,62,67,70,75,82,87,94,103,112,123,136,153,176,203,242,297,384,541,908,2737] := by
  decide +kernel

theorem anchor_19 (hex : LiteralExceptions) (m : ℕ) (ha : Anchor 19 m)
    (hm : m ≤ 5511) : BoundedSquare 19 m := by
  have hmem : m ∈ [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,40,41,42,45,46,49,50,53,56,59,62,67,70,75,82,87,94,103,112,123,136,153,176,203,242,297,384,541,908,2737] :=
    anchor_list_19 ⟨m,by omega⟩ ha.1 ha.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_valid 9 19 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w19 OddFiniteSchedule19.valid_19
  · exact of_valid 9 20 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w20 OddFiniteSchedule19.valid_20
  · exact of_valid 9 21 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w21 OddFiniteSchedule19.valid_21
  · exact of_valid 9 22 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w22 OddFiniteSchedule19.valid_22
  · exact hex 19 23 (by decide)
  · exact of_valid 9 24 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w24 OddFiniteSchedule19.valid_24
  · exact of_valid 9 25 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w25 OddFiniteSchedule19.valid_25
  · exact of_valid 9 26 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w26 OddFiniteSchedule19.valid_26
  · exact of_valid 9 27 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w27 OddFiniteSchedule19.valid_27
  · exact of_valid 9 28 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w28 OddFiniteSchedule19.valid_28
  · exact of_valid 9 29 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w29 OddFiniteSchedule19.valid_29
  · exact of_valid 9 30 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w30 OddFiniteSchedule19.valid_30
  · exact of_valid 9 31 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w31 OddFiniteSchedule19.valid_31
  · exact of_valid 9 32 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w32 OddFiniteSchedule19.valid_32
  · exact of_valid 9 33 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w33 OddFiniteSchedule19.valid_33
  · exact of_valid 9 34 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w34 OddFiniteSchedule19.valid_34
  · exact of_valid 9 35 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w35 OddFiniteSchedule19.valid_35
  · exact of_valid 9 36 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w36 OddFiniteSchedule19.valid_36
  · exact of_valid 9 37 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w37 OddFiniteSchedule19.valid_37
  · exact of_valid 9 40 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w40 OddFiniteSchedule19.valid_40
  · exact of_valid 9 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w41 OddFiniteSchedule19.valid_41
  · exact of_valid 9 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w42 OddFiniteSchedule19.valid_42
  · exact of_valid 9 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w45 OddFiniteSchedule19.valid_45
  · exact of_valid 9 46 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w46 OddFiniteSchedule19.valid_46
  · exact of_valid 9 49 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w49 OddFiniteSchedule19.valid_49
  · exact of_valid 9 50 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w50 OddFiniteSchedule19.valid_50
  · exact of_valid 9 53 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w53 OddFiniteSchedule19.valid_53
  · exact of_valid 9 56 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w56 OddFiniteSchedule19.valid_56
  · exact of_valid 9 59 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w59 OddFiniteSchedule19.valid_59
  · exact of_valid 9 62 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w62 OddFiniteSchedule19.valid_62
  · exact of_valid 9 67 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w67 OddFiniteSchedule19.valid_67
  · exact of_valid 9 70 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w70 OddFiniteSchedule19.valid_70
  · exact of_valid 9 75 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w75 OddFiniteSchedule19.valid_75
  · exact of_valid 9 82 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w82 OddFiniteSchedule19.valid_82
  · exact of_valid 9 87 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w87 OddFiniteSchedule19.valid_87
  · exact of_valid 9 94 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w94 OddFiniteSchedule19.valid_94
  · exact of_valid 9 103 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w103 OddFiniteSchedule19.valid_103
  · exact of_valid 9 112 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w112 OddFiniteSchedule19.valid_112
  · exact of_valid 9 123 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w123 OddFiniteSchedule19.valid_123
  · exact of_valid 9 136 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w136 OddFiniteSchedule19.valid_136
  · exact of_valid 9 153 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w153 OddFiniteSchedule19.valid_153
  · exact of_valid 9 176 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w176 OddFiniteSchedule19.valid_176
  · exact of_valid 9 203 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w203 OddFiniteSchedule19.valid_203
  · exact of_valid 9 242 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w242 OddFiniteSchedule19.valid_242
  · exact of_valid 9 297 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w297 OddFiniteSchedule19.valid_297
  · exact of_valid 9 384 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w384 OddFiniteSchedule19.valid_384
  · exact of_valid 9 541 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w541 OddFiniteSchedule19.valid_541
  · exact of_valid 9 908 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w908 OddFiniteSchedule19.valid_908
  · exact of_valid 9 2737 (by decide) (by decide) (by decide)
      OddFiniteSchedule19.w2737 OddFiniteSchedule19.valid_2737

theorem all_19 (hex : LiteralExceptions) (m : ℕ) (hm : 19 ≤ m) :
    BoundedSquare 19 m := by
  apply all_widths_of_anchors 19 (by decide) (BoundedSquare 19) _ _ m hm
  · intro w hw hb
    exact anchor_19 hex w hw (by exact hb)
  · intro w hw he h
    exact UniversalSquareGrowth.odd_width_step 9 w (by decide) hw he h

/-- Exhaustive finite arithmetic enumeration using the previously
proved coarse cutoff. It does not evaluate any tensor certificate. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_21 : ∀ w : Fin 7604,
    21 ≤ w.val → (w.val < 23 ∨ expected 21 w.val < expected 21 (w.val-2)+21) →
    w.val ∈ [21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,47,48,49,52,53,56,57,60,63,66,69,72,75,80,83,88,93,100,107,114,123,132,143,156,171,190,215,244,283,336,413,532,749,1254,3781] := by
  decide +kernel

theorem anchor_21 (hex : LiteralExceptions) (m : ℕ) (ha : Anchor 21 m)
    (hm : m ≤ 7603) : BoundedSquare 21 m := by
  have hmem : m ∈ [21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,47,48,49,52,53,56,57,60,63,66,69,72,75,80,83,88,93,100,107,114,123,132,143,156,171,190,215,244,283,336,413,532,749,1254,3781] :=
    anchor_list_21 ⟨m,by omega⟩ ha.1 ha.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_valid 10 21 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w21 OddFiniteSchedule21.valid_21
  · exact of_valid 10 22 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w22 OddFiniteSchedule21.valid_22
  · exact hex 21 23 (by decide)
  · exact of_valid 10 24 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w24 OddFiniteSchedule21.valid_24
  · exact of_valid 10 25 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w25 OddFiniteSchedule21.valid_25
  · exact hex 21 26 (by decide)
  · exact of_valid 10 27 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w27 OddFiniteSchedule21.valid_27
  · exact of_valid 10 28 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w28 OddFiniteSchedule21.valid_28
  · exact of_valid 10 29 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w29 OddFiniteSchedule21.valid_29
  · exact of_valid 10 30 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w30 OddFiniteSchedule21.valid_30
  · exact of_valid 10 31 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w31 OddFiniteSchedule21.valid_31
  · exact of_valid 10 32 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w32 OddFiniteSchedule21.valid_32
  · exact of_valid 10 33 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w33 OddFiniteSchedule21.valid_33
  · exact of_valid 10 34 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w34 OddFiniteSchedule21.valid_34
  · exact of_valid 10 35 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w35 OddFiniteSchedule21.valid_35
  · exact of_valid 10 36 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w36 OddFiniteSchedule21.valid_36
  · exact of_valid 10 37 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w37 OddFiniteSchedule21.valid_37
  · exact of_valid 10 38 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w38 OddFiniteSchedule21.valid_38
  · exact of_valid 10 39 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w39 OddFiniteSchedule21.valid_39
  · exact of_valid 10 40 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w40 OddFiniteSchedule21.valid_40
  · exact of_valid 10 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w41 OddFiniteSchedule21.valid_41
  · exact of_valid 10 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w42 OddFiniteSchedule21.valid_42
  · exact of_valid 10 43 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w43 OddFiniteSchedule21.valid_43
  · exact of_valid 10 44 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w44 OddFiniteSchedule21.valid_44
  · exact of_valid 10 47 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w47 OddFiniteSchedule21.valid_47
  · exact of_valid 10 48 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w48 OddFiniteSchedule21.valid_48
  · exact of_valid 10 49 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w49 OddFiniteSchedule21.valid_49
  · exact of_valid 10 52 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w52 OddFiniteSchedule21.valid_52
  · exact of_valid 10 53 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w53 OddFiniteSchedule21.valid_53
  · exact of_valid 10 56 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w56 OddFiniteSchedule21.valid_56
  · exact of_valid 10 57 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w57 OddFiniteSchedule21.valid_57
  · exact of_valid 10 60 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w60 OddFiniteSchedule21.valid_60
  · exact of_valid 10 63 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w63 OddFiniteSchedule21.valid_63
  · exact of_valid 10 66 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w66 OddFiniteSchedule21.valid_66
  · exact of_valid 10 69 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w69 OddFiniteSchedule21.valid_69
  · exact of_valid 10 72 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w72 OddFiniteSchedule21.valid_72
  · exact of_valid 10 75 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w75 OddFiniteSchedule21.valid_75
  · exact of_valid 10 80 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w80 OddFiniteSchedule21.valid_80
  · exact of_valid 10 83 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w83 OddFiniteSchedule21.valid_83
  · exact of_valid 10 88 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w88 OddFiniteSchedule21.valid_88
  · exact of_valid 10 93 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w93 OddFiniteSchedule21.valid_93
  · exact of_valid 10 100 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w100 OddFiniteSchedule21.valid_100
  · exact of_valid 10 107 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w107 OddFiniteSchedule21.valid_107
  · exact of_valid 10 114 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w114 OddFiniteSchedule21.valid_114
  · exact of_valid 10 123 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w123 OddFiniteSchedule21.valid_123
  · exact of_valid 10 132 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w132 OddFiniteSchedule21.valid_132
  · exact of_valid 10 143 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w143 OddFiniteSchedule21.valid_143
  · exact of_valid 10 156 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w156 OddFiniteSchedule21.valid_156
  · exact of_valid 10 171 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w171 OddFiniteSchedule21.valid_171
  · exact of_valid 10 190 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w190 OddFiniteSchedule21.valid_190
  · exact of_valid 10 215 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w215 OddFiniteSchedule21.valid_215
  · exact of_valid 10 244 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w244 OddFiniteSchedule21.valid_244
  · exact of_valid 10 283 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w283 OddFiniteSchedule21.valid_283
  · exact of_valid 10 336 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w336 OddFiniteSchedule21.valid_336
  · exact of_valid 10 413 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w413 OddFiniteSchedule21.valid_413
  · exact of_valid 10 532 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w532 OddFiniteSchedule21.valid_532
  · exact of_valid 10 749 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w749 OddFiniteSchedule21.valid_749
  · exact of_valid 10 1254 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w1254 OddFiniteSchedule21.valid_1254
  · exact of_valid 10 3781 (by decide) (by decide) (by decide)
      OddFiniteSchedule21.w3781 OddFiniteSchedule21.valid_3781

theorem all_21 (hex : LiteralExceptions) (m : ℕ) (hm : 21 ≤ m) :
    BoundedSquare 21 m := by
  apply all_widths_of_anchors 21 (by decide) (BoundedSquare 21) _ _ m hm
  · intro w hw hb
    exact anchor_21 hex w hw (by exact hb)
  · intro w hw he h
    exact UniversalSquareGrowth.odd_width_step 10 w (by decide) hw he h

/-- Exhaustive finite arithmetic enumeration using the previously
proved coarse cutoff. It does not evaluate any tensor certificate. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_23 : ∀ w : Fin 10168,
    23 ≤ w.val → (w.val < 25 ∨ expected 23 w.val < expected 23 (w.val-2)+23) →
    w.val ∈ [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,51,52,53,54,57,58,59,62,63,66,69,70,73,76,79,82,87,90,93,98,103,108,115,120,127,136,145,154,165,178,193,210,231,258,289,328,381,452,553,714,1005,1680,5061] := by
  decide +kernel

theorem anchor_23 (hex : LiteralExceptions) (m : ℕ) (ha : Anchor 23 m)
    (hm : m ≤ 10167) : BoundedSquare 23 m := by
  have hmem : m ∈ [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,51,52,53,54,57,58,59,62,63,66,69,70,73,76,79,82,87,90,93,98,103,108,115,120,127,136,145,154,165,178,193,210,231,258,289,328,381,452,553,714,1005,1680,5061] :=
    anchor_list_23 ⟨m,by omega⟩ ha.1 ha.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hex 23 23 (by decide)
  · exact hex 23 24 (by decide)
  · exact of_valid 11 25 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w25 OddFiniteSchedule23.valid_25
  · exact hex 23 26 (by decide)
  · exact of_valid 11 27 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w27 OddFiniteSchedule23.valid_27
  · exact of_valid 11 28 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w28 OddFiniteSchedule23.valid_28
  · exact of_valid 11 29 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w29 OddFiniteSchedule23.valid_29
  · exact of_valid 11 30 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w30 OddFiniteSchedule23.valid_30
  · exact of_valid 11 31 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w31 OddFiniteSchedule23.valid_31
  · exact of_valid 11 32 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w32 OddFiniteSchedule23.valid_32
  · exact of_valid 11 33 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w33 OddFiniteSchedule23.valid_33
  · exact of_valid 11 34 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w34 OddFiniteSchedule23.valid_34
  · exact of_valid 11 35 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w35 OddFiniteSchedule23.valid_35
  · exact of_valid 11 36 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w36 OddFiniteSchedule23.valid_36
  · exact of_valid 11 37 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w37 OddFiniteSchedule23.valid_37
  · exact of_valid 11 38 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w38 OddFiniteSchedule23.valid_38
  · exact of_valid 11 39 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w39 OddFiniteSchedule23.valid_39
  · exact of_valid 11 40 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w40 OddFiniteSchedule23.valid_40
  · exact of_valid 11 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w41 OddFiniteSchedule23.valid_41
  · exact of_valid 11 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w42 OddFiniteSchedule23.valid_42
  · exact of_valid 11 43 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w43 OddFiniteSchedule23.valid_43
  · exact of_valid 11 44 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w44 OddFiniteSchedule23.valid_44
  · exact of_valid 11 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w45 OddFiniteSchedule23.valid_45
  · exact of_valid 11 46 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w46 OddFiniteSchedule23.valid_46
  · exact of_valid 11 47 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w47 OddFiniteSchedule23.valid_47
  · exact of_valid 11 48 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w48 OddFiniteSchedule23.valid_48
  · exact of_valid 11 51 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w51 OddFiniteSchedule23.valid_51
  · exact of_valid 11 52 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w52 OddFiniteSchedule23.valid_52
  · exact of_valid 11 53 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w53 OddFiniteSchedule23.valid_53
  · exact of_valid 11 54 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w54 OddFiniteSchedule23.valid_54
  · exact of_valid 11 57 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w57 OddFiniteSchedule23.valid_57
  · exact of_valid 11 58 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w58 OddFiniteSchedule23.valid_58
  · exact of_valid 11 59 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w59 OddFiniteSchedule23.valid_59
  · exact of_valid 11 62 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w62 OddFiniteSchedule23.valid_62
  · exact of_valid 11 63 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w63 OddFiniteSchedule23.valid_63
  · exact of_valid 11 66 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w66 OddFiniteSchedule23.valid_66
  · exact of_valid 11 69 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w69 OddFiniteSchedule23.valid_69
  · exact of_valid 11 70 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w70 OddFiniteSchedule23.valid_70
  · exact of_valid 11 73 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w73 OddFiniteSchedule23.valid_73
  · exact of_valid 11 76 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w76 OddFiniteSchedule23.valid_76
  · exact of_valid 11 79 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w79 OddFiniteSchedule23.valid_79
  · exact of_valid 11 82 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w82 OddFiniteSchedule23.valid_82
  · exact of_valid 11 87 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w87 OddFiniteSchedule23.valid_87
  · exact of_valid 11 90 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w90 OddFiniteSchedule23.valid_90
  · exact of_valid 11 93 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w93 OddFiniteSchedule23.valid_93
  · exact of_valid 11 98 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w98 OddFiniteSchedule23.valid_98
  · exact of_valid 11 103 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w103 OddFiniteSchedule23.valid_103
  · exact of_valid 11 108 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w108 OddFiniteSchedule23.valid_108
  · exact of_valid 11 115 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w115 OddFiniteSchedule23.valid_115
  · exact of_valid 11 120 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w120 OddFiniteSchedule23.valid_120
  · exact of_valid 11 127 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w127 OddFiniteSchedule23.valid_127
  · exact of_valid 11 136 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w136 OddFiniteSchedule23.valid_136
  · exact of_valid 11 145 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w145 OddFiniteSchedule23.valid_145
  · exact of_valid 11 154 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w154 OddFiniteSchedule23.valid_154
  · exact of_valid 11 165 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w165 OddFiniteSchedule23.valid_165
  · exact of_valid 11 178 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w178 OddFiniteSchedule23.valid_178
  · exact of_valid 11 193 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w193 OddFiniteSchedule23.valid_193
  · exact of_valid 11 210 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w210 OddFiniteSchedule23.valid_210
  · exact of_valid 11 231 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w231 OddFiniteSchedule23.valid_231
  · exact of_valid 11 258 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w258 OddFiniteSchedule23.valid_258
  · exact of_valid 11 289 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w289 OddFiniteSchedule23.valid_289
  · exact of_valid 11 328 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w328 OddFiniteSchedule23.valid_328
  · exact of_valid 11 381 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w381 OddFiniteSchedule23.valid_381
  · exact of_valid 11 452 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w452 OddFiniteSchedule23.valid_452
  · exact of_valid 11 553 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w553 OddFiniteSchedule23.valid_553
  · exact of_valid 11 714 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w714 OddFiniteSchedule23.valid_714
  · exact of_valid 11 1005 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w1005 OddFiniteSchedule23.valid_1005
  · exact of_valid 11 1680 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w1680 OddFiniteSchedule23.valid_1680
  · exact of_valid 11 5061 (by decide) (by decide) (by decide)
      OddFiniteSchedule23.w5061 OddFiniteSchedule23.valid_5061

theorem all_23 (hex : LiteralExceptions) (m : ℕ) (hm : 23 ≤ m) :
    BoundedSquare 23 m := by
  apply all_widths_of_anchors 23 (by decide) (BoundedSquare 23) _ _ m hm
  · intro w hw hb
    exact anchor_23 hex w hw (by exact hb)
  · intro w hw he h
    exact UniversalSquareGrowth.odd_width_step 11 w (by decide) hw he h

/-- Exhaustive finite arithmetic enumeration using the previously
proved coarse cutoff. It does not evaluate any tensor certificate. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_25 : ∀ w : Fin 13252,
    25 ≤ w.val → (w.val < 27 ∨ expected 25 w.val < expected 25 (w.val-2)+25) →
    w.val ∈ [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,49,50,51,52,53,54,55,56,57,60,61,62,63,66,67,70,71,74,75,78,81,82,85,88,91,94,97,102,105,110,115,120,125,130,137,144,151,160,169,178,189,202,217,234,253,276,305,338,379,430,499,590,725,934,1311,2194,6601] := by
  decide +kernel

theorem anchor_25 (hex : LiteralExceptions) (m : ℕ) (ha : Anchor 25 m)
    (hm : m ≤ 13251) : BoundedSquare 25 m := by
  have hmem : m ∈ [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,49,50,51,52,53,54,55,56,57,60,61,62,63,66,67,70,71,74,75,78,81,82,85,88,91,94,97,102,105,110,115,120,125,130,137,144,151,160,169,178,189,202,217,234,253,276,305,338,379,430,499,590,725,934,1311,2194,6601] :=
    anchor_list_25 ⟨m,by omega⟩ ha.1 ha.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_valid 12 25 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w25 OddFiniteSchedule25.valid_25
  · exact of_valid 12 26 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w26 OddFiniteSchedule25.valid_26
  · exact of_valid 12 27 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w27 OddFiniteSchedule25.valid_27
  · exact of_valid 12 28 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w28 OddFiniteSchedule25.valid_28
  · exact of_valid 12 29 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w29 OddFiniteSchedule25.valid_29
  · exact of_valid 12 30 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w30 OddFiniteSchedule25.valid_30
  · exact of_valid 12 31 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w31 OddFiniteSchedule25.valid_31
  · exact of_valid 12 32 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w32 OddFiniteSchedule25.valid_32
  · exact of_valid 12 33 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w33 OddFiniteSchedule25.valid_33
  · exact of_valid 12 34 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w34 OddFiniteSchedule25.valid_34
  · exact of_valid 12 35 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w35 OddFiniteSchedule25.valid_35
  · exact of_valid 12 36 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w36 OddFiniteSchedule25.valid_36
  · exact of_valid 12 37 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w37 OddFiniteSchedule25.valid_37
  · exact of_valid 12 38 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w38 OddFiniteSchedule25.valid_38
  · exact of_valid 12 39 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w39 OddFiniteSchedule25.valid_39
  · exact of_valid 12 40 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w40 OddFiniteSchedule25.valid_40
  · exact of_valid 12 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w41 OddFiniteSchedule25.valid_41
  · exact of_valid 12 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w42 OddFiniteSchedule25.valid_42
  · exact of_valid 12 43 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w43 OddFiniteSchedule25.valid_43
  · exact of_valid 12 44 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w44 OddFiniteSchedule25.valid_44
  · exact of_valid 12 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w45 OddFiniteSchedule25.valid_45
  · exact of_valid 12 46 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w46 OddFiniteSchedule25.valid_46
  · exact of_valid 12 47 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w47 OddFiniteSchedule25.valid_47
  · exact of_valid 12 49 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w49 OddFiniteSchedule25.valid_49
  · exact of_valid 12 50 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w50 OddFiniteSchedule25.valid_50
  · exact of_valid 12 51 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w51 OddFiniteSchedule25.valid_51
  · exact of_valid 12 52 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w52 OddFiniteSchedule25.valid_52
  · exact of_valid 12 53 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w53 OddFiniteSchedule25.valid_53
  · exact of_valid 12 54 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w54 OddFiniteSchedule25.valid_54
  · exact of_valid 12 55 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w55 OddFiniteSchedule25.valid_55
  · exact of_valid 12 56 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w56 OddFiniteSchedule25.valid_56
  · exact of_valid 12 57 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w57 OddFiniteSchedule25.valid_57
  · exact of_valid 12 60 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w60 OddFiniteSchedule25.valid_60
  · exact of_valid 12 61 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w61 OddFiniteSchedule25.valid_61
  · exact of_valid 12 62 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w62 OddFiniteSchedule25.valid_62
  · exact of_valid 12 63 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w63 OddFiniteSchedule25.valid_63
  · exact of_valid 12 66 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w66 OddFiniteSchedule25.valid_66
  · exact of_valid 12 67 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w67 OddFiniteSchedule25.valid_67
  · exact of_valid 12 70 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w70 OddFiniteSchedule25.valid_70
  · exact of_valid 12 71 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w71 OddFiniteSchedule25.valid_71
  · exact of_valid 12 74 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w74 OddFiniteSchedule25.valid_74
  · exact of_valid 12 75 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w75 OddFiniteSchedule25.valid_75
  · exact of_valid 12 78 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w78 OddFiniteSchedule25.valid_78
  · exact of_valid 12 81 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w81 OddFiniteSchedule25.valid_81
  · exact of_valid 12 82 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w82 OddFiniteSchedule25.valid_82
  · exact of_valid 12 85 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w85 OddFiniteSchedule25.valid_85
  · exact of_valid 12 88 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w88 OddFiniteSchedule25.valid_88
  · exact of_valid 12 91 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w91 OddFiniteSchedule25.valid_91
  · exact of_valid 12 94 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w94 OddFiniteSchedule25.valid_94
  · exact of_valid 12 97 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w97 OddFiniteSchedule25.valid_97
  · exact of_valid 12 102 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w102 OddFiniteSchedule25.valid_102
  · exact of_valid 12 105 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w105 OddFiniteSchedule25.valid_105
  · exact of_valid 12 110 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w110 OddFiniteSchedule25.valid_110
  · exact of_valid 12 115 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w115 OddFiniteSchedule25.valid_115
  · exact of_valid 12 120 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w120 OddFiniteSchedule25.valid_120
  · exact of_valid 12 125 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w125 OddFiniteSchedule25.valid_125
  · exact of_valid 12 130 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w130 OddFiniteSchedule25.valid_130
  · exact of_valid 12 137 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w137 OddFiniteSchedule25.valid_137
  · exact of_valid 12 144 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w144 OddFiniteSchedule25.valid_144
  · exact of_valid 12 151 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w151 OddFiniteSchedule25.valid_151
  · exact of_valid 12 160 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w160 OddFiniteSchedule25.valid_160
  · exact of_valid 12 169 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w169 OddFiniteSchedule25.valid_169
  · exact of_valid 12 178 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w178 OddFiniteSchedule25.valid_178
  · exact of_valid 12 189 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w189 OddFiniteSchedule25.valid_189
  · exact of_valid 12 202 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w202 OddFiniteSchedule25.valid_202
  · exact of_valid 12 217 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w217 OddFiniteSchedule25.valid_217
  · exact of_valid 12 234 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w234 OddFiniteSchedule25.valid_234
  · exact of_valid 12 253 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w253 OddFiniteSchedule25.valid_253
  · exact of_valid 12 276 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w276 OddFiniteSchedule25.valid_276
  · exact of_valid 12 305 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w305 OddFiniteSchedule25.valid_305
  · exact of_valid 12 338 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w338 OddFiniteSchedule25.valid_338
  · exact of_valid 12 379 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w379 OddFiniteSchedule25.valid_379
  · exact of_valid 12 430 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w430 OddFiniteSchedule25.valid_430
  · exact of_valid 12 499 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w499 OddFiniteSchedule25.valid_499
  · exact of_valid 12 590 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w590 OddFiniteSchedule25.valid_590
  · exact of_valid 12 725 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w725 OddFiniteSchedule25.valid_725
  · exact of_valid 12 934 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w934 OddFiniteSchedule25.valid_934
  · exact of_valid 12 1311 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w1311 OddFiniteSchedule25.valid_1311
  · exact of_valid 12 2194 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w2194 OddFiniteSchedule25.valid_2194
  · exact of_valid 12 6601 (by decide) (by decide) (by decide)
      OddFiniteSchedule25.w6601 OddFiniteSchedule25.valid_6601

theorem all_25 (hex : LiteralExceptions) (m : ℕ) (hm : 25 ≤ m) :
    BoundedSquare 25 m := by
  apply all_widths_of_anchors 25 (by decide) (BoundedSquare 25) _ _ m hm
  · intro w hw hb
    exact anchor_25 hex w hw (by exact hb)
  · intro w hw he h
    exact UniversalSquareGrowth.odd_width_step 12 w (by decide) hw he h

theorem near_27 (m : ℕ) (hm : 27 ≤ m) (hM : m < 54) :
    BoundedSquare 27 m := by
  have hmem : m ∈ [27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_valid 13 27 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w27 OddFiniteSchedule27.valid_27
  · exact of_valid 13 28 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w28 OddFiniteSchedule27.valid_28
  · exact of_valid 13 29 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w29 OddFiniteSchedule27.valid_29
  · exact of_valid 13 30 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w30 OddFiniteSchedule27.valid_30
  · exact of_valid 13 31 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w31 OddFiniteSchedule27.valid_31
  · exact of_valid 13 32 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w32 OddFiniteSchedule27.valid_32
  · exact of_valid 13 33 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w33 OddFiniteSchedule27.valid_33
  · exact of_valid 13 34 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w34 OddFiniteSchedule27.valid_34
  · exact of_valid 13 35 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w35 OddFiniteSchedule27.valid_35
  · exact of_valid 13 36 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w36 OddFiniteSchedule27.valid_36
  · exact of_valid 13 37 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w37 OddFiniteSchedule27.valid_37
  · exact of_valid 13 38 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w38 OddFiniteSchedule27.valid_38
  · exact of_valid 13 39 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w39 OddFiniteSchedule27.valid_39
  · exact of_valid 13 40 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w40 OddFiniteSchedule27.valid_40
  · exact of_valid 13 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w41 OddFiniteSchedule27.valid_41
  · exact of_valid 13 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w42 OddFiniteSchedule27.valid_42
  · exact of_valid 13 43 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w43 OddFiniteSchedule27.valid_43
  · exact of_valid 13 44 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w44 OddFiniteSchedule27.valid_44
  · exact of_valid 13 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w45 OddFiniteSchedule27.valid_45
  · exact of_valid 13 46 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w46 OddFiniteSchedule27.valid_46
  · exact of_valid 13 47 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w47 OddFiniteSchedule27.valid_47
  · exact of_valid 13 48 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w48 OddFiniteSchedule27.valid_48
  · exact of_valid 13 49 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w49 OddFiniteSchedule27.valid_49
  · exact of_valid 13 50 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w50 OddFiniteSchedule27.valid_50
  · exact of_valid 13 51 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w51 OddFiniteSchedule27.valid_51
  · exact of_valid 13 52 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w52 OddFiniteSchedule27.valid_52
  · exact of_valid 13 53 (by decide) (by decide) (by decide)
      OddFiniteSchedule27.w53 OddFiniteSchedule27.valid_53

theorem near_29 (m : ℕ) (hm : 29 ≤ m) (hM : m < 58) :
    BoundedSquare 29 m := by
  have hmem : m ∈ [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_valid 14 29 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w29 OddFiniteSchedule29.valid_29
  · exact of_valid 14 30 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w30 OddFiniteSchedule29.valid_30
  · exact of_valid 14 31 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w31 OddFiniteSchedule29.valid_31
  · exact of_valid 14 32 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w32 OddFiniteSchedule29.valid_32
  · exact of_valid 14 33 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w33 OddFiniteSchedule29.valid_33
  · exact of_valid 14 34 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w34 OddFiniteSchedule29.valid_34
  · exact of_valid 14 35 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w35 OddFiniteSchedule29.valid_35
  · exact of_valid 14 36 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w36 OddFiniteSchedule29.valid_36
  · exact of_valid 14 37 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w37 OddFiniteSchedule29.valid_37
  · exact of_valid 14 38 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w38 OddFiniteSchedule29.valid_38
  · exact of_valid 14 39 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w39 OddFiniteSchedule29.valid_39
  · exact of_valid 14 40 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w40 OddFiniteSchedule29.valid_40
  · exact of_valid 14 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w41 OddFiniteSchedule29.valid_41
  · exact of_valid 14 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w42 OddFiniteSchedule29.valid_42
  · exact of_valid 14 43 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w43 OddFiniteSchedule29.valid_43
  · exact of_valid 14 44 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w44 OddFiniteSchedule29.valid_44
  · exact of_valid 14 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w45 OddFiniteSchedule29.valid_45
  · exact of_valid 14 46 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w46 OddFiniteSchedule29.valid_46
  · exact of_valid 14 47 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w47 OddFiniteSchedule29.valid_47
  · exact of_valid 14 48 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w48 OddFiniteSchedule29.valid_48
  · exact of_valid 14 49 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w49 OddFiniteSchedule29.valid_49
  · exact of_valid 14 50 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w50 OddFiniteSchedule29.valid_50
  · exact of_valid 14 51 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w51 OddFiniteSchedule29.valid_51
  · exact of_valid 14 52 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w52 OddFiniteSchedule29.valid_52
  · exact of_valid 14 53 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w53 OddFiniteSchedule29.valid_53
  · exact of_valid 14 54 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w54 OddFiniteSchedule29.valid_54
  · exact of_valid 14 55 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w55 OddFiniteSchedule29.valid_55
  · exact of_valid 14 56 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w56 OddFiniteSchedule29.valid_56
  · exact of_valid 14 57 (by decide) (by decide) (by decide)
      OddFiniteSchedule29.w57 OddFiniteSchedule29.valid_57

theorem near_31 (m : ℕ) (hm : 31 ≤ m) (hM : m < 62) :
    BoundedSquare 31 m := by
  have hmem : m ∈ [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_valid 15 31 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w31 OddFiniteSchedule31.valid_31
  · exact of_valid 15 32 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w32 OddFiniteSchedule31.valid_32
  · exact of_valid 15 33 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w33 OddFiniteSchedule31.valid_33
  · exact of_valid 15 34 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w34 OddFiniteSchedule31.valid_34
  · exact of_valid 15 35 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w35 OddFiniteSchedule31.valid_35
  · exact of_valid 15 36 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w36 OddFiniteSchedule31.valid_36
  · exact of_valid 15 37 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w37 OddFiniteSchedule31.valid_37
  · exact of_valid 15 38 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w38 OddFiniteSchedule31.valid_38
  · exact of_valid 15 39 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w39 OddFiniteSchedule31.valid_39
  · exact of_valid 15 40 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w40 OddFiniteSchedule31.valid_40
  · exact of_valid 15 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w41 OddFiniteSchedule31.valid_41
  · exact of_valid 15 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w42 OddFiniteSchedule31.valid_42
  · exact of_valid 15 43 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w43 OddFiniteSchedule31.valid_43
  · exact of_valid 15 44 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w44 OddFiniteSchedule31.valid_44
  · exact of_valid 15 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w45 OddFiniteSchedule31.valid_45
  · exact of_valid 15 46 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w46 OddFiniteSchedule31.valid_46
  · exact of_valid 15 47 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w47 OddFiniteSchedule31.valid_47
  · exact of_valid 15 48 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w48 OddFiniteSchedule31.valid_48
  · exact of_valid 15 49 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w49 OddFiniteSchedule31.valid_49
  · exact of_valid 15 50 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w50 OddFiniteSchedule31.valid_50
  · exact of_valid 15 51 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w51 OddFiniteSchedule31.valid_51
  · exact of_valid 15 52 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w52 OddFiniteSchedule31.valid_52
  · exact of_valid 15 53 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w53 OddFiniteSchedule31.valid_53
  · exact of_valid 15 54 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w54 OddFiniteSchedule31.valid_54
  · exact of_valid 15 55 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w55 OddFiniteSchedule31.valid_55
  · exact of_valid 15 56 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w56 OddFiniteSchedule31.valid_56
  · exact of_valid 15 57 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w57 OddFiniteSchedule31.valid_57
  · exact of_valid 15 58 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w58 OddFiniteSchedule31.valid_58
  · exact of_valid 15 59 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w59 OddFiniteSchedule31.valid_59
  · exact of_valid 15 60 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w60 OddFiniteSchedule31.valid_60
  · exact of_valid 15 61 (by decide) (by decide) (by decide)
      OddFiniteSchedule31.w61 OddFiniteSchedule31.valid_61

theorem near_33 (m : ℕ) (hm : 33 ≤ m) (hM : m < 66) :
    BoundedSquare 33 m := by
  have hmem : m ∈ [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_valid 16 33 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w33 OddFiniteSchedule33.valid_33
  · exact of_valid 16 34 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w34 OddFiniteSchedule33.valid_34
  · exact of_valid 16 35 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w35 OddFiniteSchedule33.valid_35
  · exact of_valid 16 36 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w36 OddFiniteSchedule33.valid_36
  · exact of_valid 16 37 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w37 OddFiniteSchedule33.valid_37
  · exact of_valid 16 38 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w38 OddFiniteSchedule33.valid_38
  · exact of_valid 16 39 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w39 OddFiniteSchedule33.valid_39
  · exact of_valid 16 40 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w40 OddFiniteSchedule33.valid_40
  · exact of_valid 16 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w41 OddFiniteSchedule33.valid_41
  · exact of_valid 16 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w42 OddFiniteSchedule33.valid_42
  · exact of_valid 16 43 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w43 OddFiniteSchedule33.valid_43
  · exact of_valid 16 44 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w44 OddFiniteSchedule33.valid_44
  · exact of_valid 16 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w45 OddFiniteSchedule33.valid_45
  · exact of_valid 16 46 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w46 OddFiniteSchedule33.valid_46
  · exact of_valid 16 47 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w47 OddFiniteSchedule33.valid_47
  · exact of_valid 16 48 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w48 OddFiniteSchedule33.valid_48
  · exact of_valid 16 49 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w49 OddFiniteSchedule33.valid_49
  · exact of_valid 16 50 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w50 OddFiniteSchedule33.valid_50
  · exact of_valid 16 51 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w51 OddFiniteSchedule33.valid_51
  · exact of_valid 16 52 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w52 OddFiniteSchedule33.valid_52
  · exact of_valid 16 53 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w53 OddFiniteSchedule33.valid_53
  · exact of_valid 16 54 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w54 OddFiniteSchedule33.valid_54
  · exact of_valid 16 55 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w55 OddFiniteSchedule33.valid_55
  · exact of_valid 16 56 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w56 OddFiniteSchedule33.valid_56
  · exact of_valid 16 57 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w57 OddFiniteSchedule33.valid_57
  · exact of_valid 16 58 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w58 OddFiniteSchedule33.valid_58
  · exact of_valid 16 59 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w59 OddFiniteSchedule33.valid_59
  · exact of_valid 16 60 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w60 OddFiniteSchedule33.valid_60
  · exact of_valid 16 61 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w61 OddFiniteSchedule33.valid_61
  · exact of_valid 16 62 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w62 OddFiniteSchedule33.valid_62
  · exact of_valid 16 63 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w63 OddFiniteSchedule33.valid_63
  · exact of_valid 16 64 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w64 OddFiniteSchedule33.valid_64
  · exact of_valid 16 65 (by decide) (by decide) (by decide)
      OddFiniteSchedule33.w65 OddFiniteSchedule33.valid_65

theorem near_35 (m : ℕ) (hm : 35 ≤ m) (hM : m < 70) :
    BoundedSquare 35 m := by
  have hmem : m ∈ [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_valid 17 35 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w35 OddFiniteSchedule35.valid_35
  · exact of_valid 17 36 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w36 OddFiniteSchedule35.valid_36
  · exact of_valid 17 37 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w37 OddFiniteSchedule35.valid_37
  · exact of_valid 17 38 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w38 OddFiniteSchedule35.valid_38
  · exact of_valid 17 39 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w39 OddFiniteSchedule35.valid_39
  · exact of_valid 17 40 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w40 OddFiniteSchedule35.valid_40
  · exact of_valid 17 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w41 OddFiniteSchedule35.valid_41
  · exact of_valid 17 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w42 OddFiniteSchedule35.valid_42
  · exact of_valid 17 43 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w43 OddFiniteSchedule35.valid_43
  · exact of_valid 17 44 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w44 OddFiniteSchedule35.valid_44
  · exact of_valid 17 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w45 OddFiniteSchedule35.valid_45
  · exact of_valid 17 46 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w46 OddFiniteSchedule35.valid_46
  · exact of_valid 17 47 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w47 OddFiniteSchedule35.valid_47
  · exact of_valid 17 48 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w48 OddFiniteSchedule35.valid_48
  · exact of_valid 17 49 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w49 OddFiniteSchedule35.valid_49
  · exact of_valid 17 50 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w50 OddFiniteSchedule35.valid_50
  · exact of_valid 17 51 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w51 OddFiniteSchedule35.valid_51
  · exact of_valid 17 52 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w52 OddFiniteSchedule35.valid_52
  · exact of_valid 17 53 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w53 OddFiniteSchedule35.valid_53
  · exact of_valid 17 54 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w54 OddFiniteSchedule35.valid_54
  · exact of_valid 17 55 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w55 OddFiniteSchedule35.valid_55
  · exact of_valid 17 56 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w56 OddFiniteSchedule35.valid_56
  · exact of_valid 17 57 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w57 OddFiniteSchedule35.valid_57
  · exact of_valid 17 58 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w58 OddFiniteSchedule35.valid_58
  · exact of_valid 17 59 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w59 OddFiniteSchedule35.valid_59
  · exact of_valid 17 60 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w60 OddFiniteSchedule35.valid_60
  · exact of_valid 17 61 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w61 OddFiniteSchedule35.valid_61
  · exact of_valid 17 62 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w62 OddFiniteSchedule35.valid_62
  · exact of_valid 17 63 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w63 OddFiniteSchedule35.valid_63
  · exact of_valid 17 64 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w64 OddFiniteSchedule35.valid_64
  · exact of_valid 17 65 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w65 OddFiniteSchedule35.valid_65
  · exact of_valid 17 66 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w66 OddFiniteSchedule35.valid_66
  · exact of_valid 17 67 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w67 OddFiniteSchedule35.valid_67
  · exact of_valid 17 68 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w68 OddFiniteSchedule35.valid_68
  · exact of_valid 17 69 (by decide) (by decide) (by decide)
      OddFiniteSchedule35.w69 OddFiniteSchedule35.valid_69

theorem near_37 (m : ℕ) (hm : 37 ≤ m) (hM : m < 74) :
    BoundedSquare 37 m := by
  have hmem : m ∈ [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_valid 18 37 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w37 OddFiniteSchedule37.valid_37
  · exact of_valid 18 38 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w38 OddFiniteSchedule37.valid_38
  · exact of_valid 18 39 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w39 OddFiniteSchedule37.valid_39
  · exact of_valid 18 40 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w40 OddFiniteSchedule37.valid_40
  · exact of_valid 18 41 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w41 OddFiniteSchedule37.valid_41
  · exact of_valid 18 42 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w42 OddFiniteSchedule37.valid_42
  · exact of_valid 18 43 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w43 OddFiniteSchedule37.valid_43
  · exact of_valid 18 44 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w44 OddFiniteSchedule37.valid_44
  · exact of_valid 18 45 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w45 OddFiniteSchedule37.valid_45
  · exact of_valid 18 46 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w46 OddFiniteSchedule37.valid_46
  · exact of_valid 18 47 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w47 OddFiniteSchedule37.valid_47
  · exact of_valid 18 48 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w48 OddFiniteSchedule37.valid_48
  · exact of_valid 18 49 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w49 OddFiniteSchedule37.valid_49
  · exact of_valid 18 50 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w50 OddFiniteSchedule37.valid_50
  · exact of_valid 18 51 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w51 OddFiniteSchedule37.valid_51
  · exact of_valid 18 52 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w52 OddFiniteSchedule37.valid_52
  · exact of_valid 18 53 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w53 OddFiniteSchedule37.valid_53
  · exact of_valid 18 54 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w54 OddFiniteSchedule37.valid_54
  · exact of_valid 18 55 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w55 OddFiniteSchedule37.valid_55
  · exact of_valid 18 56 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w56 OddFiniteSchedule37.valid_56
  · exact of_valid 18 57 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w57 OddFiniteSchedule37.valid_57
  · exact of_valid 18 58 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w58 OddFiniteSchedule37.valid_58
  · exact of_valid 18 59 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w59 OddFiniteSchedule37.valid_59
  · exact of_valid 18 60 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w60 OddFiniteSchedule37.valid_60
  · exact of_valid 18 61 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w61 OddFiniteSchedule37.valid_61
  · exact of_valid 18 62 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w62 OddFiniteSchedule37.valid_62
  · exact of_valid 18 63 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w63 OddFiniteSchedule37.valid_63
  · exact of_valid 18 64 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w64 OddFiniteSchedule37.valid_64
  · exact of_valid 18 65 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w65 OddFiniteSchedule37.valid_65
  · exact of_valid 18 66 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w66 OddFiniteSchedule37.valid_66
  · exact of_valid 18 67 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w67 OddFiniteSchedule37.valid_67
  · exact of_valid 18 68 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w68 OddFiniteSchedule37.valid_68
  · exact of_valid 18 69 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w69 OddFiniteSchedule37.valid_69
  · exact of_valid 18 70 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w70 OddFiniteSchedule37.valid_70
  · exact of_valid 18 71 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w71 OddFiniteSchedule37.valid_71
  · exact of_valid 18 72 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w72 OddFiniteSchedule37.valid_72
  · exact of_valid 18 73 (by decide) (by decide) (by decide)
      OddFiniteSchedule37.w73 OddFiniteSchedule37.valid_73

theorem small_odd (hex : LiteralExceptions) (a m : ℕ)
    (ha : 15 ≤ a) (hA : a ≤ 25) (ho : a%2=1) (hm : a ≤ m) :
    BoundedSquare a m := by
  have H : a=15 ∨ a=17 ∨ a=19 ∨ a=21 ∨ a=23 ∨ a=25 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl
  · exact all_15 hex m hm
  · exact all_17 hex m hm
  · exact all_19 hex m hm
  · exact all_21 hex m hm
  · exact all_23 hex m hm
  · exact all_25 hex m hm

theorem finite_near (a m : ℕ) (ha : 27 ≤ a) (hA : a < 39)
    (ho : a%2=1) (hm : a ≤ m) (hM : m < 2*a) : BoundedSquare a m := by
  have H : a=27 ∨ a=29 ∨ a=31 ∨ a=33 ∨ a=35 ∨ a=37 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl
  · exact near_27 m hm hM
  · exact near_29 m hm hM
  · exact near_31 m hm hM
  · exact near_33 m hm hM
  · exact near_35 m hm hM
  · exact near_37 m hm hM

/-- The two analytic regions of Section 7 and eleven already
existing literal witnesses are precisely the remaining inputs to
the large-odd endpoint. The 508 stored schedules and all-width
induction have no additional geometric premise in their scripts. -/
theorem all_large_odd (hex : LiteralExceptions)
    (hfar : ∀ a m : ℕ,27 ≤ a → a%2=1 → 2*a ≤ m → BoundedSquare a m)
    (hnear : ∀ a m : ℕ,39 ≤ a → a%2=1 → a ≤ m → m < 2*a → BoundedSquare a m)
    (a m : ℕ) (ha : 15 ≤ a) (ho : a%2=1) (hm : a ≤ m) : BoundedSquare a m := by
  by_cases hsmall : a ≤ 25
  · exact small_odd hex a m ha hsmall ho hm
  · by_cases hlarge : 2*a ≤ m
    · exact hfar a m (by omega) ho hlarge
    · by_cases hmid : a < 39
      · exact finite_near a m (by omega) hmid ho hm (by omega)
      · exact hnear a m (by omega) ho hm (by omega)

#print axioms of_valid
#print axioms small_odd
#print axioms finite_near
#print axioms all_large_odd

end ResearchVerification.Friedland.SquareH2.OddFiniteIntegration
