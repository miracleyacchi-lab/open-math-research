import ResearchVerification.Friedland.EvenSquareGrowth
import ResearchVerification.Friedland.FourSliceReused
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule10
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule12
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule14
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule16
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule18
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule20
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule22
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule24
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule26
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule28
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule30
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule32
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule34
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule36
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule38
import ResearchVerification.Friedland.SquareH2.EvenFiniteSchedule8
import ResearchVerification.Friedland.SquareH2.EvenLiteral89
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26
import ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors16
import ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors18
import ResearchVerification.Friedland.SquareH2.EvenMiddleAnchors20
import ResearchVerification.Friedland.SquareH2.EvenReduced810
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_23
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_36
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_37
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_76
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_77
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_12
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_14
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_17
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_25
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_26
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_33
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_34
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_45
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_15
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_16
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_17
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_18
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_20
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_22
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23
import ResearchVerification.Friedland.SquareH2.EvenSeeded14_26
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_16
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_33
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_34
import ResearchVerification.Friedland.SquareH2.EvenTailSchedule
import ResearchVerification.Friedland.SquareH2.FullSeededSquare

/-! Exact finite coverage of the existing even square proof.
For fixed axes 8..20, use the original anchors, the 40 direct
specializations of case (C), the size-two tail and width-two growth.
For axes 22..38, all near-square formats are present. No new
geometric hypothesis is introduced in these endpoints. The final
unbounded far/near analytic allocation remains a separate obligation.
All sources depend on the actual checked-witness interfaces. -/

namespace ResearchVerification.Friedland.SquareH2.EvenAnchorIntegration

open SquareWidthAnchors
open scoped Nat

/-- Exact enumeration of the anchor predicate below the existing
uniform tail. No enumeration of tensor factors occurs here. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_8 : ∀ w : Fin 166,
    8≤w.val → (w.val<8+2 ∨ expected 8 w.val < expected 8 (w.val-2)+8) →
    w.val ∈ [8,9,10,15,16,33,34] := by
  decide +kernel

theorem anchor_8 (m : ℕ) (h : Anchor 8 m) : BoundedSquare 8 m := by
  by_cases hT : 166≤m
  · exact EvenTailSchedule.bounded_paper_tail 3 m (by decide) hT
  · have hm : m<166 := by omega
    have hmem : m ∈ [8,9,10,15,16,33,34] :=
      anchor_list_8 ⟨m,hm⟩ h.1 h.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact EvenFiniteSchedule8.square_8
    · exact EvenLiteral89.square_9
    · exact EvenReduced810.square_10
    · exact EvenSeeded8_15.square_15
    · exact EvenSeeded8_16.square_16
    · exact EvenSeeded8_33.square_33
    · exact EvenSeeded8_34.square_34

theorem all_8 (m : ℕ) (hm : 8≤m) : BoundedSquare 8 m := by
  apply EvenSquareGrowth.even_all_widths_of_anchors 4 (by decide) _ m hm
  intro w h _
  exact anchor_8 w h

/-- Exact enumeration of the anchor predicate below the existing
uniform tail. No enumeration of tensor factors occurs here. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_10 : ∀ w : Fin 346,
    10≤w.val → (w.val<10+2 ∨ expected 10 w.val < expected 10 (w.val-2)+10) →
    w.val ∈ [10,11,12,13,16,17,23,24,36,37,76,77] := by
  decide +kernel

theorem anchor_10 (m : ℕ) (h : Anchor 10 m) : BoundedSquare 10 m := by
  by_cases hT : 346≤m
  · exact EvenTailSchedule.bounded_paper_tail 4 m (by decide) hT
  · have hm : m<346 := by omega
    have hmem : m ∈ [10,11,12,13,16,17,23,24,36,37,76,77] :=
      anchor_list_10 ⟨m,hm⟩ h.1 h.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact EvenSeeded10_10.square_10
    · exact EvenFiniteSchedule10.square_11
    · exact EvenFiniteSchedule10.square_12
    · exact EvenFiniteSchedule10.square_13
    · exact EvenSeeded10_16.square_16
    · exact EvenSeeded10_17.square_17
    · exact EvenSeeded10_23.square_23
    · exact EvenSeeded10_24.square_24
    · exact EvenSeeded10_36.square_36
    · exact EvenSeeded10_37.square_37
    · exact EvenSeeded10_76.square_76
    · exact EvenSeeded10_77.square_77

theorem all_10 (m : ℕ) (hm : 10≤m) : BoundedSquare 10 m := by
  apply EvenSquareGrowth.even_all_widths_of_anchors 5 (by decide) _ m hm
  intro w h _
  exact anchor_10 w h

/-- Exact enumeration of the anchor predicate below the existing
uniform tail. No enumeration of tensor factors occurs here. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_12 : ∀ w : Fin 630,
    12≤w.val → (w.val<12+2 ∨ expected 12 w.val < expected 12 (w.val-2)+12) →
    w.val ∈ [12,13,14,15,17,18,20,21,25,26,33,34,45,46,70,71,145,146] := by
  decide +kernel

theorem anchor_12 (m : ℕ) (h : Anchor 12 m) : BoundedSquare 12 m := by
  by_cases hT : 630≤m
  · exact EvenTailSchedule.bounded_paper_tail 5 m (by decide) hT
  · have hm : m<630 := by omega
    have hmem : m ∈ [12,13,14,15,17,18,20,21,25,26,33,34,45,46,70,71,145,146] :=
      anchor_list_12 ⟨m,hm⟩ h.1 h.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact EvenSeeded12_12.square_12
    · exact EvenFiniteSchedule12.square_13
    · exact EvenSeeded12_14.square_14
    · exact EvenFiniteSchedule12.square_15
    · exact EvenSeeded12_17.square_17
    · exact EvenFiniteSchedule12.square_18
    · exact EvenFiniteSchedule12.square_20
    · exact EvenFiniteSchedule12.square_21
    · exact EvenSeeded12_25.square_25
    · exact EvenSeeded12_26.square_26
    · exact EvenSeeded12_33.square_33
    · exact EvenSeeded12_34.square_34
    · exact EvenSeeded12_45.square_45
    · exact EvenSeeded12_46.square_46
    · exact EvenSeeded12_70.square_70
    · exact EvenSeeded12_71.square_71
    · exact EvenSeeded12_145.square_145
    · exact EvenSeeded12_146.square_146

theorem all_12 (m : ℕ) (hm : 12≤m) : BoundedSquare 12 m := by
  apply EvenSquareGrowth.even_all_widths_of_anchors 6 (by decide) _ m hm
  intro w h _
  exact anchor_12 w h

/-- Exact enumeration of the anchor predicate below the existing
uniform tail. No enumeration of tensor factors occurs here. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_14 : ∀ w : Fin 1042,
    14≤w.val → (w.val<14+2 ∨ expected 14 w.val < expected 14 (w.val-2)+14) →
    w.val ∈ [14,15,16,17,18,20,21,22,23,26,27,30,31,36,37,45,46,57,58,78,79,120,121,246,247] := by
  decide +kernel

theorem anchor_14 (m : ℕ) (h : Anchor 14 m) : BoundedSquare 14 m := by
  by_cases hT : 1042≤m
  · exact EvenTailSchedule.bounded_paper_tail 6 m (by decide) hT
  · have hm : m<1042 := by omega
    have hmem : m ∈ [14,15,16,17,18,20,21,22,23,26,27,30,31,36,37,45,46,57,58,78,79,120,121,246,247] :=
      anchor_list_14 ⟨m,hm⟩ h.1 h.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FullSeededSquare.square14
    · exact EvenSeeded14_15.square_15
    · exact EvenSeeded14_16.square_16
    · exact EvenSeeded14_17.square_17
    · exact EvenSeeded14_18.square_18
    · exact EvenSeeded14_20.square_20
    · exact EvenSeeded14_21.square_21
    · exact EvenSeeded14_22.square_22
    · exact EvenSeeded14_23.square_23
    · exact EvenSeeded14_26.square_26
    · exact EvenFiniteSchedule14.square_27
    · exact EvenFiniteSchedule14.square_30
    · exact EvenFiniteSchedule14.square_31
    · exact EvenFiniteSchedule14.square_36
    · exact EvenFiniteSchedule14.square_37
    · exact EvenFiniteSchedule14.square_45
    · exact EvenFiniteSchedule14.square_46
    · exact EvenFiniteSchedule14.square_57
    · exact EvenFiniteSchedule14.square_58
    · exact EvenFiniteSchedule14.square_78
    · exact EvenFiniteSchedule14.square_79
    · exact EvenFiniteSchedule14.square_120
    · exact EvenFiniteSchedule14.square_121
    · exact EvenFiniteSchedule14.square_246
    · exact EvenFiniteSchedule14.square_247

theorem all_14 (m : ℕ) (hm : 14≤m) : BoundedSquare 14 m := by
  apply EvenSquareGrowth.even_all_widths_of_anchors 7 (by decide) _ m hm
  intro w h _
  exact anchor_14 w h

/-- Exact enumeration of the anchor predicate below the existing
uniform tail. No enumeration of tensor factors occurs here. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_16 : ∀ w : Fin 1606,
    16≤w.val → (w.val<16+2 ∨ expected 16 w.val < expected 16 (w.val-2)+16) →
    w.val ∈ [16,17,18,19,20,21,22,24,25,26,27,29,30,33,34,37,38,42,43,49,50,59,60,72,73,91,92,124,125,189,190,385,386] := by
  decide +kernel

theorem anchor_16 (m : ℕ) (h : Anchor 16 m) : BoundedSquare 16 m := by
  by_cases hT : 1606≤m
  · exact EvenTailSchedule.bounded_paper_tail 7 m (by decide) hT
  · have hm : m<1606 := by omega
    have hmem : m ∈ [16,17,18,19,20,21,22,24,25,26,27,29,30,33,34,37,38,42,43,49,50,59,60,72,73,91,92,124,125,189,190,385,386] :=
      anchor_list_16 ⟨m,hm⟩ h.1 h.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact EvenFiniteSchedule16.square_16
    · exact EvenFiniteSchedule16.square_17
    · exact EvenFiniteSchedule16.square_18
    · exact EvenFiniteSchedule16.square_19
    · exact EvenLiteralSeeded16_20.square_20
    · exact EvenFiniteSchedule16.square_21
    · exact EvenFiniteSchedule16.square_22
    · exact EvenFiniteSchedule16.square_24
    · exact EvenFiniteSchedule16.square_25
    · exact EvenFiniteSchedule16.square_26
    · exact EvenFiniteSchedule16.square_27
    · exact EvenFiniteSchedule16.square_29
    · exact EvenFiniteSchedule16.square_30
    · exact EvenFiniteSchedule16.square_33
    · exact EvenFiniteSchedule16.square_34
    · exact EvenFiniteSchedule16.square_37
    · exact EvenFiniteSchedule16.square_38
    · exact EvenFiniteSchedule16.square_42
    · exact EvenFiniteSchedule16.square_43
    · exact EvenFiniteSchedule16.square_49
    · exact EvenFiniteSchedule16.square_50
    · exact EvenFiniteSchedule16.square_59
    · exact EvenFiniteSchedule16.square_60
    · exact EvenFiniteSchedule16.square_72
    · exact EvenFiniteSchedule16.square_73
    · exact EvenFiniteSchedule16.square_91
    · exact EvenFiniteSchedule16.square_92
    · exact EvenFiniteSchedule16.square_124
    · exact EvenFiniteSchedule16.square_125
    · exact EvenFiniteSchedule16.square_189
    · exact EvenFiniteSchedule16.square_190
    · exact EvenMiddleAnchors16.square_385
    · exact EvenMiddleAnchors16.square_386

theorem all_16 (m : ℕ) (hm : 16≤m) : BoundedSquare 16 m := by
  apply EvenSquareGrowth.even_all_widths_of_anchors 8 (by decide) _ m hm
  intro w h _
  exact anchor_16 w h

/-- Exact enumeration of the anchor predicate below the existing
uniform tail. No enumeration of tensor factors occurs here. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_18 : ∀ w : Fin 2346,
    18≤w.val → (w.val<18+2 ∨ expected 18 w.val < expected 18 (w.val-2)+18) →
    w.val ∈ [18,19,20,21,22,23,24,25,26,27,28,29,31,32,34,35,37,38,40,41,45,46,50,51,56,57,64,65,75,76,88,89,108,109,136,137,184,185,280,281,568,569] := by
  decide +kernel

theorem anchor_18 (m : ℕ) (h : Anchor 18 m) : BoundedSquare 18 m := by
  by_cases hT : 2346≤m
  · exact EvenTailSchedule.bounded_paper_tail 8 m (by decide) hT
  · have hm : m<2346 := by omega
    have hmem : m ∈ [18,19,20,21,22,23,24,25,26,27,28,29,31,32,34,35,37,38,40,41,45,46,50,51,56,57,64,65,75,76,88,89,108,109,136,137,184,185,280,281,568,569] :=
      anchor_list_18 ⟨m,hm⟩ h.1 h.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact EvenFiniteSchedule18.square_18
    · exact EvenFiniteSchedule18.square_19
    · exact EvenFiniteSchedule18.square_20
    · exact EvenLiteralSeeded18_21.square_21
    · exact EvenFiniteSchedule18.square_22
    · exact EvenFiniteSchedule18.square_23
    · exact EvenFiniteSchedule18.square_24
    · exact EvenFiniteSchedule18.square_25
    · exact EvenLiteralSeeded18_26.square_26
    · exact EvenFiniteSchedule18.square_27
    · exact EvenLiteralSeeded18_28.square_28
    · exact EvenFiniteSchedule18.square_29
    · exact EvenFiniteSchedule18.square_31
    · exact EvenFiniteSchedule18.square_32
    · exact EvenFiniteSchedule18.square_34
    · exact EvenFiniteSchedule18.square_35
    · exact EvenFiniteSchedule18.square_37
    · exact EvenFiniteSchedule18.square_38
    · exact EvenFiniteSchedule18.square_40
    · exact EvenFiniteSchedule18.square_41
    · exact EvenFiniteSchedule18.square_45
    · exact EvenFiniteSchedule18.square_46
    · exact EvenFiniteSchedule18.square_50
    · exact EvenFiniteSchedule18.square_51
    · exact EvenFiniteSchedule18.square_56
    · exact EvenFiniteSchedule18.square_57
    · exact EvenFiniteSchedule18.square_64
    · exact EvenFiniteSchedule18.square_65
    · exact EvenFiniteSchedule18.square_75
    · exact EvenFiniteSchedule18.square_76
    · exact EvenMiddleAnchors18.square_88
    · exact EvenMiddleAnchors18.square_89
    · exact EvenMiddleAnchors18.square_108
    · exact EvenMiddleAnchors18.square_109
    · exact EvenMiddleAnchors18.square_136
    · exact EvenMiddleAnchors18.square_137
    · exact EvenMiddleAnchors18.square_184
    · exact EvenMiddleAnchors18.square_185
    · exact EvenMiddleAnchors18.square_280
    · exact EvenMiddleAnchors18.square_281
    · exact EvenMiddleAnchors18.square_568
    · exact EvenMiddleAnchors18.square_569

theorem all_18 (m : ℕ) (hm : 18≤m) : BoundedSquare 18 m := by
  apply EvenSquareGrowth.even_all_widths_of_anchors 9 (by decide) _ m hm
  intro w h _
  exact anchor_18 w h

/-- Exact enumeration of the anchor predicate below the existing
uniform tail. No enumeration of tensor factors occurs here. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_list_20 : ∀ w : Fin 3286,
    20≤w.val → (w.val<20+2 ∨ expected 20 w.val < expected 20 (w.val-2)+20) →
    w.val ∈ [20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,40,42,43,45,46,49,50,54,55,59,60,65,66,72,73,81,82,93,94,107,108,126,127,153,154,194,195,261,262,396,397,801,802] := by
  decide +kernel

theorem anchor_20 (m : ℕ) (h : Anchor 20 m) : BoundedSquare 20 m := by
  by_cases hT : 3286≤m
  · exact EvenTailSchedule.bounded_paper_tail 9 m (by decide) hT
  · have hm : m<3286 := by omega
    have hmem : m ∈ [20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,40,42,43,45,46,49,50,54,55,59,60,65,66,72,73,81,82,93,94,107,108,126,127,153,154,194,195,261,262,396,397,801,802] :=
      anchor_list_20 ⟨m,hm⟩ h.1 h.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact EvenLiteralSeeded20_20.square_20
    · exact EvenLiteralSeeded20_21.square_21
    · exact EvenFiniteSchedule20.square_22
    · exact EvenFiniteSchedule20.square_23
    · exact EvenFiniteSchedule20.square_24
    · exact EvenFiniteSchedule20.square_25
    · exact EvenFiniteSchedule20.square_26
    · exact EvenFiniteSchedule20.square_27
    · exact EvenFiniteSchedule20.square_28
    · exact EvenFiniteSchedule20.square_29
    · exact EvenFiniteSchedule20.square_30
    · exact EvenFiniteSchedule20.square_31
    · exact EvenFiniteSchedule20.square_32
    · exact EvenFiniteSchedule20.square_33
    · exact EvenLiteralSeeded20_34.square_34
    · exact EvenFiniteSchedule20.square_35
    · exact EvenFiniteSchedule20.square_36
    · exact EvenFiniteSchedule20.square_37
    · exact EvenFiniteSchedule20.square_39
    · exact EvenFiniteSchedule20.square_40
    · exact EvenFiniteSchedule20.square_42
    · exact EvenFiniteSchedule20.square_43
    · exact EvenFiniteSchedule20.square_45
    · exact EvenFiniteSchedule20.square_46
    · exact EvenFiniteSchedule20.square_49
    · exact EvenFiniteSchedule20.square_50
    · exact EvenMiddleAnchors20.square_54
    · exact EvenMiddleAnchors20.square_55
    · exact EvenMiddleAnchors20.square_59
    · exact EvenMiddleAnchors20.square_60
    · exact EvenMiddleAnchors20.square_65
    · exact EvenMiddleAnchors20.square_66
    · exact EvenMiddleAnchors20.square_72
    · exact EvenMiddleAnchors20.square_73
    · exact EvenMiddleAnchors20.square_81
    · exact EvenMiddleAnchors20.square_82
    · exact EvenMiddleAnchors20.square_93
    · exact EvenMiddleAnchors20.square_94
    · exact EvenMiddleAnchors20.square_107
    · exact EvenMiddleAnchors20.square_108
    · exact EvenMiddleAnchors20.square_126
    · exact EvenMiddleAnchors20.square_127
    · exact EvenMiddleAnchors20.square_153
    · exact EvenMiddleAnchors20.square_154
    · exact EvenMiddleAnchors20.square_194
    · exact EvenMiddleAnchors20.square_195
    · exact EvenMiddleAnchors20.square_261
    · exact EvenMiddleAnchors20.square_262
    · exact EvenMiddleAnchors20.square_396
    · exact EvenMiddleAnchors20.square_397
    · exact EvenMiddleAnchors20.square_801
    · exact EvenMiddleAnchors20.square_802

theorem all_20 (m : ℕ) (hm : 20≤m) : BoundedSquare 20 m := by
  apply EvenSquareGrowth.even_all_widths_of_anchors 10 (by decide) _ m hm
  intro w h _
  exact anchor_20 w h

theorem near_22 (m : ℕ) (hm : 22≤m) (hM : m<44) :
    BoundedSquare 22 m := by
  have hmem : m ∈ [22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenFiniteSchedule22.square_22
  · exact EvenFiniteSchedule22.square_23
  · exact EvenFiniteSchedule22.square_24
  · exact EvenLiteralSeeded22_25.square_25
  · exact EvenLiteralSeeded22_26.square_26
  · exact EvenFiniteSchedule22.square_27
  · exact EvenFiniteSchedule22.square_28
  · exact EvenFiniteSchedule22.square_29
  · exact EvenFiniteSchedule22.square_30
  · exact EvenFiniteSchedule22.square_31
  · exact EvenFiniteSchedule22.square_32
  · exact EvenFiniteSchedule22.square_33
  · exact EvenFiniteSchedule22.square_34
  · exact EvenFiniteSchedule22.square_35
  · exact EvenFiniteSchedule22.square_36
  · exact EvenFiniteSchedule22.square_37
  · exact EvenFiniteSchedule22.square_38
  · exact EvenFiniteSchedule22.square_39
  · exact EvenFiniteSchedule22.square_40
  · exact EvenFiniteSchedule22.square_41
  · exact EvenFiniteSchedule22.square_42
  · exact EvenFiniteSchedule22.square_43

theorem near_24 (m : ℕ) (hm : 24≤m) (hM : m<48) :
    BoundedSquare 24 m := by
  have hmem : m ∈ [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenFiniteSchedule24.square_24
  · exact EvenFiniteSchedule24.square_25
  · exact EvenFiniteSchedule24.square_26
  · exact EvenFiniteSchedule24.square_27
  · exact EvenFiniteSchedule24.square_28
  · exact EvenFiniteSchedule24.square_29
  · exact EvenFiniteSchedule24.square_30
  · exact EvenFiniteSchedule24.square_31
  · exact EvenFiniteSchedule24.square_32
  · exact EvenFiniteSchedule24.square_33
  · exact EvenFiniteSchedule24.square_34
  · exact EvenFiniteSchedule24.square_35
  · exact EvenFiniteSchedule24.square_36
  · exact EvenFiniteSchedule24.square_37
  · exact EvenFiniteSchedule24.square_38
  · exact EvenFiniteSchedule24.square_39
  · exact EvenFiniteSchedule24.square_40
  · exact EvenFiniteSchedule24.square_41
  · exact EvenFiniteSchedule24.square_42
  · exact EvenFiniteSchedule24.square_43
  · exact EvenFiniteSchedule24.square_44
  · exact EvenFiniteSchedule24.square_45
  · exact EvenFiniteSchedule24.square_46
  · exact EvenFiniteSchedule24.square_47

theorem near_26 (m : ℕ) (hm : 26≤m) (hM : m<52) :
    BoundedSquare 26 m := by
  have hmem : m ∈ [26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenFiniteSchedule26.square_26
  · exact EvenFiniteSchedule26.square_27
  · exact EvenFiniteSchedule26.square_28
  · exact EvenFiniteSchedule26.square_29
  · exact EvenFiniteSchedule26.square_30
  · exact EvenFiniteSchedule26.square_31
  · exact EvenFiniteSchedule26.square_32
  · exact EvenFiniteSchedule26.square_33
  · exact EvenFiniteSchedule26.square_34
  · exact EvenFiniteSchedule26.square_35
  · exact EvenFiniteSchedule26.square_36
  · exact EvenFiniteSchedule26.square_37
  · exact EvenFiniteSchedule26.square_38
  · exact EvenFiniteSchedule26.square_39
  · exact EvenFiniteSchedule26.square_40
  · exact EvenFiniteSchedule26.square_41
  · exact EvenFiniteSchedule26.square_42
  · exact EvenFiniteSchedule26.square_43
  · exact EvenFiniteSchedule26.square_44
  · exact EvenFiniteSchedule26.square_45
  · exact EvenFiniteSchedule26.square_46
  · exact EvenFiniteSchedule26.square_47
  · exact EvenFiniteSchedule26.square_48
  · exact EvenFiniteSchedule26.square_49
  · exact EvenFiniteSchedule26.square_50
  · exact EvenFiniteSchedule26.square_51

theorem near_28 (m : ℕ) (hm : 28≤m) (hM : m<56) :
    BoundedSquare 28 m := by
  have hmem : m ∈ [28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenFiniteSchedule28.square_28
  · exact EvenFiniteSchedule28.square_29
  · exact EvenFiniteSchedule28.square_30
  · exact EvenFiniteSchedule28.square_31
  · exact EvenFiniteSchedule28.square_32
  · exact EvenFiniteSchedule28.square_33
  · exact EvenFiniteSchedule28.square_34
  · exact EvenFiniteSchedule28.square_35
  · exact EvenFiniteSchedule28.square_36
  · exact EvenFiniteSchedule28.square_37
  · exact EvenFiniteSchedule28.square_38
  · exact EvenFiniteSchedule28.square_39
  · exact EvenFiniteSchedule28.square_40
  · exact EvenFiniteSchedule28.square_41
  · exact EvenFiniteSchedule28.square_42
  · exact EvenFiniteSchedule28.square_43
  · exact EvenFiniteSchedule28.square_44
  · exact EvenFiniteSchedule28.square_45
  · exact EvenFiniteSchedule28.square_46
  · exact EvenFiniteSchedule28.square_47
  · exact EvenFiniteSchedule28.square_48
  · exact EvenFiniteSchedule28.square_49
  · exact EvenFiniteSchedule28.square_50
  · exact EvenFiniteSchedule28.square_51
  · exact EvenFiniteSchedule28.square_52
  · exact EvenFiniteSchedule28.square_53
  · exact EvenFiniteSchedule28.square_54
  · exact EvenFiniteSchedule28.square_55

theorem near_30 (m : ℕ) (hm : 30≤m) (hM : m<60) :
    BoundedSquare 30 m := by
  have hmem : m ∈ [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenFiniteSchedule30.square_30
  · exact EvenFiniteSchedule30.square_31
  · exact EvenFiniteSchedule30.square_32
  · exact EvenFiniteSchedule30.square_33
  · exact EvenFiniteSchedule30.square_34
  · exact EvenFiniteSchedule30.square_35
  · exact EvenFiniteSchedule30.square_36
  · exact EvenFiniteSchedule30.square_37
  · exact EvenFiniteSchedule30.square_38
  · exact EvenFiniteSchedule30.square_39
  · exact EvenFiniteSchedule30.square_40
  · exact EvenFiniteSchedule30.square_41
  · exact EvenFiniteSchedule30.square_42
  · exact EvenFiniteSchedule30.square_43
  · exact EvenFiniteSchedule30.square_44
  · exact EvenFiniteSchedule30.square_45
  · exact EvenFiniteSchedule30.square_46
  · exact EvenFiniteSchedule30.square_47
  · exact EvenFiniteSchedule30.square_48
  · exact EvenFiniteSchedule30.square_49
  · exact EvenFiniteSchedule30.square_50
  · exact EvenFiniteSchedule30.square_51
  · exact EvenFiniteSchedule30.square_52
  · exact EvenFiniteSchedule30.square_53
  · exact EvenFiniteSchedule30.square_54
  · exact EvenFiniteSchedule30.square_55
  · exact EvenFiniteSchedule30.square_56
  · exact EvenFiniteSchedule30.square_57
  · exact EvenFiniteSchedule30.square_58
  · exact EvenFiniteSchedule30.square_59

theorem near_32 (m : ℕ) (hm : 32≤m) (hM : m<64) :
    BoundedSquare 32 m := by
  have hmem : m ∈ [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenFiniteSchedule32.square_32
  · exact EvenFiniteSchedule32.square_33
  · exact EvenFiniteSchedule32.square_34
  · exact EvenFiniteSchedule32.square_35
  · exact EvenFiniteSchedule32.square_36
  · exact EvenFiniteSchedule32.square_37
  · exact EvenFiniteSchedule32.square_38
  · exact EvenFiniteSchedule32.square_39
  · exact EvenFiniteSchedule32.square_40
  · exact EvenFiniteSchedule32.square_41
  · exact EvenFiniteSchedule32.square_42
  · exact EvenFiniteSchedule32.square_43
  · exact EvenFiniteSchedule32.square_44
  · exact EvenFiniteSchedule32.square_45
  · exact EvenFiniteSchedule32.square_46
  · exact EvenFiniteSchedule32.square_47
  · exact EvenFiniteSchedule32.square_48
  · exact EvenFiniteSchedule32.square_49
  · exact EvenFiniteSchedule32.square_50
  · exact EvenFiniteSchedule32.square_51
  · exact EvenFiniteSchedule32.square_52
  · exact EvenFiniteSchedule32.square_53
  · exact EvenFiniteSchedule32.square_54
  · exact EvenFiniteSchedule32.square_55
  · exact EvenFiniteSchedule32.square_56
  · exact EvenFiniteSchedule32.square_57
  · exact EvenFiniteSchedule32.square_58
  · exact EvenFiniteSchedule32.square_59
  · exact EvenFiniteSchedule32.square_60
  · exact EvenFiniteSchedule32.square_61
  · exact EvenFiniteSchedule32.square_62
  · exact EvenFiniteSchedule32.square_63

theorem near_34 (m : ℕ) (hm : 34≤m) (hM : m<68) :
    BoundedSquare 34 m := by
  have hmem : m ∈ [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenFiniteSchedule34.square_34
  · exact EvenFiniteSchedule34.square_35
  · exact EvenFiniteSchedule34.square_36
  · exact EvenFiniteSchedule34.square_37
  · exact EvenFiniteSchedule34.square_38
  · exact EvenFiniteSchedule34.square_39
  · exact EvenFiniteSchedule34.square_40
  · exact EvenFiniteSchedule34.square_41
  · exact EvenFiniteSchedule34.square_42
  · exact EvenFiniteSchedule34.square_43
  · exact EvenFiniteSchedule34.square_44
  · exact EvenFiniteSchedule34.square_45
  · exact EvenFiniteSchedule34.square_46
  · exact EvenFiniteSchedule34.square_47
  · exact EvenFiniteSchedule34.square_48
  · exact EvenFiniteSchedule34.square_49
  · exact EvenFiniteSchedule34.square_50
  · exact EvenFiniteSchedule34.square_51
  · exact EvenFiniteSchedule34.square_52
  · exact EvenFiniteSchedule34.square_53
  · exact EvenFiniteSchedule34.square_54
  · exact EvenFiniteSchedule34.square_55
  · exact EvenFiniteSchedule34.square_56
  · exact EvenFiniteSchedule34.square_57
  · exact EvenFiniteSchedule34.square_58
  · exact EvenFiniteSchedule34.square_59
  · exact EvenFiniteSchedule34.square_60
  · exact EvenFiniteSchedule34.square_61
  · exact EvenFiniteSchedule34.square_62
  · exact EvenFiniteSchedule34.square_63
  · exact EvenFiniteSchedule34.square_64
  · exact EvenFiniteSchedule34.square_65
  · exact EvenFiniteSchedule34.square_66
  · exact EvenFiniteSchedule34.square_67

theorem near_36 (m : ℕ) (hm : 36≤m) (hM : m<72) :
    BoundedSquare 36 m := by
  have hmem : m ∈ [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenFiniteSchedule36.square_36
  · exact EvenFiniteSchedule36.square_37
  · exact EvenFiniteSchedule36.square_38
  · exact EvenFiniteSchedule36.square_39
  · exact EvenFiniteSchedule36.square_40
  · exact EvenFiniteSchedule36.square_41
  · exact EvenFiniteSchedule36.square_42
  · exact EvenFiniteSchedule36.square_43
  · exact EvenFiniteSchedule36.square_44
  · exact EvenFiniteSchedule36.square_45
  · exact EvenFiniteSchedule36.square_46
  · exact EvenFiniteSchedule36.square_47
  · exact EvenFiniteSchedule36.square_48
  · exact EvenFiniteSchedule36.square_49
  · exact EvenFiniteSchedule36.square_50
  · exact EvenFiniteSchedule36.square_51
  · exact EvenFiniteSchedule36.square_52
  · exact EvenFiniteSchedule36.square_53
  · exact EvenFiniteSchedule36.square_54
  · exact EvenFiniteSchedule36.square_55
  · exact EvenFiniteSchedule36.square_56
  · exact EvenFiniteSchedule36.square_57
  · exact EvenFiniteSchedule36.square_58
  · exact EvenFiniteSchedule36.square_59
  · exact EvenFiniteSchedule36.square_60
  · exact EvenFiniteSchedule36.square_61
  · exact EvenFiniteSchedule36.square_62
  · exact EvenFiniteSchedule36.square_63
  · exact EvenFiniteSchedule36.square_64
  · exact EvenFiniteSchedule36.square_65
  · exact EvenFiniteSchedule36.square_66
  · exact EvenFiniteSchedule36.square_67
  · exact EvenFiniteSchedule36.square_68
  · exact EvenFiniteSchedule36.square_69
  · exact EvenFiniteSchedule36.square_70
  · exact EvenFiniteSchedule36.square_71

theorem near_38 (m : ℕ) (hm : 38≤m) (hM : m<76) :
    BoundedSquare 38 m := by
  have hmem : m ∈ [38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenFiniteSchedule38.square_38
  · exact EvenFiniteSchedule38.square_39
  · exact EvenFiniteSchedule38.square_40
  · exact EvenFiniteSchedule38.square_41
  · exact EvenFiniteSchedule38.square_42
  · exact EvenFiniteSchedule38.square_43
  · exact EvenFiniteSchedule38.square_44
  · exact EvenFiniteSchedule38.square_45
  · exact EvenFiniteSchedule38.square_46
  · exact EvenFiniteSchedule38.square_47
  · exact EvenFiniteSchedule38.square_48
  · exact EvenFiniteSchedule38.square_49
  · exact EvenFiniteSchedule38.square_50
  · exact EvenFiniteSchedule38.square_51
  · exact EvenFiniteSchedule38.square_52
  · exact EvenFiniteSchedule38.square_53
  · exact EvenFiniteSchedule38.square_54
  · exact EvenFiniteSchedule38.square_55
  · exact EvenFiniteSchedule38.square_56
  · exact EvenFiniteSchedule38.square_57
  · exact EvenFiniteSchedule38.square_58
  · exact EvenFiniteSchedule38.square_59
  · exact EvenFiniteSchedule38.square_60
  · exact EvenFiniteSchedule38.square_61
  · exact EvenFiniteSchedule38.square_62
  · exact EvenFiniteSchedule38.square_63
  · exact EvenFiniteSchedule38.square_64
  · exact EvenFiniteSchedule38.square_65
  · exact EvenFiniteSchedule38.square_66
  · exact EvenFiniteSchedule38.square_67
  · exact EvenFiniteSchedule38.square_68
  · exact EvenFiniteSchedule38.square_69
  · exact EvenFiniteSchedule38.square_70
  · exact EvenFiniteSchedule38.square_71
  · exact EvenFiniteSchedule38.square_72
  · exact EvenFiniteSchedule38.square_73
  · exact EvenFiniteSchedule38.square_74
  · exact EvenFiniteSchedule38.square_75

/-- All admissible small even first axes, not just finitely
many square widths. The reused a=4 result is included. -/
theorem small_even (a m : ℕ) (ha : 4≤a) (hA : a≤20)
    (he : a%2=0) (h6 : a≠6) (hm : a≤m) : BoundedSquare a m := by
  have h : a=4 ∨ a=8 ∨ a=10 ∨ a=12 ∨ a=14 ∨ a=16 ∨ a=18 ∨ a=20 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact FourSliceReused.official_four m (by omega)
  · exact all_8 m hm
  · exact all_10 m hm
  · exact all_12 m hm
  · exact all_14 m hm
  · exact all_16 m hm
  · exact all_18 m hm
  · exact all_20 m hm

/-- Every formerly exceptional near-square format. -/
theorem finite_near (a m : ℕ) (ha : 22≤a) (hA : a<40)
    (he : a%2=0) (hm : a≤m) (hM : m<2*a) : BoundedSquare a m := by
  have h : a=22 ∨ a=24 ∨ a=26 ∨ a=28 ∨ a=30 ∨ a=32 ∨ a=34 ∨ a=36 ∨ a=38 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact near_22 m hm hM
  · exact near_24 m hm hM
  · exact near_26 m hm hM
  · exact near_28 m hm hM
  · exact near_30 m hm hM
  · exact near_32 m hm hM
  · exact near_34 m hm hM
  · exact near_36 m hm hM
  · exact near_38 m hm hM

/-- The entire even branch follows from exactly the two unbounded
analytic regions A and B of the retained paper. The finite regions
and the small-axis infinite widths have now been supplied in source. -/
theorem all_even_of_analytic
    (hfar : ∀ a m : ℕ, 22≤a → a%2=0 → 2*a≤m → BoundedSquare a m)
    (hnear : ∀ a m : ℕ, 40≤a → a%2=0 → a≤m → m<2*a → BoundedSquare a m)
    (a m : ℕ) (ha : 4≤a) (he : a%2=0) (h6 : a≠6) (hm : a≤m) :
    BoundedSquare a m := by
  by_cases hs : a≤20
  · exact small_even a m ha hs he h6 hm
  · by_cases hf : 2*a≤m
    · exact hfar a m (by omega) he hf
    · by_cases hn : a<40
      · exact finite_near a m (by omega) hn he hm (by omega)
      · exact hnear a m (by omega) he hm (by omega)

#print axioms small_even
#print axioms finite_near
#print axioms all_even_of_analytic

end ResearchVerification.Friedland.SquareH2.EvenAnchorIntegration
