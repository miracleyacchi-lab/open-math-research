import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCompleteCoverage
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionMiddleCodes
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRefinedAllocationBridge
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedHead

/-! Exact final arithmetic/geometry glue. This file is a source
candidate; the explicit remaining literal and restricted overmark
premises must be discharged before official submission. -/
namespace ResearchVerification.Friedland.SquareH2.ExactAssembly

open SquareWidthAnchors RefinedUniformBands RefinedAllocationBridge
open scoped Nat BigOperators

def near1Band : Band :=
  ⟨32,1,1/3,5/14,1,5,1/2,4,8,10⟩

theorem near1Valid : near1Band.Valid := by decide +kernel

theorem near1Region (a m : ℕ) (ha : 32 ≤ a) (hm : a ≤ m)
    (hl : (1:ℚ)*a ≤ m)
    (hh : (m:ℚ) ≤ (5/4:ℚ)*a) :
    Region near1Band a m 5 := by
  have hA : (32:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨near1Valid,by omega,hm,hA,hl,by norm_num [near1Band],by norm_num [near1Band],?_,?_,
    by norm_num [near1Band],by decide,by norm_num [near1Band],by norm_num [near1Band],
    by norm_num [near1Band],by norm_num [near1Band],by norm_num [near1Band]⟩
  · norm_num [near1Band]
    linarith only [hl]
  · norm_num [near1Band]
    linarith only [hh]

def near2Band : Band :=
  ⟨32,5/4,5/14,2/5,1,5,1/2,4,8,10⟩

theorem near2Valid : near2Band.Valid := by decide +kernel

theorem near2Region (a m : ℕ) (ha : 32 ≤ a) (hm : a ≤ m)
    (hl : (5/4:ℚ)*a ≤ m)
    (hh : (m:ℚ) ≤ (2:ℚ)*a) :
    Region near2Band a m 5 := by
  have hA : (32:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨near2Valid,by omega,hm,hA,hl,by norm_num [near2Band],by norm_num [near2Band],?_,?_,
    by norm_num [near2Band],by decide,by norm_num [near2Band],by norm_num [near2Band],
    by norm_num [near2Band],by norm_num [near2Band],by norm_num [near2Band]⟩
  · norm_num [near2Band]
    linarith only [hl]
  · norm_num [near2Band]
    linarith only [hh]

def farBand : Band :=
  ⟨21,2,2/5,1/2,0,4,2/3,3,6,8⟩

theorem farValid : farBand.Valid := by decide +kernel

theorem farRegion (a m : ℕ) (ha : 21 ≤ a) (hm : a ≤ m)
    (hl : (2:ℚ)*a ≤ m) :
    Region farBand a m 4 := by
  have hA : (21:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨farValid,by omega,hm,hA,hl,by norm_num [farBand],by norm_num [farBand],?_,?_,
    by norm_num [farBand],by decide,by norm_num [farBand],by norm_num [farBand],
    by norm_num [farBand],by norm_num [farBand],by norm_num [farBand]⟩
  · norm_num [farBand]
    linarith only [hl]
  · norm_num [farBand]
    have h : (0:ℚ) ≤ a := by positivity
    linarith only [h]

theorem uniform (hT : RestrictedHead.RestrictedOvermark) :
    CompleteCoverage.UniformInput := by
  intro a m ha hm H
  have hmQ : (a:ℚ) ≤ m := by exact_mod_cast hm
  by_cases hf : 2*a ≤ m
  · have ha21 : 21 ≤ a := by omega
    have hQ : (2:ℚ)*a ≤ m := by exact_mod_cast hf
    exact RefinedAllocationBridge.bounded hT farBand a m 4
      (farRegion a m ha21 hm hQ)
  · have ha32 : 32 ≤ a := by omega
    have hQ : (m:ℚ) ≤ 2*a := by
      exact_mod_cast (show m ≤ 2*a by omega)
    by_cases hN : 4*m ≤ 5*a
    · have hNQ : (4:ℚ)*m ≤ 5*a := by exact_mod_cast hN
      exact RefinedAllocationBridge.bounded hT near1Band a m 5
        (near1Region a m ha32 hm (by linarith only [hmQ]) (by linarith only [hNQ]))
    · have hNQ : (5:ℚ)*a ≤ 4*m := by
        exact_mod_cast (show 5*a ≤ 4*m by omega)
      exact RefinedAllocationBridge.bounded hT near2Band a m 5
        (near2Region a m ha32 hm (by linarith only [hNQ]) hQ)

def scheduledPair (i : ℕ) : ℕ × ℕ :=
  let w := CompactCarry.codes[i]?.getD ⟨0,0,0,0,0,0⟩
  (w.a,w.m)

def alignmentOK (i : ℕ) : Prop :=
  scheduledPair i=CompleteCoverage.scheduled[i]?.getD (0,0) ∧
  ((scheduledPair i).1%2=1 → 15 ≤ (scheduledPair i).1)

instance (i : ℕ) : Decidable (alignmentOK i) := by unfold alignmentOK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align0 : ∀ j : Fin 15,alignmentOK (0+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align1 : ∀ j : Fin 15,alignmentOK (15+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align2 : ∀ j : Fin 15,alignmentOK (30+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align3 : ∀ j : Fin 15,alignmentOK (45+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align4 : ∀ j : Fin 15,alignmentOK (60+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align5 : ∀ j : Fin 15,alignmentOK (75+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align6 : ∀ j : Fin 15,alignmentOK (90+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align7 : ∀ j : Fin 15,alignmentOK (105+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align8 : ∀ j : Fin 15,alignmentOK (120+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align9 : ∀ j : Fin 15,alignmentOK (135+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align10 : ∀ j : Fin 15,alignmentOK (150+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align11 : ∀ j : Fin 15,alignmentOK (165+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align12 : ∀ j : Fin 15,alignmentOK (180+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align13 : ∀ j : Fin 15,alignmentOK (195+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align14 : ∀ j : Fin 15,alignmentOK (210+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align15 : ∀ j : Fin 15,alignmentOK (225+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align16 : ∀ j : Fin 15,alignmentOK (240+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align17 : ∀ j : Fin 15,alignmentOK (255+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align18 : ∀ j : Fin 15,alignmentOK (270+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align19 : ∀ j : Fin 15,alignmentOK (285+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align20 : ∀ j : Fin 15,alignmentOK (300+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align21 : ∀ j : Fin 15,alignmentOK (315+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align22 : ∀ j : Fin 15,alignmentOK (330+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align23 : ∀ j : Fin 15,alignmentOK (345+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align24 : ∀ j : Fin 15,alignmentOK (360+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align25 : ∀ j : Fin 15,alignmentOK (375+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align26 : ∀ j : Fin 15,alignmentOK (390+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align27 : ∀ j : Fin 15,alignmentOK (405+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align28 : ∀ j : Fin 15,alignmentOK (420+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align29 : ∀ j : Fin 15,alignmentOK (435+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align30 : ∀ j : Fin 15,alignmentOK (450+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align31 : ∀ j : Fin 15,alignmentOK (465+j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align32 : ∀ j : Fin 15,alignmentOK (480+j.val) := by
  decide +kernel

theorem alignment (i : Fin 495) : alignmentOK i.val := by
  let n := i.val
  have hn : n < 495 := i.isLt
  change alignmentOK n
  by_cases h0 : n < 15
  · have H := align0 ⟨n-0,by omega⟩
    change alignmentOK (0+(n-0)) at H
    rwa [show 0+(n-0)=n by omega] at H
  by_cases h1 : n < 30
  · have H := align1 ⟨n-15,by omega⟩
    change alignmentOK (15+(n-15)) at H
    rwa [show 15+(n-15)=n by omega] at H
  by_cases h2 : n < 45
  · have H := align2 ⟨n-30,by omega⟩
    change alignmentOK (30+(n-30)) at H
    rwa [show 30+(n-30)=n by omega] at H
  by_cases h3 : n < 60
  · have H := align3 ⟨n-45,by omega⟩
    change alignmentOK (45+(n-45)) at H
    rwa [show 45+(n-45)=n by omega] at H
  by_cases h4 : n < 75
  · have H := align4 ⟨n-60,by omega⟩
    change alignmentOK (60+(n-60)) at H
    rwa [show 60+(n-60)=n by omega] at H
  by_cases h5 : n < 90
  · have H := align5 ⟨n-75,by omega⟩
    change alignmentOK (75+(n-75)) at H
    rwa [show 75+(n-75)=n by omega] at H
  by_cases h6 : n < 105
  · have H := align6 ⟨n-90,by omega⟩
    change alignmentOK (90+(n-90)) at H
    rwa [show 90+(n-90)=n by omega] at H
  by_cases h7 : n < 120
  · have H := align7 ⟨n-105,by omega⟩
    change alignmentOK (105+(n-105)) at H
    rwa [show 105+(n-105)=n by omega] at H
  by_cases h8 : n < 135
  · have H := align8 ⟨n-120,by omega⟩
    change alignmentOK (120+(n-120)) at H
    rwa [show 120+(n-120)=n by omega] at H
  by_cases h9 : n < 150
  · have H := align9 ⟨n-135,by omega⟩
    change alignmentOK (135+(n-135)) at H
    rwa [show 135+(n-135)=n by omega] at H
  by_cases h10 : n < 165
  · have H := align10 ⟨n-150,by omega⟩
    change alignmentOK (150+(n-150)) at H
    rwa [show 150+(n-150)=n by omega] at H
  by_cases h11 : n < 180
  · have H := align11 ⟨n-165,by omega⟩
    change alignmentOK (165+(n-165)) at H
    rwa [show 165+(n-165)=n by omega] at H
  by_cases h12 : n < 195
  · have H := align12 ⟨n-180,by omega⟩
    change alignmentOK (180+(n-180)) at H
    rwa [show 180+(n-180)=n by omega] at H
  by_cases h13 : n < 210
  · have H := align13 ⟨n-195,by omega⟩
    change alignmentOK (195+(n-195)) at H
    rwa [show 195+(n-195)=n by omega] at H
  by_cases h14 : n < 225
  · have H := align14 ⟨n-210,by omega⟩
    change alignmentOK (210+(n-210)) at H
    rwa [show 210+(n-210)=n by omega] at H
  by_cases h15 : n < 240
  · have H := align15 ⟨n-225,by omega⟩
    change alignmentOK (225+(n-225)) at H
    rwa [show 225+(n-225)=n by omega] at H
  by_cases h16 : n < 255
  · have H := align16 ⟨n-240,by omega⟩
    change alignmentOK (240+(n-240)) at H
    rwa [show 240+(n-240)=n by omega] at H
  by_cases h17 : n < 270
  · have H := align17 ⟨n-255,by omega⟩
    change alignmentOK (255+(n-255)) at H
    rwa [show 255+(n-255)=n by omega] at H
  by_cases h18 : n < 285
  · have H := align18 ⟨n-270,by omega⟩
    change alignmentOK (270+(n-270)) at H
    rwa [show 270+(n-270)=n by omega] at H
  by_cases h19 : n < 300
  · have H := align19 ⟨n-285,by omega⟩
    change alignmentOK (285+(n-285)) at H
    rwa [show 285+(n-285)=n by omega] at H
  by_cases h20 : n < 315
  · have H := align20 ⟨n-300,by omega⟩
    change alignmentOK (300+(n-300)) at H
    rwa [show 300+(n-300)=n by omega] at H
  by_cases h21 : n < 330
  · have H := align21 ⟨n-315,by omega⟩
    change alignmentOK (315+(n-315)) at H
    rwa [show 315+(n-315)=n by omega] at H
  by_cases h22 : n < 345
  · have H := align22 ⟨n-330,by omega⟩
    change alignmentOK (330+(n-330)) at H
    rwa [show 330+(n-330)=n by omega] at H
  by_cases h23 : n < 360
  · have H := align23 ⟨n-345,by omega⟩
    change alignmentOK (345+(n-345)) at H
    rwa [show 345+(n-345)=n by omega] at H
  by_cases h24 : n < 375
  · have H := align24 ⟨n-360,by omega⟩
    change alignmentOK (360+(n-360)) at H
    rwa [show 360+(n-360)=n by omega] at H
  by_cases h25 : n < 390
  · have H := align25 ⟨n-375,by omega⟩
    change alignmentOK (375+(n-375)) at H
    rwa [show 375+(n-375)=n by omega] at H
  by_cases h26 : n < 405
  · have H := align26 ⟨n-390,by omega⟩
    change alignmentOK (390+(n-390)) at H
    rwa [show 390+(n-390)=n by omega] at H
  by_cases h27 : n < 420
  · have H := align27 ⟨n-405,by omega⟩
    change alignmentOK (405+(n-405)) at H
    rwa [show 405+(n-405)=n by omega] at H
  by_cases h28 : n < 435
  · have H := align28 ⟨n-420,by omega⟩
    change alignmentOK (420+(n-420)) at H
    rwa [show 420+(n-420)=n by omega] at H
  by_cases h29 : n < 450
  · have H := align29 ⟨n-435,by omega⟩
    change alignmentOK (435+(n-435)) at H
    rwa [show 435+(n-435)=n by omega] at H
  by_cases h30 : n < 465
  · have H := align30 ⟨n-450,by omega⟩
    change alignmentOK (450+(n-450)) at H
    rwa [show 450+(n-450)=n by omega] at H
  by_cases h31 : n < 480
  · have H := align31 ⟨n-465,by omega⟩
    change alignmentOK (465+(n-465)) at H
    rwa [show 465+(n-465)=n by omega] at H
  have H := align32 ⟨n-480,by omega⟩
  change alignmentOK (480+(n-480)) at H
  rwa [show 480+(n-480)=n by omega] at H

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scheduled (hT : RestrictedHead.RestrictedOvermark) (i : Fin 495) :
    BoundedSquare (CompleteCoverage.scheduled[i.val]?.getD (0,0)).1
      (CompleteCoverage.scheduled[i.val]?.getD (0,0)).2 := by
  let w := CompactScheduleBridge.saved i
  have H := CompactCarryFast.all_codes i
  change CompactCarryFast.Check w at H
  have heq : (w.a,w.m)=CompleteCoverage.scheduled[i.val]?.getD (0,0) :=
    (alignment i).1
  rw [← heq]
  change BoundedSquare w.a w.m
  by_cases he : w.a%2=0
  · exact CompactScheduleBridge.even_of_check w he H
  · have ho : w.a%2=1 := by omega
    have ha : 15 ≤ w.a := (alignment i).2 ho
    have hm : w.a ≤ w.m := H.2.1
    have hs : 0 < w.a/2 := by omega
    have hEq : 2*(w.a/2)+1=w.a := by omega
    have hv := CompactScheduleBridge.odd_valid_of_check w ho H hs
    rw [← hEq]
    exact RestrictedHead.bounded_of_valid hT (w.a/2) w.m hs (by omega)
      (by omega) (CompactCarry.rows w) hv

def LiteralInputs : Prop :=
  ∀ i : Fin 107,BoundedSquare (CompleteCoverage.literal[i.val]?.getD (0,0)).1
    (CompleteCoverage.literal[i.val]?.getD (0,0)).2

theorem finite (hT : RestrictedHead.RestrictedOvermark) (hl : LiteralInputs) :
    CompleteCoverage.FiniteInputs := by
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 495
  · simpa only [CompleteCoverage.caseAt,if_pos h0] using scheduled hT ⟨i.val,h0⟩
  · by_cases h1 : i.val < 535
    · have h := MiddleCodes.bounded ⟨i.val-495,by omega⟩
      simpa only [CompleteCoverage.caseAt,if_neg h0,if_pos h1,
        MiddleCodes.middleCode,MiddleCodes.code] using h
    · simpa only [CompleteCoverage.caseAt,if_neg h0,if_neg h1] using
        hl ⟨i.val-535,by omega⟩

/-- Exact official H2, conditional on the two remaining geometric
families only. The statement is not an unconditional solution. -/
theorem exact_of_geometry (hT : RestrictedHead.RestrictedOvermark)
    (hl : LiteralInputs) : H2AnchorEquivalence.H2Exact :=
  CompleteCoverage.exact_of_inputs (finite hT hl) (uniform hT)

#print axioms uniform
#print axioms scheduled
#print axioms finite
#print axioms exact_of_geometry

end ResearchVerification.Friedland.SquareH2.ExactAssembly
