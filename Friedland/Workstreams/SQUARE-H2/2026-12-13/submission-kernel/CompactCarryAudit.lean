import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCompactCarry
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionClosedSchurCore

/-! Arithmetic-only kernel audit of the 495 compact schedules.
All actual group multiplicities are reconstructed; no native_decide,
external rank oracle or geometric certificate is imported here.
The separate adapter transports these gates to Even/OddCountSchedule. -/
namespace ResearchVerification.Friedland.SquareH2.CompactCarryAudit

open scoped Nat BigOperators
open CompactCarry (Code codes rows)
open ClosedSchurCore (fourAt)

abbrev Counts (s : ℕ) := Fin s → Fin 6 → ℕ
abbrev Large := {j : Fin 6 // 2 ≤ j.val+1}

def entry (rs : Array (Array ℕ)) (i j : ℕ) : ℕ :=
  (rs[i]?.getD #[])[j]?.getD 0

def counts (s : ℕ) (rs : Array (Array ℕ)) : Counts s :=
  fun i j => entry rs i.val j.val

def expectedCount (a m : ℕ) : ℕ := a*m*m ⌈/⌉ (a+m+m-2)

def marks {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  ∑ j : Fin 6,(j.val+1)*C i j

def incoming {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  ∑ j : Fin 6,(j.val+1)*j.val*C i j

def nextSize {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  if h : i.val+1 < s then
    ∑ j : Large,(j.val.val+1)*C ⟨i.val+1,h⟩ j.val
  else 0

def nextCarry {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  if h : i.val+1 < s then
    ∑ j : Large,(j.val.val+1)*j.val.val*C ⟨i.val+1,h⟩ j.val
  else 0

def inBound {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) : Prop :=
  ∀ j : Fin 6,0 < C i j → j.val+1 ≤ G

def outBound {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) : Prop :=
  if h : i.val+1 < s then
    ∀ j : Large,0 < C ⟨i.val+1,h⟩ j.val → j.val.val+1 ≤ G
  else True

instance {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) :
    Decidable (inBound C i G) := by unfold inBound; infer_instance

instance {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) :
    Decidable (outBound C i G) := by
  unfold outBound
  split <;> infer_instance

def endpointTest (k u G H E : ℕ) : Prop :=
  if G=1 then fourAt k u G H 0 ≤ 4*(E:ℤ)+3
  else max (fourAt k u G H (max 0 ((H:ℤ)-2*u)))
    (fourAt k u G H (min (k:ℤ) H)) ≤ 4*(E:ℤ)+3

instance (k u G H E : ℕ) : Decidable (endpointTest k u G H E) := by
  unfold endpointTest
  infer_instance

/-- Exactly the old even/odd pair gate except for its final alternative:
the two-endpoint test implies the old four-rank exactCost gate.
The explicit Gin positivity is used by that implication. -/
def pairGate {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (Gin Gout H : ℕ) : Prop :=
  let k := marks C i
  let B := nextSize C i
  let r := expectedCount a m
  let u := m-k
  let E := r-B-k
  k ≤ m ∧ B ≤ m ∧ inBound C i Gin ∧ outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+incoming C i ≤ k*(2*m-2)+nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-B ∨ (1≤Gin ∧ endpointTest k u Gin H E))

instance {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (Gin Gout H : ℕ) : Decidable (pairGate C a m i Gin Gout H) := by
  unfold pairGate
  infer_instance

def tripleRank (m r0 H : ℕ) : Prop :=
  0 < H ∧ H < m ∧ 3*m+2 ≤ r0 ∧
    (H*(2*m-H) ≤ r0 ∨
      max (H*(2*m-H)+4) (H*(2*(m-1)-H)+2*(m-1)) ≤ 2*(r0-m) ∨
      (4*m-4 ≤ r0 ∧
        max (H*(2*m-H)+4) (H*(2*(m-1)-H)+2*(m-1)) ≤ 3*(r0-m)))

instance (m r0 H : ℕ) : Decidable (tripleRank m r0 H) := by
  unfold tripleRank
  infer_instance

def headGate {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (G H : ℕ) : Prop :=
  let k := marks C i
  let B := nextSize C i
  let r := expectedCount a m
  m ≤ k ∧ 2*k ≤ 3*m-2 ∧ k+B ≤ r ∧ B ≤ m ∧
    inBound C i 1 ∧ outBound C i G ∧
    3*(m*m-r) ≤ k*(2*m-2)+nextCarry C i ∧
    (B=0 ∨ (2*G ≤ H ∧ tripleRank m (r-B) H))

instance {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (G H : ℕ) : Decidable (headGate C a m i G H) := by
  unfold headGate
  infer_instance

def Check (w : Code) : Prop :=
  let s := w.a/2
  let rs := rows w
  let C := counts s rs
  8≤w.a ∧ w.a≤w.m ∧ (∑ i : Fin s,marks C i)=expectedCount w.a w.m ∧
    ∀ i : Fin s,
      let Gin := entry rs i.val 6
      let Gout := entry rs i.val 7
      let H := entry rs i.val 8
      if w.a%2=1 ∧ i.val=0 then headGate C w.a w.m i Gout H
      else pairGate C w.a w.m i Gin Gout H

instance (w : Code) : Decidable (Check w) := by
  unfold Check
  infer_instance

def checkAt (i : ℕ) : Prop := Check (codes[i]?.getD ⟨0,0,0,0,0,0⟩)
instance (i : ℕ) : Decidable (checkAt i) := by unfold checkAt; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem codes_size : codes.size=495 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_0 : ∀ i : Fin 15,checkAt (0+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_1 : ∀ i : Fin 15,checkAt (15+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_2 : ∀ i : Fin 15,checkAt (30+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_3 : ∀ i : Fin 15,checkAt (45+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_4 : ∀ i : Fin 15,checkAt (60+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_5 : ∀ i : Fin 15,checkAt (75+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_6 : ∀ i : Fin 15,checkAt (90+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_7 : ∀ i : Fin 15,checkAt (105+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_8 : ∀ i : Fin 15,checkAt (120+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_9 : ∀ i : Fin 15,checkAt (135+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_10 : ∀ i : Fin 15,checkAt (150+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_11 : ∀ i : Fin 15,checkAt (165+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_12 : ∀ i : Fin 15,checkAt (180+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_13 : ∀ i : Fin 15,checkAt (195+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_14 : ∀ i : Fin 15,checkAt (210+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_15 : ∀ i : Fin 15,checkAt (225+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_16 : ∀ i : Fin 15,checkAt (240+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_17 : ∀ i : Fin 15,checkAt (255+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_18 : ∀ i : Fin 15,checkAt (270+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_19 : ∀ i : Fin 15,checkAt (285+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_20 : ∀ i : Fin 15,checkAt (300+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_21 : ∀ i : Fin 15,checkAt (315+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_22 : ∀ i : Fin 15,checkAt (330+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_23 : ∀ i : Fin 15,checkAt (345+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_24 : ∀ i : Fin 15,checkAt (360+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_25 : ∀ i : Fin 15,checkAt (375+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_26 : ∀ i : Fin 15,checkAt (390+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_27 : ∀ i : Fin 15,checkAt (405+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_28 : ∀ i : Fin 15,checkAt (420+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_29 : ∀ i : Fin 15,checkAt (435+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_30 : ∀ i : Fin 15,checkAt (450+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_31 : ∀ i : Fin 15,checkAt (465+i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_32 : ∀ i : Fin 15,checkAt (480+i.val) := by
  decide +kernel

/-- One result over the entire exact archived code index, without
a global 495-way computation or a trusted external Boolean. -/
theorem all_codes (i : Fin 495) : checkAt i.val := by
  let n := i.val
  have hn : n<495 := i.isLt
  change checkAt n
  by_cases h0 : n<15
  · have H := batch_0 ⟨n-0,by omega⟩
    change checkAt (0+(n-0)) at H
    rwa [show 0+(n-0)=n by omega] at H
  by_cases h1 : n<30
  · have H := batch_1 ⟨n-15,by omega⟩
    change checkAt (15+(n-15)) at H
    rwa [show 15+(n-15)=n by omega] at H
  by_cases h2 : n<45
  · have H := batch_2 ⟨n-30,by omega⟩
    change checkAt (30+(n-30)) at H
    rwa [show 30+(n-30)=n by omega] at H
  by_cases h3 : n<60
  · have H := batch_3 ⟨n-45,by omega⟩
    change checkAt (45+(n-45)) at H
    rwa [show 45+(n-45)=n by omega] at H
  by_cases h4 : n<75
  · have H := batch_4 ⟨n-60,by omega⟩
    change checkAt (60+(n-60)) at H
    rwa [show 60+(n-60)=n by omega] at H
  by_cases h5 : n<90
  · have H := batch_5 ⟨n-75,by omega⟩
    change checkAt (75+(n-75)) at H
    rwa [show 75+(n-75)=n by omega] at H
  by_cases h6 : n<105
  · have H := batch_6 ⟨n-90,by omega⟩
    change checkAt (90+(n-90)) at H
    rwa [show 90+(n-90)=n by omega] at H
  by_cases h7 : n<120
  · have H := batch_7 ⟨n-105,by omega⟩
    change checkAt (105+(n-105)) at H
    rwa [show 105+(n-105)=n by omega] at H
  by_cases h8 : n<135
  · have H := batch_8 ⟨n-120,by omega⟩
    change checkAt (120+(n-120)) at H
    rwa [show 120+(n-120)=n by omega] at H
  by_cases h9 : n<150
  · have H := batch_9 ⟨n-135,by omega⟩
    change checkAt (135+(n-135)) at H
    rwa [show 135+(n-135)=n by omega] at H
  by_cases h10 : n<165
  · have H := batch_10 ⟨n-150,by omega⟩
    change checkAt (150+(n-150)) at H
    rwa [show 150+(n-150)=n by omega] at H
  by_cases h11 : n<180
  · have H := batch_11 ⟨n-165,by omega⟩
    change checkAt (165+(n-165)) at H
    rwa [show 165+(n-165)=n by omega] at H
  by_cases h12 : n<195
  · have H := batch_12 ⟨n-180,by omega⟩
    change checkAt (180+(n-180)) at H
    rwa [show 180+(n-180)=n by omega] at H
  by_cases h13 : n<210
  · have H := batch_13 ⟨n-195,by omega⟩
    change checkAt (195+(n-195)) at H
    rwa [show 195+(n-195)=n by omega] at H
  by_cases h14 : n<225
  · have H := batch_14 ⟨n-210,by omega⟩
    change checkAt (210+(n-210)) at H
    rwa [show 210+(n-210)=n by omega] at H
  by_cases h15 : n<240
  · have H := batch_15 ⟨n-225,by omega⟩
    change checkAt (225+(n-225)) at H
    rwa [show 225+(n-225)=n by omega] at H
  by_cases h16 : n<255
  · have H := batch_16 ⟨n-240,by omega⟩
    change checkAt (240+(n-240)) at H
    rwa [show 240+(n-240)=n by omega] at H
  by_cases h17 : n<270
  · have H := batch_17 ⟨n-255,by omega⟩
    change checkAt (255+(n-255)) at H
    rwa [show 255+(n-255)=n by omega] at H
  by_cases h18 : n<285
  · have H := batch_18 ⟨n-270,by omega⟩
    change checkAt (270+(n-270)) at H
    rwa [show 270+(n-270)=n by omega] at H
  by_cases h19 : n<300
  · have H := batch_19 ⟨n-285,by omega⟩
    change checkAt (285+(n-285)) at H
    rwa [show 285+(n-285)=n by omega] at H
  by_cases h20 : n<315
  · have H := batch_20 ⟨n-300,by omega⟩
    change checkAt (300+(n-300)) at H
    rwa [show 300+(n-300)=n by omega] at H
  by_cases h21 : n<330
  · have H := batch_21 ⟨n-315,by omega⟩
    change checkAt (315+(n-315)) at H
    rwa [show 315+(n-315)=n by omega] at H
  by_cases h22 : n<345
  · have H := batch_22 ⟨n-330,by omega⟩
    change checkAt (330+(n-330)) at H
    rwa [show 330+(n-330)=n by omega] at H
  by_cases h23 : n<360
  · have H := batch_23 ⟨n-345,by omega⟩
    change checkAt (345+(n-345)) at H
    rwa [show 345+(n-345)=n by omega] at H
  by_cases h24 : n<375
  · have H := batch_24 ⟨n-360,by omega⟩
    change checkAt (360+(n-360)) at H
    rwa [show 360+(n-360)=n by omega] at H
  by_cases h25 : n<390
  · have H := batch_25 ⟨n-375,by omega⟩
    change checkAt (375+(n-375)) at H
    rwa [show 375+(n-375)=n by omega] at H
  by_cases h26 : n<405
  · have H := batch_26 ⟨n-390,by omega⟩
    change checkAt (390+(n-390)) at H
    rwa [show 390+(n-390)=n by omega] at H
  by_cases h27 : n<420
  · have H := batch_27 ⟨n-405,by omega⟩
    change checkAt (405+(n-405)) at H
    rwa [show 405+(n-405)=n by omega] at H
  by_cases h28 : n<435
  · have H := batch_28 ⟨n-420,by omega⟩
    change checkAt (420+(n-420)) at H
    rwa [show 420+(n-420)=n by omega] at H
  by_cases h29 : n<450
  · have H := batch_29 ⟨n-435,by omega⟩
    change checkAt (435+(n-435)) at H
    rwa [show 435+(n-435)=n by omega] at H
  by_cases h30 : n<465
  · have H := batch_30 ⟨n-450,by omega⟩
    change checkAt (450+(n-450)) at H
    rwa [show 450+(n-450)=n by omega] at H
  by_cases h31 : n<480
  · have H := batch_31 ⟨n-465,by omega⟩
    change checkAt (465+(n-465)) at H
    rwa [show 465+(n-465)=n by omega] at H
  have H := batch_32 ⟨n-480,by omega⟩
  change checkAt (480+(n-480)) at H
  rwa [show 480+(n-480)=n by omega] at H

#print axioms all_codes
end ResearchVerification.Friedland.SquareH2.CompactCarryAudit
