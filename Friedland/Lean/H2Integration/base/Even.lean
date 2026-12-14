import Sched

namespace ResearchVerification.Friedland.SquareH2.EvenClosure

open SquareWidthAnchors RefinedUniformBands ExactAssembly CompleteCoverage
open scoped Nat BigOperators

theorem even_band {a : ℕ} (he : a%2=0) (w : Band) (m G : ℕ)
    (R : RefinedAllocationBridge.Region w a m G) : BoundedSquare a m := by
  obtain ⟨s,rfl⟩ : ∃ s, a=2*s := ⟨a/2,by omega⟩
  exact RefinedAllocationBridge.even w s m G R

theorem even_uniform (a m : ℕ) (he : a%2=0) (hm : a ≤ m)
    (H : 32 ≤ a ∨ (21 ≤ a ∧ 2*a ≤ m)) : BoundedSquare a m := by
  have hmQ : (a:ℚ) ≤ m := by exact_mod_cast hm
  by_cases hf : 2*a ≤ m
  · have ha21 : 21 ≤ a := by omega
    have hQ : (2:ℚ)*a ≤ m := by exact_mod_cast hf
    exact even_band he farBand m 4
      (farRegion a m ha21 hm hQ)
  · have ha32 : 32 ≤ a := by omega
    have hQ : (m:ℚ) ≤ 2*a := by
      exact_mod_cast (show m ≤ 2*a by omega)
    by_cases hN : 4*m ≤ 5*a
    · have hNQ : (4:ℚ)*m ≤ 5*a := by exact_mod_cast hN
      exact even_band he near1Band m 5
        (near1Region a m ha32 hm (by linarith only [hmQ]) (by linarith only [hNQ]))
    · have hNQ : (5:ℚ)*a ≤ 4*m := by
        exact_mod_cast (show 5*a ≤ 4*m by omega)
      exact even_band he near2Band m 5
        (near2Region a m ha32 hm (by linarith only [hNQ]) hQ)

set_option maxHeartbeats 0 in
theorem locate (a m : ℕ)
    (ha : 8 ≤ a) (ha' : a < 32) (h : Anchor a m)
    (hcap : m ≤ a+a*(a-2)*(a-2)+1)
    (hn : a < 21 ∨ m < 2*a) : ∃ i : Fin 642, caseAt i.val=(a,m) := by
  have H : a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 ∨ a=30 ∨ a=31 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hlim : m < 298 := by omega
    obtain ⟨i,hi⟩ := lookup 8 m refs8
      (cover8 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 452 := by omega
    obtain ⟨i,hi⟩ := lookup 9 m refs9
      (cover9 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 652 := by omega
    obtain ⟨i,hi⟩ := lookup 10 m refs10
      (cover10 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 904 := by omega
    obtain ⟨i,hi⟩ := lookup 11 m refs11
      (cover11 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 1214 := by omega
    obtain ⟨i,hi⟩ := lookup 12 m refs12
      (cover12 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 1588 := by omega
    obtain ⟨i,hi⟩ := lookup 13 m refs13
      (cover13 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 2032 := by omega
    obtain ⟨i,hi⟩ := lookup 14 m refs14
      (cover14 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 2552 := by omega
    obtain ⟨i,hi⟩ := lookup 15 m refs15
      (cover15 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 3154 := by omega
    obtain ⟨i,hi⟩ := lookup 16 m refs16
      (cover16 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 3844 := by omega
    obtain ⟨i,hi⟩ := lookup 17 m refs17
      (cover17 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 4628 := by omega
    obtain ⟨i,hi⟩ := lookup 18 m refs18
      (cover18 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 5512 := by omega
    obtain ⟨i,hi⟩ := lookup 19 m refs19
      (cover19 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 6502 := by omega
    obtain ⟨i,hi⟩ := lookup 20 m refs20
      (cover20 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 42 := by omega
    obtain ⟨i,hi⟩ := lookup 21 m refs21
      (cover21 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 44 := by omega
    obtain ⟨i,hi⟩ := lookup 22 m refs22
      (cover22 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 46 := by omega
    obtain ⟨i,hi⟩ := lookup 23 m refs23
      (cover23 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 48 := by omega
    obtain ⟨i,hi⟩ := lookup 24 m refs24
      (cover24 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 50 := by omega
    obtain ⟨i,hi⟩ := lookup 25 m refs25
      (cover25 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 52 := by omega
    obtain ⟨i,hi⟩ := lookup 26 m refs26
      (cover26 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 54 := by omega
    obtain ⟨i,hi⟩ := lookup 27 m refs27
      (cover27 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 56 := by omega
    obtain ⟨i,hi⟩ := lookup 28 m refs28
      (cover28 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 58 := by omega
    obtain ⟨i,hi⟩ := lookup 29 m refs29
      (cover29 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 60 := by omega
    obtain ⟨i,hi⟩ := lookup 30 m refs30
      (cover30 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩
  · have hlim : m < 62 := by omega
    obtain ⟨i,hi⟩ := lookup 31 m refs31
      (cover31 ⟨m,hlim⟩ h.1 h.2)
    exact ⟨i,hi⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem even_saved (i : Fin 495)
    (he : (CompleteCoverage.scheduled[i.val]?.getD (0,0)).1%2=0) :
    BoundedSquare (CompleteCoverage.scheduled[i.val]?.getD (0,0)).1
      (CompleteCoverage.scheduled[i.val]?.getD (0,0)).2 := by
  let w := CompactScheduleBridge.saved i
  have heq : (w.a,w.m)=CompleteCoverage.scheduled[i.val]?.getD (0,0) :=
    (alignment i).1
  rw [← heq] at he ⊢
  exact CompactScheduleBridge.even_saved i he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first (i : Fin 535) (he : (caseAt i.val).1%2=0) :
    BoundedSquare (caseAt i.val).1 (caseAt i.val).2 := by
  by_cases h0 : i.val < 495
  · simp only [caseAt,if_pos h0] at he ⊢
    exact even_saved ⟨i.val,h0⟩ he
  · have h1 := i.isLt
    have h := MiddleCodes.bounded ⟨i.val-495,by omega⟩
    simpa only [caseAt,if_neg h0,if_pos h1,
      MiddleCodes.middleCode,MiddleCodes.code] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem literal_small : ∀ i : Fin 107, (literal[i.val]?.getD (0,0)).1 < 24 := by
  decide +kernel

/-- Only literal entries of the current axis are needed. -/
theorem even_all (a : ℕ) (ha : 8 ≤ a) (he : a%2=0)
    (L : ∀ i : Fin 107, (literal[i.val]?.getD (0,0)).1 = a →
      BoundedSquare a (literal[i.val]?.getD (0,0)).2) :
    ∀ m, a ≤ m → BoundedSquare a m := by
  apply all_widths_of_anchors a (by omega) (BoundedSquare a) _
    (fun m => UniversalSquareGrowth.width_step a m (by omega) (by omega))
  intro m h cap
  by_cases H : 32 ≤ a ∨ (21 ≤ a ∧ 2*a ≤ m)
  · exact even_uniform a m he h.1 H
  obtain ⟨i,hi⟩ := locate a m ha (by omega) h cap (by omega)
  by_cases h1 : i.val < 535
  · have hh : (caseAt i.val).1%2=0 := by rw [hi]; exact he
    have b : BoundedSquare (caseAt i.val).1 (caseAt i.val).2 :=
      first ⟨i.val,h1⟩ hh
    rwa [hi] at b
  · have h0 : ¬ i.val < 495 := by omega
    simp only [caseAt,if_neg h0,if_neg h1] at hi
    have b : BoundedSquare a (literal[i.val-535]?.getD (0,0)).2 :=
      L ⟨i.val-535,by omega⟩ (congrArg Prod.fst hi)
    rwa [hi] at b

/-- Unconditional finite-grid witnesses in every width at even axes from 24. -/
theorem from24 (a m : ℕ) (ha : 24 ≤ a) (he : a%2=0) (hm : a ≤ m) :
    BoundedSquare a m := by
  apply even_all a (by omega) he _ m hm
  intro i hi
  have h := literal_small i
  omega

end ResearchVerification.Friedland.SquareH2.EvenClosure
