import Axes
namespace ResearchVerification.Friedland.SquareH2.ClosedAxes
open SquareWidthAnchors CompleteCoverage
def exceptions : Array (ℕ × ℕ) := #[(14,14),(14,15),(14,16),(14,17),(14,18),(14,19),(14,20),(14,21),(14,22),(14,23),(14,24),(14,25),(14,26),(14,28),(15,15),(15,17),(15,26),(15,28),(16,20),(17,18),(17,35),(17,37),(17,39),(18,21),(18,26),(18,28),(18,30),(19,23),(20,20),(20,21),(20,34),(21,23),(21,26),(22,25),(22,26),(23,23),(23,24),(23,26)]
def gap (i : Fin 38) := exceptions[i.val]?.getD (0,0)
def InList (a m : ℕ) : Prop := ∃ i, gap i = (a,m)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem starts : ∀ i : Fin 107, 14  ≤  (item i).1 → ∃ j : Fin 38,gap j=item i := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_next : ∀ i : Fin 38,
    expected (gap i).1 ((gap i).2+2)=expected (gap i).1 (gap i).2+(gap i).1 →
    ∃ j : Fin 38,gap j=((gap i).1,(gap i).2+2) := by
  decide +kernel
theorem except_list (a : ℕ) (ha : 14 ≤ a) :
    ∀ m, a ≤ m → ¬InList a m → BoundedSquare a m := by
  refine all_widths_of_anchors a (by omega) _ ?_ ?_
  · intro m h cap hnot
    by_cases H : 32 ≤ a ∨ (21 ≤ a ∧ 2*a ≤ m)
    · exact ExactAssembly.uniform geometry a m (by omega) h.1 H
    obtain ⟨i,hi⟩ := EvenClosure.locate a m (by omega) (by omega) h cap (by omega)
    by_cases h1 : i.val < 535
    · have b : BoundedSquare (caseAt i.val).1 (caseAt i.val).2 := first ⟨i.val,h1⟩
      rwa [hi] at b
    · have h0 : ¬ i.val<495 := by omega
      simp only [caseAt,if_neg h0,if_neg h1] at hi
      let k : Fin 107 := ⟨i.val-535,by omega⟩
      have he : item k=(a,m) := hi
      have he' := starts k (by rw [he];exact ha)
      rw [he] at he'
      exact (hnot he').elim
  · intro m hm hr ih hn
    apply UniversalSquareGrowth.width_step a m (by omega) (by omega) hm hr
    apply ih
    rintro ⟨i,hi⟩
    have h := gap_next i
    rw [hi] at h
    exact hn (h hr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_widths : ∀ i : Fin 38,(gap i).2<40 := by decide +kernel
theorem from40 (a m : ℕ) (ha : 14 ≤ a) (hm : a ≤ m) (h : 40 ≤ m) : BoundedSquare a m := by
  apply except_list a ha m hm
  rintro ⟨i,hi⟩
  have he := small_widths i
  rw [hi] at he
  exact (Nat.not_lt_of_ge h) he
end ResearchVerification.Friedland.SquareH2.ClosedAxes
