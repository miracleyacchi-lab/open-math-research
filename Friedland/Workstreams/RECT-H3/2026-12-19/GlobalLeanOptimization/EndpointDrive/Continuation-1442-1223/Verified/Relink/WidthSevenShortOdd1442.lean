import WidthExceptionGrid1405
import WidthShortFourRays1442
import MatchingCovers
namespace RectangularH3.WidthStep
open scoped Nat

theorem expected_seven_short_odd_tail1442 {b:ℕ}(hb:21≤b) (he:b%2=1) :
    expected 7 b (b+2)=7*(b/2)-1 := by
  obtain ⟨n,rfl⟩ : ∃ n:ℕ,b=2*n+1 := ⟨b/2,by omega⟩
  have hn : 10≤n := by omega
  have hnZ : (10:ℤ)≤(n:ℤ) := by exact_mod_cast hn
  have hD : 7+(2*n+1)+(2*n+1+2)-2=4*n+9 := by omega
  have h2 : (2*n+1)/2=n := by omega
  rw [h2]
  change 7*(2*n+1)*(2*n+1+2) ⌈/⌉ (7+(2*n+1)+(2*n+1+2)-2)=_
  rw [hD,ceil_eq_iff (by omega : 0<4*n+9) (by omega : 0<7*n-1)]
  constructor
  · apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 1≤7*n by omega),Nat.cast_sub (show 1≤7*n-1 by omega)]
    nlinarith
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 1≤7*n by omega)]
    nlinarith

/-- The odd width a=7,d=2 has only the first base and rank-jump
b=21. Their actual Matching gates are used, with the finite prefix and
entire stable tail supplied by the physical width step. -/
theorem grid_seven_short_odd1442 {b:ℕ}(hb:7≤b) (he:b%2=1) :
    GridSpan 7 b (b+2) (expected 7 b (b+2)) := by
  have h7 : GridSpan 7 7 9 (expected 7 7 9) := by
    apply Boundary.Matching.swap_last
    apply Boundary.Matching.grid_of_gate (by decide) (by decide)
    unfold Boundary.Matching.Gate Boundary.Matching.maxOwners
    decide +kernel
  have h21 : GridSpan 7 21 23 (expected 7 21 23) := by
    apply Boundary.Matching.grid_of_gate (by decide) (by decide)
    unfold Boundary.Matching.Gate Boundary.Matching.maxOwners
    decide +kernel
  by_cases h:b<21
  · have hHead : ∀ n:ℕ,n≤6 →
        GridSpan 7 (7+2*n) (7+2*n+2) (expected 7 (7+2*n) (7+2*n+2)) := by
      intro n
      induction n with
      | zero => intro _;simpa using h7
      | succ n ih =>
        intro hn
        have hOld:=ih (by omega)
        have hStep:=width_short_strict_step1405 (a:=7) (b:=7+2*n) (c:=7+2*n+2)
          (by decide) (by omega) (by omega) (by omega) hOld
        have hR:expected 7 (7+2*(n+1)) (7+2*(n+1)+2)=
          expected 7 (7+2*n) (7+2*n+2)+7 := by
          have hN:n≤5:=by omega
          interval_cases n <;> decide +kernel
        rw [hR]
        simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hStep
    obtain ⟨n,hn⟩ : ∃ n,b=7+2*n := ⟨(b-7)/2,by omega⟩
    rw [hn]
    exact hHead n (by omega)
  · have hRay := width_short_ray1442 (a:=7) (b:=21) (d:=2)
      (by decide) (by decide) (by decide) h21 (by
        intro n
        rw [expected_seven_short_odd_tail1442 (by omega) (by omega),
          expected_seven_short_odd_tail1442 (by omega) (by omega)]
        omega)
    obtain ⟨n,hn⟩ : ∃ n,b=21+2*n := ⟨(b-21)/2,by omega⟩
    rw [hn]
    exact hRay n
#print axioms expected_seven_short_odd_tail1442
#print axioms grid_seven_short_odd1442
end RectangularH3.WidthStep
