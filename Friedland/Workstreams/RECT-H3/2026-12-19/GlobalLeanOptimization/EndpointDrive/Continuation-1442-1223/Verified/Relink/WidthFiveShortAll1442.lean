import WidthFiveShortOdd1302
import MatchingCovers
namespace RectangularH3.WidthStep
open scoped Nat

theorem expected_five_short_even_one1442 {b:ℕ} (hb:8≤b) (he:b%2=0) :
    expected 5 b (b+1)=5*(b/2)-2 := by
  obtain ⟨n,rfl⟩ : ∃ n:ℕ,b=2*n := ⟨b/2,by omega⟩
  have hn : 4≤n := by omega
  have hnZ : (4:ℤ)≤(n:ℤ) := by exact_mod_cast hn
  have hD : 5+2*n+(2*n+1)-2=4*n+4 := by omega
  have h2 : 2*n/2=n := by omega
  rw [h2]
  change 5*(2*n)*(2*n+1) ⌈/⌉ (5+2*n+(2*n+1)-2)=_
  rw [hD,ceil_eq_iff (by omega : 0<4*n+4) (by omega : 0<5*n-2)]
  constructor
  · apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 2≤5*n by omega),
      Nat.cast_sub (show 1≤5*n-2 by omega)]
    nlinarith
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 2≤5*n by omega)]
    nlinarith

/-- Combine the accepted odd-width ray with the even-margin branch and its
two actual Matching bases. No new geometric exception is required. -/
theorem grid_five_short_all1442 {b:ℕ}(hb:5≤b) :
    GridSpan 5 b (b+1) (expected 5 b (b+1)) := by
  by_cases hOdd : b%2=1
  · exact grid_five_short_odd1302 hb hOdd
  have he : b%2=0 := by omega
  have h6 : GridSpan 5 6 7 (expected 5 6 7) := by
    apply Boundary.Matching.grid_of_gate (by decide) (by decide)
    unfold Boundary.Matching.Gate Boundary.Matching.maxOwners
    decide +kernel
  have h8 : GridSpan 5 8 9 (expected 5 8 9) := by
    apply Boundary.Matching.grid_of_gate (by decide) (by decide)
    unfold Boundary.Matching.Gate Boundary.Matching.maxOwners
    decide +kernel
  by_cases h:b<8
  · have h0:b=6 := by omega
    rwa [h0]
  · obtain ⟨n,hn⟩ : ∃ n,b=8+2*n := ⟨(b-8)/2,by omega⟩
    have hh : ∀ n:ℕ,GridSpan 5 (8+2*n) (8+2*n+1) (expected 5 (8+2*n) (8+2*n+1)) := by
      intro n
      induction n with
      | zero => simpa using h8
      | succ n ih =>
        let B:=8+2*n
        have hM : B+(B+1)-2*(2*expected 5 B (B+1)/5)≤5-2 := by
          rw [expected_five_short_even_one1442 (by dsimp[B];omega) (by dsimp[B];omega)]
          dsimp[B];omega
        have hStep := width_step_margin1140 (a:=5) (b:=B) (c:=B+1)
          (by decide) (by omega) (by omega) hM ih
        have hR : expected 5 (B+2) (B+2+1)=expected 5 B (B+1)+5 := by
          rw [expected_five_short_even_one1442 (by dsimp[B];omega) (by dsimp[B];omega),
            expected_five_short_even_one1442 (by dsimp[B];omega) (by dsimp[B];omega)]
          dsimp[B];omega
        rw [←hR] at hStep
        simpa [B,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hStep
    rw [hn]
    exact hh n
#print axioms expected_five_short_even_one1442
#print axioms grid_five_short_all1442
end RectangularH3.WidthStep
