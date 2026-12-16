import PlateauEndpoint
import MatchingCases

namespace RectangularH3.MatchingCaseThree
open scoped Nat

/-- The zero-excess donor case of sliced matching. Here the rank
condition for the actual tangent matrix is still a separate theorem. -/
structure ExactDonorBudget (A B C r t q d : ℕ) : Prop where
  marks : A*t≤r
  room_middle : B=t+d+1
  room_third : (q+1)*t≤C
  count : t=q*d+1
  positive_d : 0<d
  positive_q : 0<q
  q_bound : q<A
  exact_receiver_budget : B*C≤r+t*L B C

private theorem rank_formula (n : ℕ) :
    expected 4 (3*n+2) (6*n+5)=8*n+5 := by
  have hD : 4+(3*n+2)+(6*n+5)-2=9*n+9 := by omega
  have hlow : (9*n+9)*(8*n+5-1)+4=4*(3*n+2)*(6*n+5) := by
    rw [show 8*n+5-1=8*n+4 by omega]
    ring
  have hhi : (9*n+9)*(8*n+5)=4*(3*n+2)*(6*n+5)+(9*n+5) := by ring
  unfold expected
  rw [hD]
  exact (ceil_eq_iff (by omega : 0<9*n+9) (by omega : 0<8*n+5)).2
    ⟨by omega,by omega⟩

theorem long_two_receiver_family {n : ℕ} (hn : 4≤n) :
    let b := 3*n+2
    let c := 6*n+5
    let r := expected 4 b c
    Strict 4 b c ∧ L 4 b<c ∧ r=8*n+5 ∧ ¬4∣r ∧ ¬b∣r ∧
    ExactDonorBudget 4 b c r (2*n+1) 2 n := by
  intro b c r
  have hb : b=3*n+2 := rfl
  have hc : c=6*n+5 := rfl
  have hr : r=8*n+5 := rank_formula n
  have hh : (4-1)*(b-1)=9*n+3 := by rw [hb,show 3*n+2-1=3*n+1 by omega]; ring
  have hStrict : Strict 4 b c := ⟨by decide,by omega,by omega,by change c<(4-1)*(b-1); omega⟩
  have hL : L 4 b<c := by unfold L; omega
  have hm4 : ¬4∣r := by rw [hr,Nat.dvd_iff_mod_eq_zero]; omega
  have hmb : ¬b∣r := by
    rintro ⟨k,hk⟩
    have h₂ : 2*b<r := by omega
    have h₃ : r<3*b := by omega
    have hK : 2<k := by
      by_contra! h
      have H := Nat.mul_le_mul_left b h
      rw [← hk,Nat.mul_comm b 2] at H
      omega
    have H := Nat.mul_le_mul_left b (show 3≤k by omega)
    rw [← hk,Nat.mul_comm b 3] at H
    omega
  refine ⟨hStrict,hL,hr,hm4,hmb,⟨by omega,by omega,by omega,by omega,
    by omega,by decide,by decide,?_⟩⟩
  rw [hb,hc,hr,show L (3*n+2) (6*n+5)=9*n+5 by unfold L; omega]
  apply le_of_eq
  ring

/-- These formats cannot be obtained by the already checked uniform
single-neighbor gate in any of its three orientations. This is a
limitation of that construction only. -/
theorem uniform_fails {n : ℕ} (hn : 4≤n) :
    ¬RectangularH3.Boundary.Matching.Covers 4 (3*n+2) (6*n+5) := by
  open RectangularH3.Boundary.Matching in
  unfold Covers
  simp only [rank_formula]
  intro hi
  rcases hi with h|h|h
  · unfold Gate at h
    have m := (max_owner_fits (a:=4) (b:=3*n+2) (r:=8*n+5) (by omega : 0<6*n+5)).2.2
    have hm : maxOwners 4 (3*n+2) (6*n+5) (8*n+5)≤1 := by
      by_contra! hh
      have H := Nat.mul_le_mul_left (6*n+5) hh
      rw [Nat.mul_comm (6*n+5) 2] at H
      omega
    have H := Nat.mul_le_mul_right (L 4 (3*n+2)) hm
    rw [Nat.one_mul] at H
    unfold L at h H
    omega
  · unfold Gate at h
    have m := (max_owner_fits (a:=4) (b:=6*n+5) (r:=8*n+5) (by omega : 0<3*n+2)).1
    have hm : maxOwners 4 (6*n+5) (3*n+2) (8*n+5)≤2 := by omega
    have H := Nat.mul_le_mul_right (L 4 (6*n+5)) hm
    unfold L at h H
    omega
  · unfold Gate at h
    have m := (max_owner_fits (a:=3*n+2) (b:=6*n+5) (r:=8*n+5) (by decide : 0<4)).1
    have hm : maxOwners (3*n+2) (6*n+5) 4 (8*n+5)<2*n+1 := by omega
    have hp : 0<L (3*n+2) (6*n+5) := by unfold L; omega
    have H := Nat.mul_lt_mul_of_pos_right hm hp
    have hEq : (3*n+2)*(6*n+5)=8*n+5+(2*n+1)*L (3*n+2) (6*n+5) := by
      rw [show L (3*n+2) (6*n+5)=9*n+5 by unfold L; omega]
      ring
    omega

#print axioms long_two_receiver_family
#print axioms uniform_fails
end RectangularH3.MatchingCaseThree
