import WideMatrixTail30

/-! Exact pure tangent-arm tails at arbitrary size, without a density table. -/
namespace RectangularH3.Wide29
open Split26 SplitRoute25

variable {a a' b c d q p p' D y y' s u k : ℕ}

theorem pure_join (h : NatRealized a q c 0 0 y p)
    (g : NatRealized a q d 0 0 y' p) : NatRealized a q (c+d) 0 0 (y+y') p :=
  realized_nat_split a q c d 0 0 0 0 y y' p h g

theorem pure_stack (h : NatRealized a q c 0 0 y p)
    (g : NatRealized a' q c 0 0 y' p') : NatRealized (a+a') q c 0 0 (y+y') (p+p') :=
  realized_ab (realized_bc (realized_nat_split q c a a' 0 0 y y' p p' 0
    (realized_bc (realized_ab h)) (realized_bc (realized_ab g))))

theorem pure_cross (h : NatRealized a q c 0 0 y p) (n : ℕ) :
    NatRealized a (q*n) c 0 0 y (p*n) := by
  induction n with
  | zero => exact realized_bc (emptyC ..)
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact realized_bc (pure_join (realized_bc ih) (realized_bc h))

theorem pure_one (h : q*(a-y)≤p) : NatRealized a q 1 0 0 y p := by
  have H : NatRealized q 1 a 0 y (q*(a-y)) 0 := matrix_tail a y (by omega)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le h
  rw [hs]
  have K := realized_nat_split q 1 a 0 0 0 y 0 (q*(a-y)) s 0 H (emptyC ..)
  exact realized_ab (realized_bc K)

private theorem oneA (b c : ℕ) : NatRealized 1 b c 0 0 c 0 := by
  induction c with
  | zero => exact emptyC ..
  | succ c ih => exact pure_join ih (pure_one (by rw [Nat.sub_self,Nat.mul_zero]))

private theorem pure_pad_rect (h : NatRealized a q c 0 0 y p) (i j : ℕ) :
    NatRealized (a+i+j) q c 0 0 (y+c*i) (p+q*j) := by
  have g (i : ℕ) : NatRealized (a+i) q c 0 0 (y+c*i) p := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
      exact pure_stack ih (oneA q c)
  induction j with
  | zero => simpa using g i
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    have H := pure_stack ih (realized_bc (oneA c q))
    exact H

private theorem threeByTwo : NatRealized 3 3 2 0 0 3 5 := by
  apply route_sound small_realized
  have h0 := Route.arm
  have h1 := Route.two
  have h2 := Route.split 1 1 1 1 0 0 0 0 0 1 1 h0 h1
  have h3 := Route.ab h2
  have h4 := Route.bc h3
  have h5 := Route.bc h0
  have h6 := Route.ab h5
  have h7 := Route.split 1 1 1 1 0 0 0 1 1 0 0 h5 h6
  have h8 := Route.bc h7
  have h9 := Route.split 1 2 1 1 0 0 1 1 0 0 1 h8 h8
  have h10 := Route.bc h9
  have h11 := Route.split 1 2 1 2 0 0 1 2 1 1 0 h4 h10
  have h12 := Route.ab h11
  have h13 := Route.bc h12
  have h14 := Route.small inverse_check
  have h15 := Route.bc h14
  have h16 := Route.split 2 3 1 2 0 0 2 3 0 0 3 h13 h15
  have h17 := Route.ab h16
  have h18 := Route.bc h17
  exact h18

/-- A two-coordinate tail for thirds. When D ≡ 1 (mod 3), two independent
single slices would waste an arm. The small coupled chart saves that arm. -/
theorem pair_thirds (h : D+p=3*a) (hD : 4≤D) (hp : 4≤p)
    (_hm : p%3≠0) (hy : 2*D≤3*y) : NatRealized a 3 2 0 0 y p := by
  by_cases hi : D%3=1
  · have H := pure_pad_rect threeByTwo ((D-4)/3) ((p-5)/3)
    rw [show 3+(D-4)/3+(p-5)/3=a by omega,show 5+3*((p-5)/3)=p by omega] at H
    exact realized_ab (extraX (realized_ab H) (by omega))
  · have H : NatRealized a 3 1 0 0 ((D+2)/3) p := pure_one (by omega)
    exact realized_ab (extraX (realized_ab (pure_join H H)) (by omega))

theorem pure_blocks (h : NatRealized a q q 0 0 D p) (k : ℕ) :
    NatRealized a q (q*k) 0 0 (D*k) p := realized_bc (pure_repeat (realized_bc h) k)

/-- Exact integer test for any pure tail width, no divisibility hypothesis. -/
theorem pure_tail (hq : q=2 ∨ q=3) (h : D+p=q*a)
    (hD : q<D) (hp : q<p) (hm : p%q≠0) (hy : D*c≤q*y) :
    NatRealized a q c 0 0 y p := by
  have hq' : 0<q := by omega
  have square : NatRealized a q q 0 0 D p := by
    rcases hq with rfl|rfl
    · exact pure_two h hD hp (by omega)
    · exact pure_three h hD hp hm
  let k := c/q
  let i := c%q
  have hi : i<q := Nat.mod_lt _ hq'
  have hc : c=q*k+i := (Nat.div_add_mod _ _).symm
  have hx : q*(D*k)+D*i ≤ q*y := by
    calc
      _ = D*(q*k+i) := by ring
      _ ≤ _ := hc ▸ hy
  have hk : D*k≤y := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_right _ (D*i)).trans hx) hq'
  have hx' : D*i ≤ q*(y-D*k) := by rw [Nat.mul_sub]; omega
  have tail : NatRealized a q i 0 0 (y-D*k) p := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with h0|h1|h2
    · rw [h0]; exact emptyC ..
    · rw [h1,Nat.mul_one] at hx'
      rw [h1]
      apply pure_one
      rw [Nat.mul_sub]; omega
    · have h3 : q=3 := by omega
      subst q
      rw [h2,Nat.mul_comm D] at hx'
      rw [h2]
      exact pair_thirds h hD hp hm hx'
  have H := pure_join (pure_blocks square k) tail
  rwa [← hc,Nat.add_sub_of_le hk] at H

#print axioms pure_one
#print axioms pair_thirds
#print axioms pure_tail
end RectangularH3.Wide29
