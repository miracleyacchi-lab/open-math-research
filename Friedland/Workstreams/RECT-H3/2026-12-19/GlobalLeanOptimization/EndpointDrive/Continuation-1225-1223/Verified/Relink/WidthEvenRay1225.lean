import WidthMarginArithmetic1225
import WidthStableRank1225
import WidthBalancedEdges1140
namespace RectangularH3.WidthStep
open scoped Nat
/-- A single actual base witness supplies every later width of its parity
once the §5.9 rank correction is below 1/4. This is the even-margin
part of Theorem 5.1, not an assumption of S over the whole ray. -/
theorem width_even_stable_ray1225 {a b d : ℕ} (ha : 4≤a) (hab : a≤b)
    (hd : d≤a-2) (hEven : (2*b+d-a+2)%2=0)
    (hSmall : a*((a-2)^2-d^2)<a+b+(b+d)-2)
    (base : GridSpan a b (b+d) (expected a b (b+d))) :
    ∀ n : ℕ, GridSpan a (b+2*n) (b+2*n+d) (expected a (b+2*n) (b+2*n+d)) := by
  intro n
  induction n with
  | zero => simpa using base
  | succ n ih =>
    let B:=b+2*n
    let C:=B+d
    have hMargin : B+C-2*(2*expected a B C/a)≤a-2 :=
      expected_even_margin1225 ha (by dsimp[B];omega) (by dsimp[C];omega)
        (by dsimp[C];omega) (by dsimp[B,C];omega)
    have h := width_step_margin1140 ha (by dsimp[C];omega)
      (by dsimp[C];omega) hMargin ih
    have hRank := width_stable_increment1225 (b:=B) ha (by dsimp[B];omega) hd
      (by dsimp[B];omega)
    change GridSpan a (B+2) (C+2) (expected a B C+a) at h
    rw [←hRank] at h
    simpa [B,C,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Strong induction on the actual width, with only first parity widths
and genuine rank-jump widths left as base obligations. -/
theorem width_even_of_jump_bases1225 {a d : ℕ} (ha : 4≤a)
    (hd : d≤a-2) (hParity : (a+d)%2=0)
    (base : ∀ b, a≤b → (b<a+2 ∨
      expected a b (b+d)≠expected a (b-2) (b-2+d)+a) →
      GridSpan a b (b+d) (expected a b (b+d))) :
    ∀ b, a≤b → GridSpan a b (b+d) (expected a b (b+d)) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb
    by_cases hBase : b<a+2 ∨ expected a b (b+d)≠expected a (b-2) (b-2+d)+a
    · exact base b hb hBase
    · have hOld := ih (b-2) (by omega) (by omega)
      have he : ((b-2)+(b-2+d)-a+2)%2=0 := by omega
      have hM := expected_even_margin1225 (b:=b-2) (c:=b-2+d) ha
        (by omega) (by omega) (by omega) he
      have hStep := width_step_margin1140 ha (by omega : b-2≤b-2+d)
        (by omega : b-2+d≤b-2+a-2) hM hOld
      have hR : expected a b (b+d)=expected a (b-2) (b-2+d)+a := by tauto
      rw [←hR] at hStep
      simpa only [show b-2+2=b by omega, show b-2+d+2=b+d by omega] using hStep

/-- Beyond the exact small-correction bound no noninitial rank jump is
possible. This is the finite base-domain reduction without enumerating it. -/
theorem width_even_of_bounded_bases1225 {a d : ℕ} (ha : 4≤a)
    (hd : d≤a-2) (hParity : (a+d)%2=0)
    (base : ∀ b, a≤b → (b<a+2 ∨
      a*((a-2)^2-d^2)≥a+(b-2)+(b-2+d)-2) →
      GridSpan a b (b+d) (expected a b (b+d))) :
    ∀ b, a≤b → GridSpan a b (b+d) (expected a b (b+d)) := by
  apply width_even_of_jump_bases1225 ha hd hParity
  intro b hb hJump
  rcases hJump with hfirst|hJump
  · exact base b hb (Or.inl hfirst)
  · by_cases hfirst : b<a+2
    · exact base b hb (Or.inl hfirst)
    · apply base b hb
      right
      by_contra! hSmall
      have he := width_stable_increment1225 (b:=b-2) ha (by omega) hd hSmall
      exact hJump (by simpa only [show b-2+2=b by omega,show b-2+d+2=b+d by omega] using he)

#print axioms width_even_stable_ray1225
#print axioms width_even_of_jump_bases1225
#print axioms width_even_of_bounded_bases1225
end RectangularH3.WidthStep
