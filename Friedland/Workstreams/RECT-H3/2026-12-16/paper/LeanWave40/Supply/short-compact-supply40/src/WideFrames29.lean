import SplitFin26
import SplitLeaf26
import NarrowLeaf28N3

/-!
# Repeating rational-density charts at unbounded width

Each full label in the other half of a split contributes an actual arm,
not a free extra row. All gluing below uses the common-open theorem
`realized_nat_split` with those exact complementary label counts.
-/
namespace RectangularH3.Wide29
open Split26

variable {a b c d q p D y z t u R : ℕ}

/-- Empty axes provide harmless extra arms; no new geometric hypothesis. -/
theorem emptyC (a b r x y z : ℕ) : NatRealized a b 0 r x y z := by
  refine ⟨fun _ => 0, ?_⟩
  intro v
  refine ⟨fun _ => 0, ?_⟩
  funext i
  exact Fin.elim0 i.2.2

theorem moreY (h : NatRealized a b c R 0 y 0) (he : y ≤ z) :
    NatRealized a b c R 0 z 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  exact realized_nat_split a b c 0 R 0 0 0 y k 0 h (emptyC ..)

/-- The pure square chart generates arbitrarily large cross rectangles. -/
theorem pure_repeat (hp : NatRealized a q q 0 0 D p) (t : ℕ) :
    NatRealized a (q*t) q 0 0 D (p*t) := by
  induction t with
  | zero => simpa only [Nat.mul_zero] using (realized_bc (emptyC a q 0 0 0 D))
  | succ t ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact realized_bc (realized_nat_split a q (q*t) q 0 0 0 0 (p*t) p D
      (realized_bc ih) (realized_bc hp))

/-- Extend a seed by k blocks of q third coordinates, using D pure
B-arms per block. The old owners supply the p*t pure C-arms. -/
theorem extendC (hp : NatRealized a q q 0 0 D p)
    (h : NatRealized a (q*t) c (p*t) 0 y 0) (k : ℕ) :
    NatRealized a (q*t) (c + q*k) (p*t) 0 (y + D*k) 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    exact realized_nat_split a (q*t) (c+q*k) q (p*t) 0 0 0 (y+D*k) D 0 ih
      (by simpa only [Nat.zero_add] using pure_repeat hp t)

/-- The count R is global, including the labels in other blocks. -/
def Block (a c q p R t : ℕ) : Prop :=
  NatRealized a (q*t) c (p*t) 0 (R-p*t) 0

theorem block_zero (a c q p R : ℕ) : Block a c q p R 0 := by
  unfold Block
  simp only [Nat.mul_zero]
  exact realized_bc (emptyC ..)

theorem block_add (h : Block a c q p R t) (g : Block a c q p R u)
    (hR : p*(t+u) ≤ R) : Block a c q p R (t+u) := by
  unfold Block at *
  rw [Nat.mul_add] at hR
  rw [Nat.mul_add,Nat.mul_add]
  apply realized_bc
  apply realized_nat_split a c (q*t) (q*u) (p*t) (p*u) 0 0 0 0 (R-(p*t+p*u))
  · rw [show R-(p*t+p*u)+p*u=R-p*t by omega]
    exact realized_bc h
  · rw [show R-(p*t+p*u)+p*t=R-p*u by omega]
    exact realized_bc g

theorem block_repeat (h : Block a c q p R t) (n : ℕ) (hR : p*(t*n) ≤ R) :
    Block a c q p R (t*n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact block_zero ..
  | succ n ih =>
    rw [Nat.mul_succ] at hR ⊢
    exact block_add (ih (by rw [Nat.mul_add] at hR; omega)) h hR

/-- Place the pure chart in direct sum along the first coordinate. -/
theorem pure_add {a' D' p' : ℕ} (h : NatRealized a q q 0 0 D p)
    (g : NatRealized a' q q 0 0 D' p') :
    NatRealized (a+a') q q 0 0 (D+D') (p+p') :=
  realized_ab (realized_bc (realized_nat_split q q a a' 0 0 D D' p p' 0
    (realized_bc (realized_ab h)) (realized_bc (realized_ab g))))

private theorem monoY (q : ℕ) : NatRealized 1 q q 0 0 q 0 := by
  have u : NatRealized 1 1 1 0 0 1 0 :=
    realized_bc (route_sound small_realized SplitRoute25.Route.arm)
  have unit : NatRealized 1 q 1 0 0 1 0 := by
    simpa using pure_repeat u q
  have K (n : ℕ) : NatRealized 1 q n 0 0 n 0 := by
    induction n with
    | zero => exact emptyC ..
    | succ n hn =>
      exact realized_nat_split 1 q n 1 0 0 0 0 n 1 0 hn unit
  exact K _

theorem pure_pad (h : NatRealized a q q 0 0 D p) (i j : ℕ) :
    NatRealized (a+i+j) q q 0 0 (D+q*i) (p+q*j) := by
  have g (i : ℕ) : NatRealized (a+i) q q 0 0 (D+q*i) p := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
      exact pure_add ih (monoY q)
  induction j with
  | zero => simpa using g i
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    have hh := pure_add ih (realized_bc (monoY q))
    exact hh

theorem pure_two (h : D+p=2*a) (hD : 3≤D) (hp : 3≤p) (ho : p%2=1) :
    NatRealized a 2 2 0 0 D p := by
  have h₀ : NatRealized 3 2 2 0 0 3 3 := realized_ab (realized_bc small_realized)
  have H := pure_pad h₀ ((D-3)/2) ((p-3)/2)
  rwa [show 3+(D-3)/2+(p-3)/2=a by omega,show 3+2*((D-3)/2)=D by omega,
    show 3+2*((p-3)/2)=p by omega] at H

theorem pure_three (h : D+p=3*a) (hD : 4≤D) (hp : 4≤p) (ho : p%3≠0) :
    NatRealized a 3 3 0 0 D p := by
  by_cases h₁ : p%3=1
  · have H := pure_pad (realized_bc Pure28.Leaf3.realized) ((D-5)/3) ((p-4)/3)
    rwa [show 3+(D-5)/3+(p-4)/3=a by omega,show 5+3*((D-5)/3)=D by omega,
      show 4+3*((p-4)/3)=p by omega] at H
  · have H := pure_pad Pure28.Leaf3.realized ((D-4)/3) ((p-5)/3)
    rwa [show 3+(D-4)/3+(p-5)/3=a by omega,show 4+3*((D-4)/3)=D by omega,
      show 5+3*((p-5)/3)=p by omega] at H

#print axioms moreY
#print axioms extendC
#print axioms block_add
#print axioms block_repeat
#print axioms pure_two
#print axioms pure_three
end RectangularH3.Wide29
