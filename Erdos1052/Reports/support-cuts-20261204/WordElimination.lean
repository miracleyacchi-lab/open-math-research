import Std

namespace Erdos1052.WordElimination

/-- Decorations are read from the top of a path towards its endpoint. -/
inductive Frame where
  | fixed (extra : Nat) (offset : Int) -- positive fixed multiplier extra+1
  | word
  deriving DecidableEq

def act (frames : List Frame) (m u base : Int) : Int :=
  match frames with
  | [] => base
  | .word :: ss => m * act ss m u base - u
  | .fixed d c :: ss => ((d:Int)+1) * act ss m u base - c

def interceptCoefficient (frames : List Frame) (m : Int) : Int :=
  match frames with
  | [] => 0
  | .word :: ss => m*interceptCoefficient ss m + 1
  | .fixed d _ :: ss => ((d:Int)+1) * interceptCoefficient ss m

theorem affine_in_word (frames : List Frame) (m u base : Int) :
    act frames m u base = act frames m 0 base - interceptCoefficient frames m*u := by
  induction frames with
  | nil => simp [act, interceptCoefficient]
  | cons f ss ih =>
    cases f <;> simp only [act, interceptCoefficient]
    all_goals rw [ih]
    all_goals grind

theorem positive_at_zero (frames : List Frame) (appears : Frame.word ∈ frames) :
    0 < interceptCoefficient frames 0 := by
  induction frames with
  | nil => simp at appears
  | cons f ss ih =>
    cases f with
    | word => simp [interceptCoefficient]
    | fixed d c =>
      simp at appears
      have positive : 0< (d:Int)+1 := by omega
      exact Int.mul_pos positive (ih appears)

/-- Coefficients can already include evaluation of the other variable. -/
def horner (x : Int) : List Int → Int
  | [] => 0
  | a::rest => a+x*horner x rest

theorem axis_divisibility (x : Int) (coefficients : List Int)
    (vanishes : horner x coefficients=0) : x ∣ horner 0 coefficients := by
  cases coefficients with
  | nil => simp [horner]
  | cons a ss =>
    simp only [horner] at vanishes ⊢
    simp only [Int.zero_mul,Int.add_zero]
    refine ⟨-horner x ss, ?_⟩
    rw [Int.mul_neg]
    omega

/-- A common maximum satisfying the two logarithmic bounds can be compared
to a square after using log(2+m) ≤ 2 sqrt(m). -/
theorem effective_max {m c : Nat} (pos : 0<m)
    (sq : m*m ≤ (4*c*c)*m) : m ≤ 4*c*c :=
  Nat.le_of_mul_le_mul_right sq pos

#print axioms affine_in_word
#print axioms positive_at_zero
#print axioms axis_divisibility
#print axioms effective_max
end Erdos1052.WordElimination
