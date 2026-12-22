import Mathlib.Algebra.Order.Ring.Int

namespace RectangularH3.ThirdG9

/-- A label-selected path with exact effective rank bookkeeping. The
Bool records whether this original label sends its bidirectional star.
The numeric cost is the redistributed rank fee: each selected rank gain
is paid once by each later label in the same block. -/
inductive G8LabelRankRoute0027 : List Bool → ℕ → ℕ → Prop
  | nil (k) : G8LabelRankRoute0027 [] k 0
  | skip {tail k c} (h : G8LabelRankRoute0027 tail k c) :
      G8LabelRankRoute0027 (false::tail) k (c+(if k=0 then 0 else 1))
  | take0 {tail k c} (h : G8LabelRankRoute0027 tail k c) :
      G8LabelRankRoute0027 (true::tail) k (c+2*k)
  | take1 {tail k c} (h : G8LabelRankRoute0027 tail k c) :
      G8LabelRankRoute0027 (true::tail) (k+1) (c+(k+1)+tail.length)
  | take2 {tail k c} (h : G8LabelRankRoute0027 tail k c) :
      G8LabelRankRoute0027 (true::tail) (k+2) (c+1+2*tail.length)

/-- Backwards over the exact finite label sequence. The two higher
branches are included only when that much live rank is available. -/
def g8RankDP0027 : List Bool → ℕ → ℕ
  | [], _ => 0
  | false::tail, k => g8RankDP0027 tail k + if k=0 then 0 else 1
  | true::tail, 0 => g8RankDP0027 tail 0
  | true::tail, 1 => min (g8RankDP0027 tail 1+2) (g8RankDP0027 tail 0+1+tail.length)
  | true::tail, k+2 =>
      min (g8RankDP0027 tail (k+2)+2*(k+2))
        (min (g8RankDP0027 tail (k+1)+(k+2)+tail.length)
          (g8RankDP0027 tail k+1+2*tail.length))

/-- The DP is a lower bound for every legal chronological rank path;
it never assumes chosen columns are independent unless the physical
certificate actually gives the corresponding gain. -/
theorem g8_dp_le_each_label_path0027 {s k c} (h : G8LabelRankRoute0027 s k c) :
    g8RankDP0027 s k ≤ c := by
  induction h with
  | nil k => rfl
  | skip _ ih =>
    simp only [g8RankDP0027]
    omega
  | @take0 tail k c h ih =>
    cases k with
    | zero => simpa [g8RankDP0027] using ih
    | succ k =>
      cases k with
      | zero =>
        simpa only [g8RankDP0027] using
          (min_le_left _ _).trans (Nat.add_le_add_right ih 2)
      | succ k =>
        exact (min_le_left _ _).trans (Nat.add_le_add_right ih _)
  | @take1 tail k c h ih =>
    cases k with
    | zero =>
      exact (min_le_right _ _).trans (Nat.add_le_add_right (Nat.add_le_add_right ih 1) _)
    | succ k =>
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (Nat.add_le_add_right (Nat.add_le_add_right ih _) _))
  | @take2 tail k c h ih =>
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (Nat.add_le_add_right (Nat.add_le_add_right ih _) _))

/-- Exact attainment in the combinatorial relaxation. This does not
assert that the minimizing path is realized by a physical roster. -/
theorem g8_dp_attains_label_path0027 (s : List Bool) (k : ℕ) :
    G8LabelRankRoute0027 s k (g8RankDP0027 s k) := by
  induction s generalizing k with
  | nil => exact .nil k
  | cons a tail ih =>
    cases a with
    | false => exact .skip (ih k)
    | true =>
      cases k with
      | zero =>
        simpa only [g8RankDP0027,Nat.mul_zero,Nat.add_zero] using
          G8LabelRankRoute0027.take0 (ih 0)
      | succ k =>
        cases k with
        | zero =>
          simp only [g8RankDP0027]
          rcases le_total (g8RankDP0027 tail 1+2) (g8RankDP0027 tail 0+1+tail.length) with h|h
          · rw [min_eq_left h]; exact .take0 (ih 1)
          · rw [min_eq_right h]; exact .take1 (ih 0)
        | succ k =>
          simp only [g8RankDP0027]
          let a := g8RankDP0027 tail (k+2)+2*(k+2)
          let b := g8RankDP0027 tail (k+1)+(k+2)+tail.length
          let c := g8RankDP0027 tail k+1+2*tail.length
          change G8LabelRankRoute0027 (true::tail) (k+2) (min a (min b c))
          rcases le_total a (min b c) with h|h
          · rw [min_eq_left h]; exact .take0 (ih (k+2))
          · rw [min_eq_right h]
            rcases le_total b c with hh|hh
            · rw [min_eq_left hh]; exact .take1 (ih (k+1))
            · rw [min_eq_right hh]; exact .take2 (ih k)

#print axioms g8_dp_le_each_label_path0027
#print axioms g8_dp_attains_label_path0027
end RectangularH3.ThirdG9
