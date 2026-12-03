import Std

/-! Finite dyadic form of the terminal-witness product bound. A list entry
records the distinct exponent pair of one actual descendant leaf. -/
namespace Erdos1052.TerminalGrid

abbrev Pair := Nat × Nat

private def grid (n : Nat) : List Pair :=
  (List.range n).flatMap (fun h => (List.range n).map (fun w => (h,w)))

private theorem grid_length (n : Nat) : (grid n).length = n*n := by
  simp [grid, List.length_flatMap, List.map_const', List.sum_replicate_nat]

private theorem coords_lt {h w c n : Nat} (bound : 2^h * 5^w ≤ c+1)
    (small : c < 2^n-1) : h<n ∧ w<n := by
  have hm : 2^h ≤ 2^h * 5^w := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have wm : 5^w ≤ 2^h * 5^w := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have wp : 2^w ≤ 5^w := Nat.pow_le_pow_left (by decide) w
  exact ⟨(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega),
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)⟩

private def cheap (child : Pair → Nat) (cut : Nat) (l : List Pair) :=
  l.filter (fun a => decide (child a < cut))

theorem small_witness_count (l : List Pair) (child : Pair → Nat) (n : Nat)
    (distinct : l.Nodup) (bound : ∀ a ∈ l, 2^a.1 * 5^a.2 ≤ child a+1) :
    (cheap child (2^n-1) l).length ≤ n*n := by
  rw [← grid_length]
  apply (distinct.sublist (List.filter_sublist (p := fun a => decide (child a < 2^n-1)))).length_le_of_subset
  intro a ha
  obtain ⟨hal, hac⟩ := List.mem_filter.mp ha
  have hc := coords_lt (bound a hal) (of_decide_eq_true hac)
  exact List.mem_flatMap.mpr ⟨a.1,List.mem_range.mpr hc.1,
    List.mem_map.mpr ⟨a.2,List.mem_range.mpr hc.2, rfl⟩⟩

private theorem product_from_large (l : List Pair) (child : Pair → Nat) (cut : Nat)
    (pos : ∀ a ∈ l, 0 < child a) :
    cut^(l.length-(cheap child cut l).length) ≤ (l.map child).prod := by
  induction l with
  | nil => simp [cheap]
  | cons a l ih =>
    have ha := pos a (by simp)
    have ih' := ih (fun b hb => pos b (List.mem_cons_of_mem _ hb))
    by_cases h : child a < cut
    · simpa [cheap,List.filter_cons,h] using
        Nat.le_trans ih' (Nat.le_mul_of_pos_left _ ha)
    · have len : (cheap child cut l).length ≤ l.length := List.Sublist.length_le List.filter_sublist
      have step : l.length+1-(cheap child cut l).length =
          (l.length-(cheap child cut l).length)+1 := by omega
      have step' : l.length+1-(l.filter (fun a => decide (child a < cut))).length =
          (l.length-(l.filter (fun a => decide (child a < cut))).length)+1 := step
      simpa [cheap,List.filter_cons,h,step',Nat.pow_succ,Nat.mul_comm] using
        Nat.mul_le_mul (Nat.le_of_not_gt h) ih'

theorem terminal_witness_product (l : List Pair) (child : Pair → Nat) (n : Nat)
    (hn : 0 < n) (distinct : l.Nodup) (pos : ∀ a ∈ l, 0 < child a)
    (bound : ∀ a ∈ l, 2^a.1 * 5^a.2 ≤ child a+1) :
    (2^n-1)^(l.length-n*n) ≤ (l.map child).prod := by
  have two : (1:Nat) < 2^n := Nat.one_lt_pow (by omega) (by decide)
  have count := small_witness_count l child n distinct bound
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<2^n-1) (by omega :
    l.length-n*n ≤ l.length-(cheap child (2^n-1) l).length))
    (product_from_large l child (2^n-1) pos)

#print axioms terminal_witness_product

end Erdos1052.TerminalGrid
