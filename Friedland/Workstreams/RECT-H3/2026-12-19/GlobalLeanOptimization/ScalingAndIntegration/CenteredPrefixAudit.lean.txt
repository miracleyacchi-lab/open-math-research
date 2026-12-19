import CenteredCacheAudit
namespace RectangularH3.Centered.PrefixAudit

def pick (k v j : Nat) : Nat :=
  if v < k then (if j < v then j else j+1)
  else (if j < v-k then k+j else j-(v-k))

def color (paint : Nat → Nat) (k v j : Nat) : Nat :=
  let z := pick k v j
  if v < k then paint (min v z) else if z < k then paint v else paint z

def rawWeight (paint : Nat → Nat) (k d g v : Nat) : Nat :=
  1 + ((List.range d).filter fun j => color paint k v j == g).length

def prefixWeight (paint : Nat → Nat) (k d g v : Nat) : Nat :=
  let b := if v < k then 0 else k
  let t := v-b
  1 + ((List.range (min t d)).countP (fun j => paint (b+j) == g) +
    (if paint v == g then d-t else 0))

set_option linter.unnecessarySeqFocus false in
private theorem clipped_prefix (p : Nat → Bool) (flag : Bool) (d t : Nat) :
    (List.range d).countP (fun j => if j < t then p j else flag) =
       (List.range (min t d)).countP p + (if flag then d-t else 0) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, ih]
    by_cases h : d < t
    · have he : d+1 ≤ t := by omega
      simp [h, Nat.min_eq_right h.le, Nat.min_eq_right he, Nat.sub_eq_zero_of_le he,
        Nat.sub_eq_zero_of_le h.le, List.range_succ, List.countP_append]
    · have he : t ≤ d := by omega
      simp only [if_neg h, Nat.min_eq_left he, Nat.min_eq_left (show t ≤ d+1 by omega)]
      cases flag <;> simp <;> omega

theorem rawWeight_eq_prefixWeight (paint : Nat → Nat) (k d g v : Nat) (hd : d ≤ k) :
    rawWeight paint k d g v = prefixWeight paint k d g v := by
  unfold rawWeight prefixWeight
  simp only [← List.countP_eq_length_filter]
  apply congrArg (1 + ·)
  by_cases hv : v < k
  · simp only [if_pos hv, Nat.sub_zero, Nat.zero_add]
    rw [← clipped_prefix]
    apply List.countP_congr
    intro j _
    by_cases hj : j < v
    · simp [color, pick, hv, hj, Nat.min_eq_right hj.le]
    · have hh : v ≤ j+1 := by omega
      simp [color, pick, hv, hj, Nat.min_eq_left hh]
  · simp only [if_neg hv]
    rw [← clipped_prefix]
    apply List.countP_congr
    intro j hj'
    have hjd := List.mem_range.mp hj'
    by_cases hj : j < v-k
    · have hh : ¬ k+j < k := by omega
      simp [color, pick, hv, hj, hh]
    · have hh : j-(v-k) < k := by omega
      simp [color, pick, hv, hj, hh]

#print axioms rawWeight_eq_prefixWeight
end RectangularH3.Centered.PrefixAudit
