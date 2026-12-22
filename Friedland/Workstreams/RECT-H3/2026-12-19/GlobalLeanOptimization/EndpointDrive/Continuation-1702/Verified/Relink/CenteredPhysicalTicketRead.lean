import CenteredTicketPrefix
import CenteredPrefixAudit
import Mathlib.Data.List.OfFn

namespace RectangularH3.Centered

def bandFlags (f : ℕ → Bool) (d n : ℕ) : List Bool :=
  (List.range n).map (fun j => decide (j<d) && f j)

private theorem clipped_flag_count (f : ℕ → Bool) (d i : ℕ) :
    (List.range i).countP (fun j => decide (j<d) && f j) =
    (List.range (min i d)).countP f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.countP_append,List.countP_singleton,ih]
    by_cases h : i<d
    · have h' : i+1≤d := by omega
      simp [h,Nat.min_eq_left h.le,Nat.min_eq_left h',List.range_succ,List.countP_append]
    · have h' : d≤i := Nat.le_of_not_gt h
      have h'' : d≤i+1 := by omega
      simp [h,Nat.min_eq_right h',Nat.min_eq_right h'']

private theorem take_map_local {α β : Type} (f : α → β) (xs : List α) (n : Nat) :
    (xs.map f).take n = (xs.take n).map f := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs => exact congrArg (List.cons (f x)) (ih xs)

theorem bandFlag_read (f : ℕ → Bool) (d n i : ℕ) (hi : i<n) :
    (ticketEach d false 0 0 (bandFlags f d n))[i]'(by
      simpa [ticketEach_length,bandFlags] using hi) =
      1 + ((List.range (min i d)).countP f + if f i then d-i else 0) := by
  have hb : i < (bandFlags f d n).length := by simpa [bandFlags] using hi
  rw [ticketEach_get d false (bandFlags f d n) 0 0 i hb]
  simp only [Bool.false_eq_true,if_false,Nat.zero_add]
  simp only [bandFlags, List.getElem_map, List.getElem_range]
  rw [take_map_local,List.take_range,Nat.min_eq_left hi.le,List.countP_map]
  change 1 + ((List.range i).countP (fun j => decide (j<d) && f j) +
    (if (decide (i<d) && f i) = true then d-i else 0)) = _
  rw [clipped_flag_count]
  by_cases h : i<d
  · simp [h]
  · simp [h,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]

def flagsSeenBy (paint : ℕ → ℕ) (base g : ℕ) (j : ℕ) : Bool :=
  paint (base+j) == g

/-- A physical label is the prefix read from its own mask. The two bands
are merely a compressed representation of the *same* paint function.
The proof handles clipping beyond the degree, including a short tail. -/
theorem raw_physical_ticket_list (paint : ℕ → ℕ) (k d q g : ℕ) (hd : d≤k) :
    (List.ofFn (fun v : Fin (k+q) => PrefixAudit.rawWeight paint k d g v.val)) =
    ticketEach d false 0 0 (bandFlags (flagsSeenBy paint 0 g) d k) ++
      ticketEach d false 0 0 (bandFlags (flagsSeenBy paint k g) d q) := by
  have hk : (ticketEach d false 0 0 (bandFlags (flagsSeenBy paint 0 g) d k)).length=k := by
    simp [ticketEach_length,bandFlags]
  have hq : (ticketEach d false 0 0 (bandFlags (flagsSeenBy paint k g) d q)).length=q := by
    simp [ticketEach_length,bandFlags]
  apply List.ext_getElem
  · simp [hk,hq]
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    rw [PrefixAudit.rawWeight_eq_prefixWeight _ _ _ _ _ hd]
    unfold PrefixAudit.prefixWeight
    by_cases h : i<k
    · rw [if_pos h,List.getElem_append_left (by simpa [hk] using h)]
      rw [bandFlag_read _ _ _ _ h]
      have hf : flagsSeenBy paint 0 g = (fun j => paint j == g) := by
        funext j
        simp only [flagsSeenBy, Nat.zero_add]
      simp only [hf, Nat.sub_zero, Nat.zero_add]
    · have h' : i-k<q := by
        have hi₀ : i<k+q := by simpa using hi
        omega
      rw [if_neg h,List.getElem_append_right (by simpa [hk] using Nat.le_of_not_gt h)]
      simp only [hk]
      rw [bandFlag_read _ _ _ _ h']
      have he : k+(i-k)=i := by omega
      simp only [flagsSeenBy, he]
      rfl

#print axioms raw_physical_ticket_list
end RectangularH3.Centered
