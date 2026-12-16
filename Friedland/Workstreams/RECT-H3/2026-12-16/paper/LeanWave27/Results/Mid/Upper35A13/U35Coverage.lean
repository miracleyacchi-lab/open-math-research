import SplitBatch27

/-! Upper35. Only rank-plateau endpoints need a split certificate.
The opaque geometric theorem is separate from this enumeration. -/
namespace RectangularH3.SplitBatch27.Upper35
open Packet.Atlas

def simple (a b c : Nat) : Bool :=
  let r := rank a b c
  Nat.ble (b*c) (r + (r/a)*(b+c-2)) ||
  Nat.ble (a*c) (r + (r/b)*(a+c-2)) ||
  Nat.ble (a*b) (r + min (a/2) (min (b/2) (r/c)) * (a+b-2)) ||
  (c%2 == 0 && Nat.ble 3 (min a (r/(c/2))) &&
    Nat.ble (2*(a*b)) (2*r+min a (r/(c/2))*(a+b-2)))

def endFor (a b d : Nat) : Nat :=
  min ((a-1)*(b-1)-1) ((a*b-d)*(a+b-2)/d)

def need (a b d : Nat) : Option Nat :=
  let c := endFor a b d
  if Nat.blt (3*b) d && Nat.ble (2*(a+b-2)) (c+5) &&
       rank a b c == a*b-d && !simple a b c
  then some (a + 32*b + 4096*c) else none

def row (a b : Nat) : List Nat :=
  (List.range (a*b)).filterMap (need a b)

def required (a : Nat) : List Nat :=
  ((List.range 30).flatMap (fun i => row a (i+35))).reverse

def unpaid (a : Nat) (extra : List Nat) : List Nat :=
  (required a).filter (fun z => !extra.contains z)

theorem member {a b d c : Nat} (hb : 35≤b) (hb' : b≤64)
    (hd : 3*b<d) (hd' : d<a*b) (hc : 2*(a+b-2)≤c+5) (ht : c=endFor a b d)
    (hr : rank a b c=a*b-d) (hs : simple a b c=false) :
    a+32*b+4096*c ∈ required a := by
  apply List.mem_reverse.mpr
  apply List.mem_flatMap.mpr
  refine ⟨b-35,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hb]
  apply List.mem_filterMap.mpr
  refine ⟨d,List.mem_range.mpr hd',?_⟩
  simp [need,← ht,hr,hs,hd,hc]

theorem append_batch {xs ys : List Nat} (h : Batch xs) (k : Batch ys) :
    Batch (xs ++ ys) := by
  induction h with
  | empty => exact k
  | cons z tail hp _ ih => exact Batch.cons z (tail ++ ys) hp ih

theorem all_required {a : Nat} {xs extra : List Nat} (h : Batch xs) (k : Batch extra)
    (he : (unpaid a extra == xs) = true) {z : Nat} (hz : z ∈ required a) : Routed z := by
  by_cases hh : z ∈ extra
  · exact k.one hh
  apply h.one
  rw [← beq_iff_eq.mp he]
  exact List.mem_filter.mpr ⟨hz, by simp [hh]⟩

#print axioms member
#print axioms append_batch
#print axioms all_required
end RectangularH3.SplitBatch27.Upper35
