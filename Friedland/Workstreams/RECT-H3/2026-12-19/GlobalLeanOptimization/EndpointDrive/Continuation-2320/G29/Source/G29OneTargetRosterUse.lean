import G29OneTargetAllocationFacts
import G29OneTargetNativeLabels

namespace RectangularH3.G29OneTarget

structure Reserved where
  donor : Nat
  localLabel : Nat
  coordinate : Nat
  cost : Nat
  deriving DecidableEq

/-- Actual roster read-back. Each reserve records an original donor and
local label, not only a summand in the capacity count. -/
def reserved (g : Nat) : List Reserved :=
  (List.range 25).flatMap fun i =>
    roster[i]!.toList.flatMap fun G =>
      if G.receiver = g then
        (List.range G.coords.size).map fun j =>
          ⟨i, G.start+j, G.coords[j]!, 1+d i⟩
      else []

def outsider (g : Nat) : List (Nat × Nat) :=
  ((List.range 25).filter fun i => i != g && next i != g).flatMap fun i =>
    (List.range (M i)).map fun j => (i,j)

def excluded (g : Nat) : List (Nat × Nat) :=
  (reserved g).map fun z => (z.donor,z.localLabel)

def available (g : Nat) : List (Nat × Nat) :=
  (outsider g).filter fun i => !(excluded g).contains i

def deficit (g v : Nat) : Nat :=
  K g - (((reserved g).filter fun z => z.coordinate == v).map Reserved.cost).sum

def missing (g : Nat) : List Nat :=
  (List.range (ell g)).flatMap fun v => List.replicate (deficit g v) v

def filler (g : Nat) : List (Nat × Nat × Nat) :=
  (missing g).zip (available g)

/-- If a coordinate consumes a filler, it is the corresponding actual
label from the unreserved outside list, with no new possible name. -/
theorem filler_uses_original (g v i j : Nat) (h : (v,i,j) ∈ filler g) :
    i < 25 ∧ i ≠ g ∧ next i ≠ g ∧ j < M i ∧ (i,j) ∉ excluded g := by
  have hw := (List.of_mem_zip h).2
  have hw' := List.mem_filter.mp hw
  have hx := List.mem_flatMap.mp hw'.1
  obtain ⟨a,ha,hh⟩ := hx
  obtain ⟨b,hb,hh'⟩ := List.mem_map.mp hh
  cases hh'
  have ha' := List.mem_filter.mp ha
  exact ⟨List.mem_range.mp ha'.1,
    by simpa only [bne_iff_ne] using (Bool.and_eq_true_iff.mp ha'.2).1,
    by simpa only [bne_iff_ne] using (Bool.and_eq_true_iff.mp ha'.2).2,
    List.mem_range.mp hb,
    by simpa using hw'.2⟩

def nativeCodes (b : List (Nat × Nat)) : List Nat :=
  b.map fun p => offset p.1 + p.2

def placementOK (g : Nat) : Bool :=
  decide ((missing g).length ≤ (available g).length) &&
  List.all (reserved g) (fun x => decide
    (x.donor < 25 ∧ x.donor ≠ g ∧ next x.donor ≠ g ∧ x.localLabel < M x.donor ∧
      x.coordinate < ell g)) &&
  unique (nativeCodes ((filler g).map Prod.snd)) &&
  unique (nativeCodes (excluded g))

#print axioms filler_uses_original
end RectangularH3.G29OneTarget
