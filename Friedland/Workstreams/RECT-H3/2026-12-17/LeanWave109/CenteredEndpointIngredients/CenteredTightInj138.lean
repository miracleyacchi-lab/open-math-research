import CenteredFlatten133
import CenteredTightData135

namespace RectangularH3.Centered.Tight
open Packet Bank

def opening (j : Fin 23) : Bool := decide (j.val < 2)

def raw (g : A) (j : Fin (bank g).depth) (i : Fin (round.roster.n ((bank g).idx j.succ))) : Nat :=
  seat g (block ((bank g).idx j.succ) i)

def stamps (g : A) (j : Fin (bank g).depth) : List ℕ :=
  List.ofFn (raw g j)

def z0 (g : A) : Fin (bank g).depth := ⟨0,by change 0 < 23; decide⟩
def z1 (g : A) : Fin (bank g).depth := ⟨1,by change 1 < 23; decide⟩

def first_test (g : A) : Bool := decide ((stamps g (z0 g)).Nodup ∧ (stamps g (z1 g)).Nodup)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem first_receipt : ∀ g : A, first_test g = true := by decide +kernel

theorem injective_first (g : A) (j : Fin (bank g).depth) (h : opening j = true) :
    Function.Injective (raw g j) := by
  have he : j.val < 2 := of_decide_eq_true h
  have hn := of_decide_eq_true (first_receipt g)
  have hD : (stamps g j).Nodup := by
    have hh : j = z0 g ∨ j = z1 g := by
      by_cases h0 : j.val=0
      · exact .inl (Fin.ext h0)
      exact .inr (Fin.ext (by change j.val=1; omega))
    rcases hh with h0 | h1
    · rw [h0]; exact hn.1
    rw [h1]; exact hn.2
  exact List.nodup_ofFn.mp hD

def slot (g : A) (j : Fin (bank g).depth) (i : Fin (round.roster.n ((bank g).idx j.succ))) :
    Option (Fin (bank g).e) :=
  if h : raw g j i ≠ 0 ∧ raw g j i ≤ (bank g).e then some ⟨raw g j i-1, by omega⟩ else none

theorem slot_pos (g : A) (j : Fin (bank g).depth) (i : Fin (round.roster.n ((bank g).idx j.succ)))
    (k : Fin (bank g).e) (h : slot g j i = some k) : raw g j i = k.val+1 := by
  unfold slot at h
  split at h
  · have he := congrArg Fin.val (Option.some.inj h)
    dsimp only at he
    omega
  · contradiction

def book (g : A) : SlotMap (bank g) :=
  ⟨slot g,opening, (fun j h _ _ _ hu hv => injective_first g j h
    ((slot_pos _ _ _ _ hu).trans (slot_pos _ _ _ _ hv).symm))⟩

#print axioms first_receipt

end RectangularH3.Centered.Tight
