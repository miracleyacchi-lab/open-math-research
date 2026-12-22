import CenteredFlatten133
import Mathlib.Algebra.BigOperators.Fin

/-! Scalar receipts are checked by a one-pass histogram of original
label effects per receiver, instead of refiltering every donor for
every possible slot. This theorem checks the implementation of that
histogram; the external mask generator is not part of the proof. -/
namespace RectangularH3.Centered.Bank.SlotMap
open Packet
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}

def impact (V : SlotMap B) (j : Fin B.depth) (v : Fin (C.roster.n (B.idx j.succ))) :
    Option ℕ × ℕ :=
  ((V.slot j v).map Fin.val,(V.labelRows j v).length)

def effects (V : SlotMap B) : List (Option ℕ × ℕ) :=
  (List.finRange B.depth).flatMap (fun j =>
    (List.finRange (C.roster.n (B.idx j.succ))).map (V.impact j))

def credit (p : Option ℕ × ℕ) (k : ℕ) : ℕ := if p.1 = some k then p.2 else 0

def tally (e : ℕ) : List (Option ℕ × ℕ) → Array Nat
  | [] => Array.replicate e 0
  | (none,_)::ys => tally e ys
  | (some z,w)::ys => (tally e ys).modify z (fun n => w+n)

theorem tally_size (e : ℕ) (xs : List (Option ℕ × ℕ)) : (tally e xs).size = e := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rcases x with ⟨x,w⟩
    cases x <;> simp [tally,ih]

theorem tally_eval (e : ℕ) (xs : List (Option ℕ × ℕ)) (k : Fin e) :
    (tally e xs)[k.val]'(by rw [tally_size]; exact k.isLt) =
      (xs.map (fun p => credit p k.val)).sum := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rcases x with ⟨x,w⟩
    rcases x with _ | z
    · simpa [tally,credit] using ih
    change ((tally e xs).modify z (w+·))[k.val]'(by rw [Array.size_modify,tally_size]; exact k.isLt) = _
    rw [Array.getElem_modify]
    split
    · rename_i eq
      simpa [credit,eq] using congrArg (fun n => w+n) ih
    · rename_i ne
      simpa [credit,ne] using ih

theorem filter_length {α β : Type*} (L : List α) (f : α → List β) (q : α → Bool) :
    ((L.filter q).flatMap f).length =
      (L.map (fun i => if q i then (f i).length else 0)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : q x = true
    · simp [h,ih]
    simp [h,ih]

theorem local_load (V : SlotMap B) (j : Fin B.depth) (k : Fin B.e) :
    (V.instructions j k).length =
      ((List.finRange (C.roster.n (B.idx j.succ))).map
        (fun v => credit (V.impact j v) k.val)).sum := by
  change (((List.finRange _).filter _).flatMap (V.labelRows j)).length = _
  rw [filter_length]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  have hv : (V.slot j v).map Fin.val = some k.val ↔ V.slot j v = some k := by
    cases e : V.slot j v with
    | none => simp
    | some p => simp [Fin.ext_iff]
  simp [impact,credit,hv]

theorem fold_slot {α : Type*} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map (fun x => (f x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ih]

theorem slot_tally (V : SlotMap B) (k : Fin B.e) :
    (∑ j, (V.instructions j k).length) =
      (tally B.e V.effects)[k.val]'(by rw [tally_size]; exact k.isLt) := by
  rw [tally_eval,effects,List.map_flatMap,fold_slot]
  classical
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.map_map]
  exact V.local_load j k

def receipt (V : SlotMap B) : Bool :=
  (tally B.e V.effects).all (fun n => n == B.k)

theorem from_receipt (V : SlotMap B) (test : V.receipt = true) : B.Valid V.instructions := by
  apply V.valid
  intro k
  rw [V.slot_tally]
  exact beq_iff_eq.mp ((Array.all_eq_true.mp test) _ (by rw [tally_size]; exact k.isLt))

#print axioms from_receipt
end
end RectangularH3.Centered.Bank.SlotMap
