import ManyReserve
import A4ManyTransfer
open RectangularH3.OneSided.Many.Offset (reserve reserve_group reserve_no_recv reserve_no_donor prev)

/-! Two tail coordinates share a single active label per slot.
The active label is not one of the core receiver or donor rows and
therefore does not change the core Cauchy tests. -/
namespace RectangularH3.OneSided.Many.Unary
noncomputable section
variable {m n : ℕ} [NeZero m] (h : m ≤ 2*n) (k : Bucket m)

abbrev Wide (m n : ℕ) := Lot m n ⊕ Unit
def wideGroup : Wide m n → Fin m := Sum.elim group (fun _ => 0)
def owner : Bucket m → Wide m n
  | .inl _ => .inr ()
  | .inr j => .inl (reserve h j)

def assignment : Labels (Wide m n) m → Bucket m :=
  Sum.elim (Sum.elim Prod.fst (fun _ => .inl 0)) (fun j => .inr ((prev m).symm j))
def extra : Bucket m → Option (Wide m n)
  | .inl _ => some (.inr ())
  | .inr _ => none

def extY (j : Wide m n) : Wide m n → ℂ :=
  Sum.elim (fun p => j.elim (fun i => locY h k i p) (fun _ => 0))
    (fun _ => if j = owner h k then 1 else 0)
def extParam : SharedVar (Wide m n) → ℂ :=
  Sum.elim (fun jp => extY h k jp.1 jp.2)
    (fun i => i.elim 0 (fun j => j.elim (fun a => locV h k (some a)) (fun _ => 0)))

def keep : Option (Lot m n) → Option (Wide m n) := Option.map Sum.inl

omit [NeZero m] in
theorem keep_inj : Function.Injective (keep (m:=m) (n:=n)) := by
  intro i j e
  cases i <;> cases j <;> simp [keep] at *; assumption

theorem dep_mark (j : Fin m) :
    assignment (pick (wideGroup (owner h (.inr j))) (extra (n:=n) (.inr j))) = .inr j := by
  simp [assignment,owner,wideGroup,extra,pick,reserve_group]

theorem recv_off (i : Fin n) : Sum.inl (k,i) ≠ owner h k := by
  cases k with
  | inl _ => simp [owner]
  | inr j => exact fun e => reserve_no_recv h j i (Sum.inl.inj e.symm)

theorem donor_off (r : Fin m × Fin n) : Sum.inl (donor h k r) ≠ owner h k := by
  cases k with
  | inl _ => simp [owner]
  | inr j => exact fun e => reserve_no_donor h j r (Sum.inl.inj e.symm)

theorem core_first (d : Fin m) (i : Lot m n) (hi : Sum.inl i ≠ owner h k)
    (f : Wide m n → ℂ) :
    markFirst (mask wideGroup d (extParam h k)) (some (.inl i)) f =
    markFirst (mask group d (locParam h k)) (some i) (f ∘ Sum.inl) := by
  unfold markFirst
  rw [mask_some,mask_some]
  by_cases hh : group i=d <;>
    simp [wideGroup,hh,sharedDot,sharedY,extParam,extY,hi,locParam,Fintype.sum_sum_type]

theorem core_second (d : Fin m) (i : Lot m n) (hi : Sum.inl i ≠ owner h k)
    (f lam : Wide m n → ℂ) :
    markSecond (mask wideGroup d (extParam h k)) lam (some (.inl i)) f =
    markSecond (mask group d (locParam h k)) (lam ∘ Sum.inl) (some i) (f ∘ Sum.inl) := by
  unfold markSecond
  rw [mask_some,mask_some]
  by_cases hh : group i=d <;>
    simp [wideGroup,hh,sharedDot,sharedY,extParam,extY,hi,locParam,Fintype.sum_sum_type]

#print axioms dep_mark
#print axioms donor_off
#print axioms core_first
#print axioms core_second
end
end RectangularH3.OneSided.Many.Unary
