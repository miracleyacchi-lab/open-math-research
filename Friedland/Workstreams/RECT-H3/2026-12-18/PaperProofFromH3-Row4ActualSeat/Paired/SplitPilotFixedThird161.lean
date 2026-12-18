import SplitPilotTicket160
import SplitFixedSeats160
import SplitCyclicSeats159
import Mathlib.Logic.Equiv.Fin.Rotate

namespace RectangularH3.SmallWide.Split160.Pilot09
open RectangularH3.Packet RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 Matrix MvPolynomial
noncomputable section

/-- All thirteen core combinations share the genuine evaluation mark
with the ordinary receipt and earlier-tail product. The twelve ordinary
completions have twelve distinct physical third marks. -/
inductive Slot09Ticket where
  | eval
  | earlier
  | combination (j : Fin 13)
  | completion (j : Fin 12)

def physicalOccupancy : Slot09Ticket → Option (Fin 12)
  | .completion j => some j
  | _ => none

def receiptCompletionOwner (j : Fin 12) : (Σ i, Fin (m i)) :=
  if h : j.val<11 then ⟨3,⟨29+j.val, by change 29+j.val<40; omega⟩⟩
  else ⟨4,⟨0,by decide⟩⟩

def receiptOwner : Option (Fin 12) → (Σ i, Fin (m i))
  | none => ⟨donor,evalLabel⟩
  | some j => receiptCompletionOwner j

theorem receipt_completion_exact (j : Fin 12) :
    roster (receiptOwner (some j))=completion j := by
  change roster (receiptCompletionOwner j)=completion j
  by_cases h : j.val<11
  · unfold receiptCompletionOwner
    rw [dif_pos h]
    apply Fin.ext
    rw [roster_number]
    change 118+(29+j.val)=147+j.val
    omega
  · unfold receiptCompletionOwner
    rw [dif_neg h]
    apply Fin.ext
    rw [roster_number]
    change 158=147+j.val
    have := j.isLt
    omega

theorem receipt_eval_exact : (roster (receiptOwner none)).val=529 :=
  literal_physical_labels.1

def thirdNext : Equiv.Perm (Fin 15) := finRotate 15

theorem thirdNext_nofix (g : Fin 15) : thirdNext g≠g := by
  fin_cases g <;> decide +kernel

def thirdHead : Fin 79 ↪ Fin 593 :=
  ⟨cyclicThirdLabel97 roster thirdNext 0,
    cyclic_third_labels_inj97 roster thirdNext thirdNext_nofix 0⟩

def receiptOutside : Option (Fin 12) ↪ Fin 593 where
  toFun t := roster (receiptOwner t)
  inj' := by
    intro x y e
    have hh := congrArg Fin.val e
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j =>
        change (roster (receiptOwner none)).val=(roster (receiptOwner (some j))).val at hh
        rw [receipt_eval_exact, receipt_completion_exact] at hh
        change 529=147+j.val at hh
        have := j.isLt
        omega
    | some i =>
      cases y with
      | none =>
        change (roster (receiptOwner (some i))).val=(roster (receiptOwner none)).val at hh
        rw [receipt_completion_exact, receipt_eval_exact] at hh
        change 147+i.val=529 at hh
        have := i.isLt
        omega
      | some j =>
        change (roster (receiptOwner (some i))).val=(roster (receiptOwner (some j))).val at hh
        rw [receipt_completion_exact,receipt_completion_exact] at hh
        change 147+i.val=147+j.val at hh
        exact congrArg some (Fin.ext (by omega))

theorem receipt_owner_exterior (t : Option (Fin 12)) :
    (receiptOwner t).1≠0 ∧ (receiptOwner t).1≠thirdNext.symm 0 := by
  cases t with
  | none =>
    change (13:Fin 15)≠0 ∧ (13:Fin 15)≠thirdNext.symm 0
    decide +kernel
  | some j =>
    change (receiptCompletionOwner j).1≠0 ∧ (receiptCompletionOwner j).1≠thirdNext.symm 0
    by_cases h : j.val<11
    · unfold receiptCompletionOwner
      rw [dif_pos h]
      change (3:Fin 15)≠0 ∧ (3:Fin 15)≠thirdNext.symm 0
      decide +kernel
    · unfold receiptCompletionOwner
      rw [dif_neg h]
      change (4:Fin 15)≠0 ∧ (4:Fin 15)≠thirdNext.symm 0
      decide +kernel

theorem receipt_disjoint_from_third_head (i : Fin 79) (t : Option (Fin 12)) :
    thirdHead i≠receiptOutside t := by
  intro h
  change cyclicThirdLabel97 roster thirdNext 0 i=roster (receiptOwner t) at h
  have he := receipt_owner_exterior t
  unfold cyclicThirdLabel97 at h
  cases hi : (finSumFinEquiv (m:=m (0:Fin 15)) (n:=m (thirdNext.symm 0))).symm i with
  | inl j =>
    rw [hi] at h
    change roster ⟨0,j⟩=roster (receiptOwner t) at h
    exact he.1 ((congrArg Sigma.fst (roster.injective h)).symm)
  | inr j =>
    rw [hi] at h
    change roster ⟨thirdNext.symm 0,j⟩=roster (receiptOwner t) at h
    exact he.2 ((congrArg Sigma.fst (roster.injective h)).symm)

def slot09ThirdRow (t : Slot09Ticket) (j : Fin 118) :
    MvPolynomial (RawVar 593 118) ℂ :=
  RectangularH3.SmallWide.Split159.rawPoly (receiptOutside (physicalOccupancy t)) j

theorem slot09_third_raw_mark (t : Slot09Ticket) :
    (receiptOutside (physicalOccupancy t)).val =
      match t with
      | .completion j => 147+j.val
      | _ => 529 := by
  cases t with
  | eval | earlier | combination => exact receipt_eval_exact
  | completion j =>
    change (roster (receiptOwner (some j))).val=147+j.val
    rw [receipt_completion_exact]
    rfl

/-- A single actual raw third tuple realizes precisely the thirteen
physical occupancy marks of this nested seat; all 27 literal row factors
therefore read seat 9. The same fraction-free polynomial pivot has
determinant one. No reading back a 593-character assignment is needed.
This is deliberately local; other seats do not obtain assigned values. -/
theorem literal_slot09_fixed_third
    (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      (pivotBlock E ((markRows (b:=118) thirdHead).map (eval p))).det=1 ∧
      ∀ t, vecMul (fun j => eval p (slot09ThirdRow t j))
        ((polyHead E (markRows thirdHead)).map (eval p))=axis (⟨9,by decide⟩ : Fin 39) := by
  obtain ⟨p,hp,hp'⟩ := specialize_fixed_seats (d:=79) (c:=118) (r:=593) E thirdHead receiptOutside
    receipt_disjoint_from_third_head (fun _ => (⟨9,by decide⟩ : Fin 39))
  refine ⟨p,hp,fun t => ?_⟩
  simpa only [slot09ThirdRow,RectangularH3.SmallWide.Split159.rawPoly,eval_X] using
    hp' (physicalOccupancy t)

#print axioms receipt_disjoint_from_third_head
#print axioms slot09_third_raw_mark
#print axioms literal_slot09_fixed_third
end
end RectangularH3.SmallWide.Split160.Pilot09

