import ManyTailExact

namespace RectangularH3.OneSided.Many.TailPlus
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

abbrev Tail (T : Type*) := Fin 2 ⊕ T
abbrev Wide (m n : ℕ) (T : Type*) := Lot m n ⊕ Tail T

variable {m n : ℕ} [NeZero m] {T : Type*} [Fintype T] [DecidableEq T]
  {h : m ≤ 2*n} {k : Bucket m} {g : Wide m n T → Fin m}
  {mark : Labels (Wide m n T) m → Bucket m}

structure Route (h : m ≤ 2*n) (k : Bucket m) (g : Wide m n T → Fin m)
    (mark : Labels (Wide m n T) m → Bucket m) where
  owner : Wide m n T
  extra : Option (Wide m n T)
  extraKind : extra = some owner ∨ extra = none
  extraPair : mark (pick (g owner) extra) = k
  recvSafe : ∀ i : Fin n, (Sum.inl (k,i) : Wide m n T) ≠ owner
  donorSafe : ∀ r : Fin m × Fin n, (Sum.inl (donor h k r) : Wide m n T) ≠ owner
  send : T ↪ Tail T
  color : T ↪ Fin m
  colors : ∀ t, g (.inr (send t)) = color t
  extraMarked : ∀ t, mark (pick (color t) extra) = k
  ownerSafe : ∀ t, (Sum.inr (send t) : Wide m n T) ≠ owner

variable (C : Route h k g mark)

def extendY (j p : Wide m n T) : ℂ :=
  p.elim (fun p => j.elim (fun j => locY h k j p) (fun _ => 0))
    (fun q => q.elim (fun _ => if j=C.owner then 1 else 0)
        (fun t => if j=.inr (C.send t) then 1 else 0))

open Classical in
def extendV (j : Option (Wide m n T)) : ℂ :=
  j.elim 0 (fun j =>
    j.elim (fun p => locV h k (some p)) (fun q => if q ∈ Set.range C.send then 1 else 0))

def param : SharedVar (Wide m n T) → ℂ :=
  Sum.elim (fun j => extendY C j.1 j.2) (extendV C)

theorem donorY (r : Fin m × Fin n) :
    extendY C (.inl (donor h k r)) = pAxis (.inl (.inr r.1,r.2)) := by
  funext q
  cases q with
  | inl q => simpa [extendY,pAxis] using congrFun (loc_donor h k r.1 r.2) q
  | inr q => cases q <;> simp [extendY,pAxis,C.donorSafe]

theorem sendY (t : T) : extendY C (.inr (C.send t)) = pAxis (.inr (.inr t)) := by
  funext q
  cases q with
  | inl q => simp [extendY,pAxis]
  | inr q =>
    cases q with
    | inl q => simp [extendY,pAxis,C.ownerSafe]
    | inr v => simp [extendY,pAxis,C.send.injective.eq_iff,eq_comm]

theorem recvY (i : Fin n) :
    extendY C (.inl (k,i)) = pAxis (.inl (.inl 0,i)) + pAxis (.inl (.inl 1,i)) := by
  funext q
  cases q with
  | inl q => simpa [extendY,pAxis] using congrFun (loc_recv h k i) q
  | inr q => cases q <;> simp [extendY,pAxis,C.recvSafe]

theorem ownerV : extendV C (some C.owner) = 0 := by
  cases he : C.owner with
  | inl j =>
    have hn : j ∉ Set.range (donor h k) := by
      rintro ⟨r,rfl⟩
      exact C.donorSafe r he.symm
    exact if_neg hn
  | inr j =>
    have hn : j ∉ Set.range C.send := by
      rintro ⟨t,rfl⟩
      exact C.ownerSafe t he.symm
    exact if_neg hn

theorem extraV : extendV C C.extra = 0 := by
  rcases C.extraKind with he|he
  · rw [he,ownerV]
  · rw [he]; rfl

@[simp] theorem voice (d : Fin m) (j : Option (Wide m n T)) :
    sharedV (mask g d (param C)) j = extendV C j := rfl

@[simp] theorem comment (j p : Wide m n T) :
    sharedY (param C) j p = extendY C j p := rfl

theorem sendV (t : T) : extendV C (some (.inr (C.send t))) = 1 :=
  if_pos ⟨t,rfl⟩

theorem oldDonorV (r : Fin m × Fin n) :
    extendV C (some (.inl (donor h k r))) = 1 :=
  donor_one h k r

theorem oldRecvV (i : Fin n) :
    extendV C (some (.inl (k,i))) = 0 :=
  recv_zero h k i

theorem rowY (d : Fin m) (j : Wide m n T) :
    sharedRel (mask g d (param C)) (some j) =
    if g j=d then extendY C j else 0 := by
  rw [mask_some]
  rfl

theorem dot_axis (f : Wide m n T → ℂ) (j : Wide m n T) :
    sharedDot (pAxis j) f = f j := by
  simp [sharedDot,pAxis,ite_mul]

#print axioms donorY
#print axioms sendY
#print axioms recvY
#print axioms extraV
end
end RectangularH3.OneSided.Many.TailPlus
