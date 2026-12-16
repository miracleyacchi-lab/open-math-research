import TailPlusData

namespace RectangularH3.OneSided.Many.TailFlex
open scoped BigOperators
open TailPlus (Tail Wide)
noncomputable section
set_option linter.unusedSectionVars false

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
  send : T ↪ Wide m n T
  color : T ↪ Fin m
  colors : ∀ t, g (send t) = color t
  extraMarked : ∀ t, mark (pick (color t) extra) = k
  ownerSafe : ∀ t, send t ≠ owner
  sendRecv : ∀ t (i : Fin n), send t ≠ .inl (k,i)
  sendDonor : ∀ t r, send t ≠ .inl (donor h k r)

variable (C : Route h k g mark)

def coreDonor (_C : Route h k g mark) (r : Fin m × Fin n) : Wide m n T := .inl (donor h k r)

def rows : ((Fin m × Fin n) ⊕ T) ↪ Wide m n T where
  toFun := Sum.elim (coreDonor C) C.send
  inj' := by
    intro x y e
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (donor_injective h k (Sum.inl.inj e))
      | inr y => exact (C.sendDonor y x e.symm).elim
    | inr x =>
      cases y with
      | inl y => exact (C.sendDonor x y e).elim
      | inr y => exact congrArg Sum.inr (C.send.injective e)

def extendY (j p : Wide m n T) : ℂ :=
  p.elim (fun p => j.elim (fun j => locY h k j p) (fun _ => 0))
    (fun q => q.elim (fun _ => if j=C.owner then 1 else 0)
        (fun t => if j=C.send t then 1 else 0))

open Classical in
def extendV (j : Option (Wide m n T)) : ℂ :=
  j.elim 0 (fun p => if p ∈ Set.range (rows C) then 1 else 0)

def param : SharedVar (Wide m n T) → ℂ :=
  Sum.elim (fun j => extendY C j.1 j.2) (extendV C)

theorem donorY (r : Fin m × Fin n) :
    extendY C (coreDonor C r) = pAxis (.inl (.inr r.1,r.2)) := by
  funext q
  cases q with
  | inl q => simpa [coreDonor,extendY,pAxis] using congrFun (loc_donor h k r.1 r.2) q
  | inr q =>
    cases q with
    | inl q => simp [coreDonor,extendY,pAxis,C.donorSafe]
    | inr q => simp [coreDonor,extendY,pAxis,Ne.symm (C.sendDonor _ _)]

theorem sendY (t : T) : extendY C (C.send t) = pAxis (.inr (.inr t)) := by
  funext q
  cases q with
  | inl q =>
    cases he : C.send t with
    | inl z =>
      obtain ⟨a,i⟩ := q
      cases a with
      | inl a =>
        have hn := C.sendRecv t i
        rw [he] at hn
        simp only [ne_eq,Sum.inl.injEq] at hn
        simp [extendY,pAxis,locY,hn]
      | inr d =>
        have hn := C.sendDonor t (d,i)
        rw [he] at hn
        simp only [ne_eq,Sum.inl.injEq] at hn
        simp [extendY,pAxis,locY,hn]
    | inr z => simp [extendY,pAxis]
  | inr q =>
    cases q with
    | inl q => simp [extendY,pAxis,C.ownerSafe]
    | inr v => simp [extendY,pAxis,C.send.injective.eq_iff,eq_comm]

theorem recvY (i : Fin n) :
    extendY C (.inl (k,i)) = pAxis (.inl (.inl 0,i)) + pAxis (.inl (.inl 1,i)) := by
  funext q
  cases q with
  | inl q => simpa [extendY,pAxis] using congrFun (loc_recv h k i) q
  | inr q => cases q <;> simp [extendY,pAxis,C.recvSafe,Ne.symm (C.sendRecv _ _)]

theorem ownerV : extendV C (some C.owner) = 0 := by
  apply if_neg
  rintro ⟨r,e⟩
  cases r with
  | inl r => exact C.donorSafe r e
  | inr r => exact C.ownerSafe r e

theorem extraV : extendV C C.extra = 0 := by
  rcases C.extraKind with he|he
  · rw [he,ownerV]
  · rw [he]; rfl

@[simp] theorem voice (d : Fin m) (j : Option (Wide m n T)) :
    sharedV (mask g d (param C)) j = extendV C j := rfl

@[simp] theorem comment (j p : Wide m n T) :
    sharedY (param C) j p = extendY C j p := rfl

theorem sendV (t : T) : extendV C (some (C.send t)) = 1 :=
  if_pos ⟨.inr t,rfl⟩

theorem oldDonorV (r : Fin m × Fin n) : extendV C (some (coreDonor C r)) = 1 :=
  if_pos ⟨.inl r,rfl⟩

theorem oldRecvV (i : Fin n) : extendV C (some (.inl (k,i))) = 0 := by
  apply if_neg
  rintro ⟨r,e⟩
  cases r with
  | inl r => exact donor_ne h k r i (Sum.inl.inj e)
  | inr r => exact C.sendRecv r i e

theorem rowY (d : Fin m) (j : Wide m n T) :
    sharedRel (mask g d (param C)) (some j) =
    if g j=d then extendY C j else 0 := by
  rw [mask_some]
  rfl

theorem dot_axis (f : Wide m n T → ℂ) (j : Wide m n T) :
    sharedDot (pAxis j) f = f j := TailPlus.dot_axis f j

#print axioms donorY
#print axioms sendY
#print axioms recvY
#print axioms extraV
end
end RectangularH3.OneSided.Many.TailFlex
