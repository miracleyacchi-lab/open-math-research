import TailPlusData

namespace RectangularH3.OneSided.Many.TwinTail
open scoped BigOperators
open TailPlus (Tail Wide)
noncomputable section
set_option linter.unusedSectionVars false

variable {m n : ℕ} [NeZero m] {T : Type*} [Fintype T] [DecidableEq T]
  {k : Bucket m} {g : Wide m n (Fin 2 ⊕ T) → Fin m}
  {mark : Labels (Wide m n (Fin 2 ⊕ T)) m → Bucket m}

structure Route (k : Bucket m) (g : Wide m n (Fin 2 ⊕ T) → Fin m)
    (mark : Labels (Wide m n (Fin 2 ⊕ T)) m → Bucket m) where
  owner : Wide m n (Fin 2 ⊕ T)
  other : Wide m n (Fin 2 ⊕ T)
  diff : g owner ≠ g other
  extraPair : mark (pick (g owner) none) = k
  otherPair : mark (pick (g other) none) = k
  recvSafe : ∀ i : Fin n, (Sum.inl (k,i) : Wide m n (Fin 2 ⊕ T)) ≠ owner
  recvOther : ∀ i : Fin n, (Sum.inl (k,i) : Wide m n (Fin 2 ⊕ T)) ≠ other
  core : (Fin m × Fin n) ↪ Wide m n (Fin 2 ⊕ T)
  coreColors : ∀ r, g (core r) = r.1
  coreReceivers : ∀ r (i : Fin n), core r ≠ .inl (k,i)
  donorSafe : ∀ r, core r ≠ owner
  donorOther : ∀ r, core r ≠ other
  send : T ↪ Wide m n (Fin 2 ⊕ T)
  color : T ↪ Fin m
  colors : ∀ t, g (send t) = color t
  extraMarked : ∀ t, mark (pick (color t) none) = k
  ownerSafe : ∀ t, send t ≠ owner
  otherSafe : ∀ t, send t ≠ other
  sendRecv : ∀ t (i : Fin n), send t ≠ .inl (k,i)
  sendDonor : ∀ t r, send t ≠ core r

variable (C : Route k g mark)


def rows : ((Fin m × Fin n) ⊕ T) ↪ Wide m n (Fin 2 ⊕ T) where
  toFun := Sum.elim (C.core) C.send
  inj' := by
    intro x y e
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (C.core.injective e)
      | inr y => exact (C.sendDonor y x e.symm).elim
    | inr x =>
      cases y with
      | inl y => exact (C.sendDonor x y e).elim
      | inr y => exact congrArg Sum.inr (C.send.injective e)

def extendY (j p : Wide m n (Fin 2 ⊕ T)) : ℂ :=
  p.elim (fun p => p.1.elim (fun _ => if j=.inl (k,p.2) then 1 else 0)
        (fun d => if j=C.core (d,p.2) then 1 else 0))
    (fun q => q.elim (fun _ => if j=C.owner then 1 else 0)
        (fun y => y.elim (fun _ => if j=C.other then 1 else 0)
          (fun t => if j=C.send t then 1 else 0)))

open Classical in
def extendV (j : Option (Wide m n (Fin 2 ⊕ T))) : ℂ :=
  j.elim 0 (fun p => if p ∈ Set.range (rows C) then 1 else 0)

def param : SharedVar (Wide m n (Fin 2 ⊕ T)) → ℂ :=
  Sum.elim (fun j => extendY C j.1 j.2) (extendV C)

theorem donorY (r : Fin m × Fin n) :
    extendY C (C.core r) = pAxis (.inl (.inr r.1,r.2)) := by
  funext q
  cases q with
  | inl q =>
    obtain ⟨z,i⟩ := q
    cases z with
    | inl z => simp [extendY,pAxis,C.coreReceivers]
    | inr d => cases r; simp [extendY,pAxis,C.core.injective.eq_iff,eq_comm]
  | inr q =>
    cases q with
    | inl q => simp [extendY,pAxis,C.donorSafe]
    | inr q => cases q <;> simp [extendY,pAxis,Ne.symm (C.sendDonor _ _),C.donorOther]

theorem sendY (t : T) : extendY C (C.send t) = pAxis (.inr (.inr (.inr t))) := by
  funext q
  cases q with
  | inl q =>
    obtain ⟨z,i⟩ := q
    cases z with
    | inl z => simp [extendY,pAxis,C.sendRecv]
    | inr d => simp [extendY,pAxis,C.sendDonor]
  | inr q =>
    cases q with
    | inl q => simp [extendY,pAxis,C.ownerSafe]
    | inr v => cases v <;> simp [extendY,pAxis,C.send.injective.eq_iff,eq_comm,Ne.symm (C.otherSafe _)]

theorem recvY (i : Fin n) :
    extendY C (.inl (k,i)) = pAxis (.inl (.inl 0,i)) + pAxis (.inl (.inl 1,i)) := by
  funext q
  cases q with
  | inl q =>
    obtain ⟨z,v⟩ := q
    cases z with
    | inl z => fin_cases z <;> simp [extendY,pAxis,eq_comm]
    | inr d => simp [extendY,pAxis,Ne.symm (C.coreReceivers _ _)]
  | inr q =>
    cases q with
    | inl q => simp [extendY,pAxis,C.recvSafe]
    | inr q => cases q <;> simp [extendY,pAxis,C.recvOther,Ne.symm (C.sendRecv _ _)]

@[simp] theorem voice (d : Fin m) (j : Option (Wide m n (Fin 2 ⊕ T))) :
    sharedV (mask g d (param C)) j = extendV C j := rfl

@[simp] theorem comment (j p : Wide m n (Fin 2 ⊕ T)) :
    sharedY (param C) j p = extendY C j p := rfl

theorem sendV (t : T) : extendV C (some (C.send t)) = 1 :=
  if_pos ⟨.inr t,rfl⟩

theorem oldDonorV (r : Fin m × Fin n) : extendV C (some (C.core r)) = 1 :=
  if_pos ⟨.inl r,rfl⟩

theorem oldRecvV (i : Fin n) : extendV C (some (.inl (k,i))) = 0 := by
  apply if_neg
  rintro ⟨r,e⟩
  cases r with
  | inl r => exact C.coreReceivers r i e
  | inr r => exact C.sendRecv r i e

theorem rowY (d : Fin m) (j : Wide m n (Fin 2 ⊕ T)) :
    sharedRel (mask g d (param C)) (some j) =
    if g j=d then extendY C j else 0 := by
  rw [mask_some]
  rfl

theorem dot_axis (f : Wide m n (Fin 2 ⊕ T) → ℂ) (j : Wide m n (Fin 2 ⊕ T)) :
    sharedDot (pAxis j) f = f j := TailPlus.dot_axis f j

#print axioms donorY
#print axioms sendY
#print axioms recvY
end
end RectangularH3.OneSided.Many.TwinTail
