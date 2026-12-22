import CenteredDraft128

/-! A finite geometric schedule for one receiver consists only of numbered
owner blocks in reverse order and a table of row descriptors by slot. -/
namespace RectangularH3.Centered
open Packet
noncomputable section
variable {a r b c : ℕ}

structure Roster (a r : ℕ) where
  n : Fin a → ℕ
  block : (i : Fin a) → Fin (n i) ↪ Fin r
  disjoint : ∀ i j, i ≠ j → ∀ u v, block i u ≠ block j v
  ordered : ∀ i u v, u < v → block i u < block i v
  owner : Fin r → Fin a
  owner_eq : ∀ i j, owner (block i j) = i

structure Round (b r a : ℕ) where
  roster : Roster a r
  next : Fin a → Fin a
  core : Fin a → ℕ
  tail : Fin a → ℕ
  diff : Fin a → ℕ
  color : Fin r → Fin a
  isTail : Fin r → Bool
  split : ∀ i, roster.n i = core i + tail i
  debt : ∀ i, roster.n i = (b-roster.n (next i)) + diff i
  core_cap : ∀ i, diff i < core i
  tail_cap : ∀ i, tail i ≤ diff i
  color_tail : ∀ i j, isTail (roster.block i j) = decide (core i ≤ j.val)
  width : ∀ i j, b-roster.n i ≤ roster.n j
  size : ∀ i, roster.n i ≤ b

namespace Round
variable (C : Round b r a)

def scheme : Scheme a r :=
  ⟨C.roster.owner, C.next ∘ C.roster.owner, C.color, C.isTail⟩

def packet (i : Fin a) :
    OrderedPacket C.scheme b (C.roster.n i) (C.roster.n (C.next i)) (C.core i) (C.tail i) (C.diff i) :=
  ⟨C.roster.block i,C.roster.block (C.next i),i,C.next i,
    C.roster.owner_eq i, (fun j => congrArg C.next (C.roster.owner_eq i j)),
    C.roster.owner_eq (C.next i),C.roster.ordered i,C.color_tail i,
    C.split i,C.debt i,C.core_cap i,C.tail_cap i⟩
end Round

variable {C : Round b r a}

structure Row (C : Round b r a) (i : Fin a) where
  eval : Fin (C.roster.n i)
  derivative : Option (Fin (C.diff i))
deriving DecidableEq

namespace Row
variable {i : Fin a}

def anchor (z : Row C i) : Fin (C.roster.n i) :=
  z.derivative.elim z.eval ((C.packet i).selected z.eval)

def tag (z : Row C i) : Fin r := C.roster.block i z.eval

def assigned (z : Row C i) (g : Fin a) : Prop :=
  ∀ j, z.derivative = some j → (C.packet i).selectedColor z.eval j = g

def align (z w : Row C i) : Prop :=
  z.derivative.isSome → z.eval = w.eval

instance (z : Row C i) (g : Fin a) : Decidable (z.assigned g) := by
  unfold assigned
  infer_instance

instance (z w : Row C i) : Decidable (z.align w) := by
  unfold align
  infer_instance

end Row

/-- The finite path excludes the receiving owner. Its first donor is
the incoming owner. Consecutive items are genuinely consecutive along
the original successor chain, in reverse processing order. -/
structure Bank (C : Round b r a) (g : Fin a) (c : ℕ) where
  depth : ℕ
  idx : Fin (depth+1) ↪ Fin a
  exclude : ∀ i, idx i ≠ g
  next : ∀ j : Fin depth, C.next (idx j.succ) = idx j.castSucc
  head_next : C.next (idx ⟨0, by omega⟩) = g
  ct : C.roster.n g + C.roster.n (idx ⟨0,by omega⟩) ≤ c

namespace Bank
variable {g : Fin a} (B : Bank C g c)
def zero : Fin (B.depth+1) := ⟨0,by omega⟩
def pred := B.idx B.zero
def t := C.roster.n g + C.roster.n B.pred
def e := c-B.t
def k (_bank : Bank C g c) := b-C.roster.n g

def own (_bank : Bank C g c) := C.roster.block g
def incoming := C.roster.block B.pred

def head : Fin B.t ↪ Fin r :=
  ⟨fun j => Sum.elim B.own B.incoming (finSumFinEquiv.symm j),by
    intro j l h
    obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective j
    obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective l
    simp only [Equiv.symm_apply_apply] at h
    congr 1
    cases x with
    | inl x => cases y with
      | inl y => exact congrArg Sum.inl (B.own.injective h)
      | inr y => exact (C.roster.disjoint _ _ (B.exclude B.zero).symm x y h).elim
    | inr x => cases y with
      | inl y => exact (C.roster.disjoint _ _ (B.exclude B.zero) x y h).elim
      | inr y => exact congrArg Sum.inr (B.incoming.injective h)⟩

abbrev Instructions := (j : Fin B.depth) → Fin B.e → List (Row C (B.idx j.succ))

/-- Only concrete finite equalities and upper/lower load budgets. No
matrix rank check is hidden in this predicate. -/
structure Valid (T : B.Instructions) : Prop where
  unique : ∀ j h, ((T j h).map Row.anchor).Nodup
  coherent : ∀ j h, ∀ z ∈ T j h, ∀ w ∈ T j h, z.align w
  assigned : ∀ j h, ∀ z ∈ T j h, z.assigned g
  repeated : ∀ j h h', ∀ z ∈ T j h, ∀ w ∈ T j h', z.eval = w.eval → h = h'
  count : ∀ h, ∑ j, (T j h).length = B.k
end Bank
end
end RectangularH3.Centered
