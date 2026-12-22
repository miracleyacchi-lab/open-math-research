import CenteredRoster129

/-! Enumerate each derivative's separate literal constraint block from
the exact masked row descriptors. Ordinary entries carry no constraint. -/
namespace RectangularH3.Centered.Bank
open Packet Matrix
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a}
variable (B : Bank C g c) (T : B.Instructions)

abbrev Occ := Σ j : Fin B.depth, Σ h : Fin B.e, Fin (T j h).length

def read (l : B.Occ T) : Row C (B.idx l.1.succ) := (T l.1 l.2.1).get l.2.2

abbrev Active := {l : B.Occ T // (B.read T l).derivative.isSome}

theorem active_some (l : B.Active T) : ∃ p, (B.read T l.val).derivative = some p := by
  have hp := l.property
  cases he : (B.read T l.val).derivative with
  | none => simp [he] at hp
  | some j => exact ⟨j,rfl⟩

def index (l : B.Active T) : Fin (C.diff (B.idx l.val.1.succ)) := (B.active_some T l).choose

theorem index_eq (l : B.Active T) : (B.read T l.val).derivative = some (B.index T l) :=
  (B.active_some T l).choose_spec

def embedder : B.Active T ≃ Fin (Fintype.card (B.Active T)) := Fintype.equivFin _

def prototype (h : B.Valid T) (l : B.Active T) : Charge C.scheme.motion g :=
  let z := B.read T l.val
  let j := B.index T l
  let P := C.packet (B.idx l.val.1.succ)
  (P.charge z.eval j).retarget (h.assigned _ _ z (List.get_mem _ _) _ (B.index_eq T l))

theorem prototype_eval (h : B.Valid T) (l : B.Active T) :
    (B.prototype T h l).i = (B.read T l.val).tag := by
  rfl

abbrev BasicIndex := Fin r ⊕ (Fin (C.roster.n g) × Fin c) ⊕
  (Fin (C.roster.n g) × Fin b) ⊕ (Fin (C.roster.n B.pred) × Fin (C.roster.n B.pred))

def basic : B.BasicIndex → RowKey r b c
  | .inl i => (.inl i,.inl i)
  | .inr (.inl (i,j)) => (.inl (B.own i),.inr j)
  | .inr (.inr (.inl (i,j))) => (.inr j,.inl (B.own i))
  | .inr (.inr (.inr (i,j))) => (.inl (B.incoming j),.inl (B.incoming i))

theorem legal (k : B.BasicIndex) :
    Basic C.scheme.motion b c g (B.basic k) := by
  rcases k with i|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact .ordinary i
  · exact .third _ _ (congrArg axis (C.roster.owner_eq g i))
  · exact .middle _ _ (congrArg axis (C.roster.owner_eq g i))
  · have hi := C.roster.owner_eq B.pred i
    have hj := C.roster.owner_eq B.pred j
    refine .full _ _ (congrArg axis (hj.trans hi.symm))
      (congrArg (axis ∘ C.next) (hj.trans hi.symm)) ?_
    exact congrArg axis ((congrArg C.next hi).trans B.head_next)

def eBasic : B.BasicIndex ≃ Fin (Fintype.card B.BasicIndex) := Fintype.equivFin _

def receiver (h : B.Valid T) : Receiver C.scheme.motion b c g :=
  ⟨Fintype.card B.BasicIndex,Fintype.card (B.Active T),B.basic ∘ B.eBasic.symm,
    (fun k => B.legal (B.eBasic.symm k)),B.prototype T h ∘ (B.embedder T).symm⟩

theorem key (h : B.Valid T) (k : B.BasicIndex) : (B.receiver T h).hasKey (B.basic k) :=
  ⟨B.eBasic k,congrArg B.basic (B.eBasic.symm_apply_apply k)⟩

theorem read_anchor (h : B.Valid T) (j : Fin B.depth) (k : Fin B.e) :
    Function.Injective (fun i : Fin (T j k).length => ((T j k).get i).anchor) := by
  intro i l eq
  let S := T j k
  let I : Fin (S.map Row.anchor).length := ⟨i.val,by simp [S]⟩
  let J : Fin (S.map Row.anchor).length := ⟨l.val,by simp [S]⟩
  have e : (S.map Row.anchor).get I = (S.map Row.anchor).get J := by
    rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_map,List.getElem_map]
    exact eq
  have hIJ : I = J := (h.unique j k).injective_get e
  exact Fin.ext (congrArg (fun x : Fin (S.map Row.anchor).length => x.val) hIJ)

def anchors (h : B.Valid T) (j : Fin B.depth) (k : Fin B.e) :
    Fin (T j k).length ↪ Fin (C.roster.n (B.idx j.succ)) :=
  ⟨fun i => (B.read T ⟨j,k,i⟩).anchor,B.read_anchor T h j k⟩

/-- A record with the successor supplied at its precise original index,
not an independently assigned matrix. -/
def marked (j : Fin B.depth) : OrderedPacket C.scheme b
    (C.roster.n (B.idx j.succ)) (C.roster.n (B.idx j.castSucc))
    (C.core (B.idx j.succ)) (C.tail (B.idx j.succ)) (C.diff (B.idx j.succ)) :=
  B.next j ▸ C.packet (B.idx j.succ)

end
end RectangularH3.Centered.Bank
