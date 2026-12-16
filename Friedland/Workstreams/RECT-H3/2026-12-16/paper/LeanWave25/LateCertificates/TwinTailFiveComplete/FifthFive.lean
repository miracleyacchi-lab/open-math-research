import TwinTailClear
import TailActualGrid
import TopTail

namespace RectangularH3.OneSided.Many.Fifth.Five
open TailPlus (Wide Tail)
noncomputable section

abbrev T := Fin 2 ⊕ Fin 1
abbrev Q := Tail T
abbrev P (n : ℕ) := Wide 5 n T
variable {n : ℕ}

def tint : Q → Fin 5
  | .inl u => ⟨u.val,by omega⟩
  | .inr (.inl u) => ⟨u.val+2,by omega⟩
  | .inr (.inr _) => 4

def label : Fin 5 → Q
  | ⟨0,_⟩ => .inl 0
  | ⟨1,_⟩ => .inl 1
  | ⟨2,_⟩ => .inr (.inl 0)
  | ⟨3,_⟩ => .inr (.inl 1)
  | ⟨4,_⟩ => .inr (.inr 0)

def order : Q → Bucket 5
  | .inl u => .inl u
  | .inr (.inl u) => .inr ⟨4-u.val,by omega⟩
  | .inr (.inr _) => .inr 2

def dep (d : Fin 5) : Bucket 5 := if d.val<3 then .inr 1 else .inr 0
def g : P n → Fin 5 := Sum.elim group tint
def tag : Labels (P n) 5 → Bucket 5 := Sum.elim (Sum.elim Prod.fst order) dep

theorem label_eq (d : Fin 5) : tint (label d)=d := by fin_cases d <;> rfl
theorem label_inj : Function.Injective label :=
  Function.LeftInverse.injective label_eq

def index : T → Fin 5
  | .inl u => ⟨u.val,by omega⟩
  | .inr _ => 2

theorem index_inj : Function.Injective index := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun x : Fin 5 => x.val) e))
  · have h := congrArg Fin.val e
    change x.val=2 at h
    omega
  · have h := congrArg Fin.val e
    change 2=y.val at h
    omega
  · exact congrArg Sum.inr (Subsingleton.elim _ _)

def shift (q : Q) (t : T) : Fin 5 := tint q + (index t+1)

theorem shift_inj (q : Q) : Function.Injective (shift q) := by
  intro u v h
  exact index_inj (add_right_cancel (add_left_cancel h))

theorem shift_ne (q : Q) (u : T) : label (shift q u) ≠ q := by
  intro e
  have eq := (label_eq (shift q u)).symm.trans (congrArg tint e)
  have hh : index u+1=0 := add_left_cancel (a:=tint q) (by simpa [shift] using eq)
  cases u with
  | inl u => fin_cases u <;> revert hh <;> decide +kernel
  | inr u => fin_cases u; revert hh; decide +kernel

def embedded (h : 5≤2*n) (k : Bucket 5) : (Fin 5 × Fin n) ↪ P n :=
  ⟨fun r => .inl (donor h k r),fun _ _ e => donor_injective h k (Sum.inl.inj e)⟩

def ordRoute (h : 5≤2*n) (q : Q) :
    TailActual.Route (order q) (g (n:=n)) tag where
  owner := .inr q
  extra := some (.inr q)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  core := embedded h _
  coreColors := donor_group h _
  coreReceivers := fun r i e => donor_ne h _ r i (Sum.inl.inj e)
  donorSafe := fun _ => by simp [embedded]
  send := ⟨fun t => .inr (label (shift q t)),fun _ _ e =>
    shift_inj q (label_inj (Sum.inr.inj e))⟩
  color := ⟨shift q,shift_inj q⟩
  colors := fun _ => label_eq _
  extraMarked := fun _ => rfl
  ownerSafe := fun t e => shift_ne q t (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [embedded]

def single (h : 5≤2*n) : TailActual.Route (.inr 1) (g (n:=n)) tag where
  owner := .inl (Offset.reserve h 1)
  extra := none
  extraKind := Or.inr rfl
  extraPair := by
    change dep (group (Offset.reserve h 1))=.inr 1
    rw [Offset.reserve_group]
    decide +kernel
  recvSafe := fun i e => Offset.reserve_no_recv h 1 i (Sum.inl.inj e.symm)
  core := embedded h _
  coreColors := donor_group h _
  coreReceivers := fun r i e => donor_ne h _ r i (Sum.inl.inj e)
  donorSafe := fun r e => Offset.reserve_no_donor h 1 r (Sum.inl.inj e.symm)
  send := ⟨fun t => .inr (label (index t)),fun _ _ e =>
    index_inj (label_inj (Sum.inr.inj e))⟩
  color := ⟨index,index_inj⟩
  colors := fun _ => label_eq _
  extraMarked := fun t => by
    change dep (index t)=.inr 1
    cases t with
    | inl t => fin_cases t <;> rfl
    | inr t => rfl
  ownerSafe := fun _ => by simp
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [embedded]

def double (h : 5≤2*n) : TwinTail.Route (.inr 0) (g (n:=n)) tag where
  owner := .inl (Offset.reserve h 0)
  other := .inr (label 3)
  diff := by
    change group (Offset.reserve h 0) ≠ tint (label 3)
    rw [Offset.reserve_group,label_eq]
    decide +kernel
  extraPair := by
    change dep (group (Offset.reserve h 0))=.inr 0
    rw [Offset.reserve_group]
    decide +kernel
  otherPair := rfl
  recvSafe := fun i e => Offset.reserve_no_recv h 0 i (Sum.inl.inj e.symm)
  recvOther := fun _ => by simp
  core := embedded h _
  coreColors := donor_group h _
  coreReceivers := fun r i e => donor_ne h _ r i (Sum.inl.inj e)
  donorSafe := fun r e => Offset.reserve_no_donor h 0 r (Sum.inl.inj e.symm)
  donorOther := fun _ => by simp [embedded]
  send := ⟨fun _ => .inr (label 4),fun _ _ _ => Subsingleton.elim _ _⟩
  color := ⟨fun _ => 4, fun _ _ _ => Subsingleton.elim _ _⟩
  colors := fun _ => label_eq 4
  extraMarked := fun _ => rfl
  ownerSafe := fun _ => by simp
  otherSafe := fun _ e => (by decide : (4:Fin 5)≠3) (label_inj (Sum.inr.inj e))
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [embedded]

def routes (h : 5≤2*n) :
    ∀ k : Bucket 5, TailActual.Route k (g (n:=n)) tag ⊕ TwinTail.Route k (g (n:=n)) tag
  | .inl i => .inl (ordRoute h (.inl i))
  | .inr ⟨0,_⟩ => .inr (double h)
  | .inr ⟨1,_⟩ => .inl (single h)
  | .inr ⟨2,_⟩ => .inl (ordRoute h (label 4))
  | .inr ⟨3,_⟩ => .inl (ordRoute h (label 3))
  | .inr ⟨4,_⟩ => .inl (ordRoute h (label 2))

end
end RectangularH3.OneSided.Many.Fifth.Five
