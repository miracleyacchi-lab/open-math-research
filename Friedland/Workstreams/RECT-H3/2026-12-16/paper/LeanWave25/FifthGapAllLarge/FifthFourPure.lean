import FifthFourLayout
namespace RectangularH3.OneSided.Many.Fifth.Four
open TailPlus (Wide Tail)
open Fin.NatCast
noncomputable section
variable {n : ℕ}

def embed (hn : 3≤n) (j : Fin 5) : R n ↪ P n :=
  ⟨core hn j,core_inj hn j⟩

def second (hn : 3≤n) (i : Fin n) : P n := recv 1 (swap hn i)

theorem second_color (hn : 3≤n) (i : Fin n) :
    g hn (second hn i) = ((i.val+2 : ℕ) : Fin 5) := by
  simp [second,g,swap]

def twin (hn : 3≤n) : TwinTail.Route (.inr 0) (g hn) tag where
  owner := second hn ⟨1,by omega⟩
  other := second hn ⟨2,hn⟩
  diff := by
    rw [second_color,second_color]
    exact (by decide : (3:Fin 5)≠4)
  extraPair := by
    change dep (g hn (second hn ⟨1,by omega⟩))=.inr 0
    rw [second_color]
    rfl
  otherPair := by
    change dep (g hn (second hn ⟨2,hn⟩))=.inr 0
    rw [second_color]
    rfl
  recvSafe := fun _ => by simp [second]
  recvOther := fun _ => by simp [second]
  core := embed hn _
  coreColors := core_color hn _
  coreReceivers := core_ne hn _
  donorSafe := fun r => core_zero_ne hn r _
  donorOther := fun r => core_zero_ne hn r _
  send := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  color := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  colors := fun i => Fin.elim0 i
  extraMarked := fun i => Fin.elim0 i
  ownerSafe := fun i => Fin.elim0 i
  otherSafe := fun i => Fin.elim0 i
  sendRecv := fun i => Fin.elim0 i
  sendDonor := fun i => Fin.elim0 i

def otherPair (q : Q) (t : T) : Q :=
  q.elim (fun _ => .inr t) (fun _ => .inl (t.elim id Fin.elim0))

theorem other_inj : ∀ p : Q, ∀ t v : T, tint (otherPair p t)=tint (otherPair p v) → t=v :=
  by decide +kernel

theorem other_ne : ∀ p : Q, ∀ t : T, otherPair p t≠p := by decide +kernel

def slot (q : Q) : Fin 5 := (order q).elim (fun _ => 0) id

theorem slot_eq : ∀ q, order q=.inr (slot q) := by decide +kernel

def ordRoute (hn : 3≤n) (q : Q) : TailActual.Route (.inr (slot q)) (g hn) tag where
  owner := .inr q
  extra := some (.inr q)
  extraKind := Or.inl rfl
  extraPair := slot_eq q
  recvSafe := fun _ => by simp
  core := embed hn _
  coreColors := core_color hn _
  coreReceivers := core_ne hn _
  donorSafe := fun r => core_no_tail hn _ r _
  send := ⟨fun t => .inr (otherPair q t),fun u v e =>
    other_inj q u v (congrArg tint (Sum.inr.inj e))⟩
  color := ⟨fun t => tint (otherPair q t),fun u v => other_inj q u v⟩
  colors := fun _ => rfl
  extraMarked := fun _ => slot_eq q
  ownerSafe := fun t e => other_ne q t (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ r => Ne.symm (core_no_tail hn _ r _)

def routes (hn : 3≤n) :
    ∀ j : Fin 5, TailActual.Route (.inr j) (g hn) tag ⊕ TwinTail.Route (.inr j) (g hn) tag
  | ⟨0,_⟩ => .inr (twin hn)
  | ⟨1,_⟩ => .inl (ordRoute hn (.inl 0))
  | ⟨2,_⟩ => .inl (ordRoute hn (.inl 1))
  | ⟨3,_⟩ => .inl (ordRoute hn (.inr (.inl 0)))
  | ⟨4,_⟩ => .inl (ordRoute hn (.inr (.inl 1)))

theorem pure (hn : 3≤n) (j : Fin 5) (s : Option (P n) → ℂ) (hs : Function.Injective s)
    (lam : P n → ℂ) (hl : Function.Injective lam) :
    ∃ v, SlotClears (g hn) tag (.inr j) s lam v := by
  rcases routes hn j with t | t
  · exact ⟨_,TailActual.slot_clear t (fun _ => rfl) s hs lam hl⟩
  · exact ⟨_,TwinTail.slot_clear t (fun _ => rfl) s hs lam hl⟩

#print axioms pure
end
end RectangularH3.OneSided.Many.Fifth.Four
