import PacketShiftSupply
import PacketShiftSlots

/-! # Pull both independently sized donors into one genuine row selector -/
namespace RectangularH3.Packet.Shift
open Duo

noncomputable section

variable {a b c r m t u n d m' t' u' n' d' : ℕ}
  {L : Layout a r} {g h h' : Fin a}
  {w : Codes t u n m} {w' : Codes t' u' n' m'}
  {j : Fin m → Fin r} {j' : Fin m' → Fin r}

def pull (w : Codes t u n m) (w' : Codes t' u' n' m')
    (j : Fin m → Fin r) (j' : Fin m' → Fin r) : Labels u n t' u' → Fin r :=
  Sum.elim (Sum.elim (j ∘ blue w) (j ∘ plain w)) (j' ∘ first w')

theorem pull_inj (hj : Function.Injective j) (hj' : Function.Injective j')
    (hne : ∀ x y, j x ≠ j' y) :
    Function.Injective (pull w w' j j') := by
  have hf : Function.Injective (first w') := fun _ _ h => Sum.inl.inj (w'.injective h)
  have hb : Function.Injective (blue w) := fun _ _ h => Sum.inr.inj (Sum.inl.inj (w.injective h))
  have hp : Function.Injective (plain w) := fun _ _ h => Sum.inr.inj (w.injective h)
  have hd (v : Fin u) (x : Fin n) : j (blue w v) ≠ j (plain w x) := by
    intro he
    cases w.injective (hj he)
  apply ((hj.comp hb).sumElim (hj.comp hp) hd).sumElim (hj'.comp hf)
  rintro (v|v) y <;> exact hne _ _

theorem select (hs : Feed L b c d g h w j) (hs' : Feed L b c d' h' g w' j')
    (v : Labels u n t' u') :
    ∃ f : Fin (weight d t d' v+1) ↪ Labels u n t' u', ∀ i, side (f i) = side v ∧
      ProductRow L b c g (pull w w' j j' (f i)) (pull w w' j j' v) := by
  rcases v with (v|v)|(v|v)
  · obtain ⟨f,hf⟩ := hs.lateRows v
    let k : Fin (d-t+1) → Labels u n t' u' := fun i => .inl (.inl (f i))
    have hk : Function.Injective k := fun _ _ he => f.injective (Sum.inl.inj (Sum.inl.inj he))
    exact ⟨⟨k,hk⟩,fun i => ⟨rfl,hf i⟩⟩
  · obtain ⟨f,hf⟩ := hs.monoRows v
    let k : Fin (d+1) → Labels u n t' u' := fun i => .inl (.inr (f i))
    have hk : Function.Injective k := fun _ _ he => f.injective (Sum.inr.inj (Sum.inl.inj he))
    exact ⟨⟨k,hk⟩,fun i => ⟨rfl,hf i⟩⟩
  · obtain ⟨f,hf⟩ := hs'.earlyRows v
    let k : Fin (d'+1) → Labels u n t' u' := fun i => .inr (f i)
    have hk : Function.Injective k := fun _ _ he => f.injective (Sum.inr.inj he)
    exact ⟨⟨k,hk⟩,fun i => ⟨rfl,hf i⟩⟩
  let e : Option (Fin t') ≃ Fin (t'+1) := Fintype.equivFinOfCardEq (by simp)
  let k : Option (Fin t') → Labels u n t' u'
    | none => .inr (.inr v)
    | some i => .inr (.inl i)
  have hk : Function.Injective k := by
    rintro (_|i) (_|l) he <;> simp [k] at he ⊢; assumption
  have hr (x : Option (Fin t')) : side (k x) = true ∧
      ProductRow L b c g (pull w w' j j' (k x)) (j' (blue w' v)) := by
    rcases x with _|i
    · exact ⟨rfl,Allowed.ordinary _ _⟩
    exact ⟨rfl,hs'.tailRows v i⟩
  exact ⟨⟨k ∘ e.symm,hk.comp e.symm.injective⟩,fun i => hr (e.symm i)⟩

end
#print axioms select
#print axioms pull_inj
end RectangularH3.Packet.Shift
