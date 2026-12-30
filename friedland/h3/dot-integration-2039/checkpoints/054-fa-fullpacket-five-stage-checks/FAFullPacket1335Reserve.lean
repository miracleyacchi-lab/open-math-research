import FAFullPacket1335Groups
open scoped BigOperators
namespace FAHall2039.FAFullPacket1335
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
abbrev OwnerGroup := Σ i:Owner,Fin (ng i)
def active (g:Owner)(x:OwnerGroup):Bool :=
  decide ((next2 x.1=g ∧ 0<sentA x.1 x.2) ∨
    (next3 x.1=g ∧ 0<sentB x.1 x.2))
abbrev ActiveGroup (g:Owner) := {x:OwnerGroup // active g x=true}
abbrev ReservedSite (g:Owner) := Σ x:ActiveGroup g,Fin (p x.val.1 x.val.2)

def reserveLabel (g:Owner)(x:ReservedSite g):Label :=
  ownerLabel ⟨x.1.val.1,groupEmbedding x.1.val.1 ⟨x.1.val.2,x.2⟩⟩
def sentAt (g:Owner)(x:ReservedSite g):Nat :=
  if next2 x.1.val.1=g then armsA x.1.val.1 x.1.val.2 x.2
  else armsB x.1.val.1 x.1.val.2 x.2

theorem reservedOwnerAway : ∀ (g:Owner)(x:ReservedSite g), x.1.val.1≠g ∧ x.1.val.1≠prev g := by decide +kernel
theorem reserve_inj (g:Owner) : Function.Injective (reserveLabel g) := by
  have h:∀ (g:Owner)(x y:ReservedSite g),reserveLabel g x=reserveLabel g y→x=y := by decide +kernel
  exact fun _ _ hxy=>h g _ _ hxy
def reserveEmbedding (g:Owner) : ReservedSite g↪Label := ⟨reserveLabel g,reserve_inj g⟩

end FAHall2039.FAFullPacket1335
