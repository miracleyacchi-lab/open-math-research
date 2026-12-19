import HallPilotIncoming
open scoped BigOperators
namespace RectangularH3.Packet.HallPilot
set_option maxRecDepth 15000
set_option maxHeartbeats 22000000
def grp (i g : Fin 25) : Finset (Fin (M i)) :=
  Finset.univ.filter fun v => color (lab i v)=g
theorem grp_len : ∀ k : Fin 334, d (owner k)<(grp (owner k) (color k)).card := by
  decide +kernel
def n (g : Fin 25) (v : Fin (m g)) : ℕ := K g-(d (owner (arr g v))+1)
def wasteSlots (g : Fin 25) : ℕ := 55-M g-M (prev g)-m g
theorem widths : ∀ g, 25≤M g+M (prev g) ∧ M g+K g=25 ∧
    M g+M (prev g)+m g+wasteSlots g=55 := by decide +kernel
theorem slot_load : ∀ g v, d (owner (arr g v))+1+n g v=K g := by decide +kernel
theorem room : ∀ g, M g+M (prev g)+m g+(∑ v, n g v)+wasteSlots g*K g≤334 := by
  decide +kernel

noncomputable def L : Layout 25 334 :=
  ⟨owner,next ∘ owner,color,fun i => (color i).val,Fin.val,Fin.val_injective⟩

#print axioms room
#print axioms grp_len
end RectangularH3.Packet.HallPilot
