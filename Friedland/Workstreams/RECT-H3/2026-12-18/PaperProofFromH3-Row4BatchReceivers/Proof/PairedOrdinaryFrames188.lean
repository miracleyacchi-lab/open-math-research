import PairedOrdinaryFrames0187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split172 RectangularH3.Packet
noncomputable section

theorem ordinaryMass_le (g : Fin 16) : mass g ≤ 71 := by
  unfold mass
  split <;> decide

theorem ordinary_complement_fits (g i : Fin 16) : 71 - mass i ≤ mass g := by
  unfold mass
  split <;> split <;> decide

def defaultFrame188 (g : Fin 16) : Fin (mass g) ⊕ Fin (71 - mass g) ≃ Fin 71 :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (ordinaryMass_le g)))

def complementFrame188 (g i : Fin 16) : Fin (mass i) ⊕ Fin (71 - mass i) ≃ Fin 71 :=
  Classical.choose (choose_fixed_successor_frame (b:=71) (s:=mass i) (defaultFrame188 g)
    (Nat.add_sub_of_le (ordinaryMass_le i)) (ordinary_complement_fits g i))

theorem complementFrame188_disjoint (g i : Fin 16) :
    ∀ j k, outPart (complementFrame188 g i) j ≠ outPart (defaultFrame188 g) k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=71) (s:=mass i) (defaultFrame188 g)
    (Nat.add_sub_of_le (ordinaryMass_le i)) (ordinary_complement_fits g i))

/-- One chart per owner, chosen before any seat's parameters are fixed. -/
def midFramesFor188 (g : Fin 16) : MidFrames 71 mass := fun i =>
  if h : i = g then
    (Equiv.cast (congrArg (fun i => Fin (mass i) ⊕ Fin (71-mass i)) h)).trans (defaultFrame188 g)
  else complementFrame188 g i

theorem midFramesFor188_self (g : Fin 16) : midFramesFor188 g g = defaultFrame188 g := by
  simp [midFramesFor188]

theorem midFramesFor188_disjoint (g i : Fin 16) (h : i ≠ g) :
    ∀ j k, outPart (midFramesFor188 g i) j ≠ outPart (midFramesFor188 g g) k := by
  rw [midFramesFor188_self g]
  simpa only [midFramesFor188,dif_neg h] using complementFrame188_disjoint g i

#print axioms midFramesFor188_disjoint
end
end RectangularH3.SmallWide.Paired186.Ordinary
