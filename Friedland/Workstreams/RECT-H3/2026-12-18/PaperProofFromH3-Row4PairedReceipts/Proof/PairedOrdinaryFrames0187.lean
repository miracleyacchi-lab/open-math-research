import PairedOrdinaryUnit0186
import PairedSeatCertificate186
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Paired186.Ordinary
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split172
noncomputable section

def frame0 : Fin 43 ⊕ Fin 28 ≃ Fin 71 := finSumFinEquiv

def frame14 : Fin 43 ⊕ Fin 28 ≃ Fin 71 :=
  Classical.choose (choose_fixed_successor_frame (b:=71) (s:=43) frame0 (by decide) (by decide))
def frame15 : Fin 44 ⊕ Fin 27 ≃ Fin 71 :=
  Classical.choose (choose_fixed_successor_frame (b:=71) (s:=44) frame0 (by decide) (by decide))

theorem frame14_disjoint (i : Fin 28) (j : Fin 28) :
    frame14 (.inr i) ≠ frame0 (.inr j) :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=71) (s:=43) frame0 (by decide) (by decide)) i j
theorem frame15_disjoint (i : Fin 27) (j : Fin 28) :
    frame15 (.inr i) ≠ frame0 (.inr j) :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=71) (s:=44) frame0 (by decide) (by decide)) i j

def midFrames0 : MidFrames 71 mass := fun i =>
  if h15 : i=15 then
    (Equiv.cast (congrArg (fun i => Fin (mass i) ⊕ Fin (71-mass i)) h15)).trans frame15
  else if h14 : i=14 then
    (Equiv.cast (congrArg (fun i => Fin (mass i) ⊕ Fin (71-mass i)) h14)).trans frame14
  else
    (Equiv.cast (by rw [mass,if_neg h15])).trans frame0

theorem midFrames0_at0 : midFrames0 0 = frame0 := by
  simp [midFrames0]
  rfl
theorem midFrames0_at14 : midFrames0 14 = frame14 := by
  simp [midFrames0]
  rfl
theorem midFrames0_at15 : midFrames0 15 = frame15 := by
  simp [midFrames0]
  rfl

theorem incomingFits (g : Fin 16) : 71 - mass (next g) ≤ mass g := by
  unfold mass
  split <;> split <;> decide

#print axioms midFrames0_at14
end
end RectangularH3.SmallWide.Paired186.Ordinary
