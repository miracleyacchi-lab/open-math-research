import G29FullPair1011Support
namespace RectangularH3.External.G29.FullPair1011
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

def missingLocal (s : Fin 2) : Nat := if s=0 then 3 else 40
def skipCell (s : Fin 2) (i : Fin 607) : Nat :=
  if i.val < missingLocal s then i.val else i.val+1
def physAxis (s : Fin 2) (u : Nat) : Nat :=
  if s=1 ∧ u<9 then u else u+9

def covers (s : Fin 2) (i : Fin 607) : Prop :=
  (ordinaryRead s i).2.2 =
    (physAxis s (skipCell s i / 38),physAxis s (skipCell s i % 38))

instance (s : Fin 2) (i : Fin 607) : Decidable (covers s i) := by
  unfold covers
  infer_instance

theorem ordinaryCovers0 : ∀ i : Fin 607, covers 0 i := by decide +kernel
theorem ordinaryCovers1 : ∀ i : Fin 607, covers 1 i := by decide +kernel

theorem axesOfOwner (i : Fin 18) :
    let j : Fin 608 := ⟨i.val,by have := i.isLt; omega⟩
    xMask j = 2^i.val ∧ yMask j = 2^i.val := by
  have h : ∀ i : Fin 18,
      let j : Fin 608 := ⟨i.val,by have := i.isLt; omega⟩
      xMask j = 2^i.val ∧ yMask j = 2^i.val := by decide +kernel
  exact h i

#print axioms ordinaryCovers0
#print axioms ordinaryCovers1
#print axioms axesOfOwner
end RectangularH3.External.G29.FullPair1011
