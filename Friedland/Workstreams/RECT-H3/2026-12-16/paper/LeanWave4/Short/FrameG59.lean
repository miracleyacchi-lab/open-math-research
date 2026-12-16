import EdgeArmG59
import ActualG59
namespace RectangularH3.G59
noncomputable section
variable {n b : ℕ}

/-- Unit lower triangular row-basis change on the added two-plane. -/
def frame (i : Fin n) (x : ExtendedB b → ℂ) : ExtendedB b → ℂ
  | .inl j => x (.inl j)
  | .inr e => if e then transverse i (fun f => x (.inr f)) else x (.inr false)

def unframe (i : Fin n) (x : ExtendedB b → ℂ) : ExtendedB b → ℂ
  | .inl j => x (.inl j)
  | .inr e => if e then x (.inr true) + slope i*x (.inr false) else x (.inr false)

theorem frame_equiv (i : Fin n) :
    Function.LeftInverse (unframe (b:=b) i) (frame i) ∧
      Function.RightInverse (unframe (b:=b) i) (frame i) := by
  constructor <;> intro x <;> funext j <;> cases j with
  | inl => rfl
  | inr e => cases e <;> simp [frame,unframe,transverse]

theorem frame_tilt (i j : Fin n) (ε : ℂ) (u : Fin b → ℂ) :
    frame i (tilted ε (slope j) u) = tilted ε (slope j-slope i) u := by
  funext t
  cases t with
  | inl => rfl
  | inr e => cases e <;> simp [frame,tilted,transverse,addVec]

theorem frame_cross (i : Fin n) : frame (b:=b) i cross = cross := by
  funext t
  cases t with
  | inl => rfl
  | inr e => cases e <;> simp [frame,cross,transverse]

#print axioms frame_equiv
#print axioms frame_tilt
end
end RectangularH3.G59
