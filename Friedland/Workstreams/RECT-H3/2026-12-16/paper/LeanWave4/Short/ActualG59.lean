import CornerG59
namespace RectangularH3.G59
noncomputable section
variable {b c : ℕ}
abbrev ExtendedB (b : ℕ) := Fin b ⊕ Bool
abbrev ExtendedC (c : ℕ) := Fin c ⊕ Bool
def withoutCore (T : ExtendedB b → ExtendedC c → ℂ) : CornerRow b c → ℂ
  | .inl (e,f) => T (.inr e) (.inr f)
  | .inr (.inl (j,f)) => T (.inl j) (.inr f)
  | .inr (.inr (e,l)) => T (.inr e) (.inl l)
def tilted (ε d : ℂ) (u : Fin b → ℂ) : ExtendedB b → ℂ :=
  Sum.elim (fun j => ε * u j) (addVec d)
def cross : ExtendedB b → ℂ
  | .inl _ => 0
  | .inr e => if e then 1 else 0

theorem actual_A (ε dt ds : ℂ) (u : Fin b → ℂ) (v : Fin c → ℂ) :
    withoutCore (fun j l => tilted ε dt u j * tilted ε ds v l) =
      radial ε dt ds u v := by
  funext q
  rcases q with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩ <;> simp [withoutCore,radial,tilted,mul_comm]

theorem actual_B (ε : ℂ) (v : Fin c → ℂ) :
    withoutCore (fun j l => cross (b:=b) j * tilted ε 0 v l) =
      pivotY ε v := by
  funext q
  rcases q with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩
  · cases e <;> cases f <;> simp [withoutCore,cross,tilted,pivotY,addVec]
  · simp [withoutCore,cross,pivotY]
  · cases e <;> simp [withoutCore,cross,tilted,pivotY]

theorem actual_C (ε : ℂ) (u : Fin b → ℂ) :
    withoutCore (fun j l => tilted ε 0 u j * cross (b:=c) l) =
      pivotZ ε u := by
  funext q
  rcases q with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩
  · cases e <;> cases f <;> simp [withoutCore,cross,tilted,pivotZ,addVec]
  · cases f <;> simp [withoutCore,cross,tilted,pivotZ]
  · simp [withoutCore,cross,pivotZ]

#print axioms actual_A
#print axioms actual_B
#print axioms actual_C
end
end RectangularH3.G59
