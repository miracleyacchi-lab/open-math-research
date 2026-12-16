import ShortJoint

/-! Exact row operation for G59 in the moving corner basis. The owner
zeroth added direction is its actual sloping factor (1,t_i); the other
direction is (0,1). The core is discarded in this identity. -/
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {b c : ℕ}
abbrev CornerRow (b c : ℕ) := (Bool × Bool) ⊕ ((Fin b × Bool) ⊕ (Bool × Fin c))
def addVec (d : ℂ) (e : Bool) : ℂ := if e then d else 1

def radial (ε dt ds : ℂ) (u : Fin b → ℂ) (v : Fin c → ℂ) :
    CornerRow b c → ℂ
  | .inl (e,f) => addVec dt e * addVec ds f
  | .inr (.inl (j,f)) => ε * u j * addVec ds f
  | .inr (.inr (e,l)) => ε * v l * addVec dt e

def pivotY (ε : ℂ) (v : Fin c → ℂ) : CornerRow b c → ℂ
  | .inl (e,f) => if e && !f then 1 else 0
  | .inr (.inl _) => 0
  | .inr (.inr (e,l)) => if e then ε * v l else 0

def pivotZ (ε : ℂ) (u : Fin b → ℂ) : CornerRow b c → ℂ
  | .inl (e,f) => if !e && f then 1 else 0
  | .inr (.inl (j,f)) => if f then ε * u j else 0
  | .inr (.inr _) => 0

def normalized (ε dt ds : ℂ) (u₀ u : Fin b → ℂ) (v₀ v : Fin c → ℂ) (q : CornerRow b c) : ℂ :=
  (radial ε dt ds u v q - radial ε 0 0 u₀ v₀ q -
    dt * pivotY ε v₀ q - ds * pivotZ ε u₀ q) / (dt * ds)

def quotStrip (ε dt ds : ℂ) (u₀ u : Fin b → ℂ) (v₀ v : Fin c → ℂ) :
    CornerRow b c → ℂ
  | .inl (e,f) => if e && f then 1 else 0
  | .inr (.inl (j,f)) => if f then ε * (u j - u₀ j) / dt else 0
  | .inr (.inr (e,l)) => if e then ε * (v l - v₀ l) / ds else 0

/-- The row-normalized columns, after subtracting own strip directions,
are equal to the corner (1,1) and the two exact difference quotients.
The missing own-strip coordinates are sent to zero by the projection. -/
theorem normalized_quot (ε dt ds : ℂ) (ht : dt ≠ 0) (hs : ds ≠ 0)
    (u₀ u : Fin b → ℂ) (v₀ v : Fin c → ℂ) (q : CornerRow b c) :
    (match q with
    | .inr (.inl (_,false)) => 0
    | .inr (.inr (false,_)) => 0
    | _ => normalized ε dt ds u₀ u v₀ v q) = quotStrip ε dt ds u₀ u v₀ v q := by
  rcases q with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩
  · cases e <;> cases f <;> simp [normalized,quotStrip,radial,pivotY,pivotZ,addVec,ht,hs]
  · cases f <;> simp [normalized,quotStrip,radial,pivotY,pivotZ,addVec]
    field_simp
  · cases e <;> simp [normalized,quotStrip,radial,pivotY,pivotZ,addVec]
    field_simp

theorem derivative {J : Type*} [Fintype J] (ε : ℂ) (he : ε ≠ 0)
    (dt ds d : J → ℂ) (hd : ∑ j, d j = 0)
    (u₀ : Fin b → ℂ) (v₀ : Fin c → ℂ) (u : J → Fin b → ℂ) (v : J → Fin c → ℂ) :
    ∀ q, (∑ j, d j * quotStrip ε (dt j) (ds j) u₀ (u j) v₀ (v j) q) / ε =
    match q with
    | .inl _ => 0
    | .inr (.inl (i,e)) => if e then ∑ j, d j * ((u j i - u₀ i) / dt j) else 0
    | .inr (.inr (e,i)) => if e then ∑ j, d j * ((v j i - v₀ i) / ds j) else 0 := by
  rintro (⟨e,f⟩ | ⟨i,e⟩ | ⟨e,i⟩)
  · cases e <;> cases f <;> simp [quotStrip,hd]
  · cases e
    · simp [quotStrip]
    · simp only [quotStrip,↓reduceIte, mul_div_assoc]
      simp_rw [← mul_div_assoc, mul_left_comm (d _) ε, mul_div_assoc ε]
      rw [← Finset.mul_sum,mul_div_cancel_left₀ _ he]
  · cases e
    · simp [quotStrip]
    · simp only [quotStrip,↓reduceIte,mul_div_assoc]
      simp_rw [← mul_div_assoc, mul_left_comm (d _) ε, mul_div_assoc ε]
      rw [← Finset.mul_sum,mul_div_cancel_left₀ _ he]

#print axioms normalized_quot
#print axioms derivative
end
end RectangularH3.G59
