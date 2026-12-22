import X2CotypeFullOutOrbit1444

namespace RectangularH3.X2
open Matrix

/-- Independent native chart slots, with no free second-factor physical
coordinates: those are reconstructed by the cofactor chart. -/
inductive CotypeOwnerSlot1444 (B T J A D U E H V₁ V₂ V₃ : Type*)
  | slope : B ⊕ T → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | speed : B ⊕ T → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | third : (B ⊕ T) → J → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | w : B → A → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | wp : A → D → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | wc : A → H → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | outRest : B ⊕ T → U → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | rest : B ⊕ T → E → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | nxtCoef : V₁ → A → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | outCoef : V₂ → D ⊕ U → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | ownCoef : V₃ → E → CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃
  | anchor : CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃

variable {K B T J A D U E H V₁ V₂ V₃ N : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]

local notation "F" => (B ⊕ T)
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃

/-- The assignment acts only on the original basic physical labels and
never overwrites an extra site. The three target coefficient banks all
receive the same determinant compensation. -/
def cotypeOwnerAssignment1444 (π : Equiv.Perm B) (t : Slot → K) : Slot → K :=
  let p := Equiv.sumCongr π (Equiv.refl T)
  let d := ((1 : Matrix F F K).submatrix p.symm id).det⁻¹
  fun
  | .slope i => t (.slope (p.symm i))
  | .speed i => t (.speed (p.symm i))
  | .third i j => t (.third (p.symm i) j)
  | .w i j => t (.w (π.symm i) j)
  | .wp i j => t (.wp i j)
  | .wc i j => t (.wc i j)
  | .outRest i j => t (.outRest (p.symm i) j)
  | .rest i j => t (.rest (p.symm i) j)
  | .nxtCoef i j => d * t (.nxtCoef i j)
  | .outCoef i j => d * t (.outCoef i j)
  | .ownCoef i j => d * t (.ownCoef i j)
  | .anchor => t .anchor

def cotypeOwnerSource1444 (t : Slot → K) (star : T) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E) :
    Matrix F F K :=
  (cotypeFullOutSource1444 (cotypeBasicLift1444 (fun i j => t (.w i j)))
    (fun i j => t (.wp i j))
    (cotypeBasicCleared1419 (fun b => t (.slope (.inl b))) (t (.slope (.inr star))))
    (fun i j => t (.outRest i j)) (fun i j => t (.rest i j))).submatrix id e

def cotypeOwnerFrame1444 (t : Slot → K) (star : T) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K) : Matrix N F K :=
  (cotypeTarget1419 Next Out Own (fun i j => t (.nxtCoef i j))
    (fun i j => t (.outCoef i j)) (fun i j => t (.ownCoef i j))).submatrix id e *
      (cotypeOwnerSource1444 t star e).adjugate

/-- Same actual assigned point in the very same slot space, not a second
chart whose ambient pair banks could change under the label action. -/
theorem x2_cotype_owner_assignment_action1444 (t : Slot → K) (star : T)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (hs : ∀ b : B, t (.slope (.inl b)) ≠ t (.slope (.inr star)))
    (π : Equiv.Perm B) :
    let p := Equiv.sumCongr π (Equiv.refl T)
    let t' := cotypeOwnerAssignment1444 π t
    (cotypeOwnerSource1444 t star e).det ≠ 0 →
      (cotypeOwnerSource1444 t' star e).det ≠ 0 ∧
      cotypeOwnerFrame1444 t' star e Next Out Own =
        (cotypeOwnerFrame1444 t star e Next Out Own).submatrix id p.symm := by
  intro p t' h
  obtain ⟨_,hd,hJ⟩ := x2_cotype_full_out_orbit1444
    (fun b => t (.slope (.inl b))) (t (.slope (.inr star))) hs
    (fun i j => t (.w i j)) (fun i j => t (.wp i j))
    (fun i j => t (.outRest i j)) (fun i j => t (.rest i j))
    e Next Out Own (fun i j => t (.nxtCoef i j))
    (fun i j => t (.outCoef i j)) (fun i j => t (.ownCoef i j)) π
  exact ⟨hd h,hJ⟩

#print axioms x2_cotype_owner_assignment_action1444
end RectangularH3.X2
