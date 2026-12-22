import X2MixedNativeLocalWitness2253
import X2CotypeNativeGuard1444
namespace RectangularH3.X2
open Matrix
open scoped BigOperators

variable {K B T J A D U E H V₁ V₂ V₃ N : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
local notation "F" => (B ⊕ T)
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃

/-- The actual source cofactor on the mixed raw chart. None retains the
literal anchor (and never requires an inhabitant of the extra type). -/
def x2MixedOwnerSource0338 (t : Slot→K) (star : Option T) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E) :
    Matrix F F K :=
  (cotypeFullOutSource1444 (cotypeBasicLift1444 (fun b j => t (.w b j)))
    (fun i j => t (.wp i j))
    (cotypeBasicCleared1419 (fun b => t (.slope (.inl b)))
      (star.elim (t .anchor) (fun j => t (.slope (.inr j)))))
    (fun i j => t (.outRest i j)) (fun i j => t (.rest i j))).submatrix id e

theorem x2_mixed_owner_assignment_action0338 (t : Slot→K) (star : Option T)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (hs : ∀ b : B, t (.slope (.inl b))≠star.elim (t .anchor) (fun j=>t (.slope (.inr j))))
    (π : Equiv.Perm B) :
    let p := Equiv.sumCongr π (Equiv.refl T)
    let t' := cotypeOwnerAssignment1444 π t
    (x2MixedOwnerSource0338 t star e).det≠0 →
      (x2MixedOwnerSource0338 t' star e).det≠0 ∧
      cotypeMixedOwnerFrame2253 t' star e Next Out Own =
        (cotypeMixedOwnerFrame2253 t star e Next Out Own).submatrix id p.symm := by
  intro p t' h
  have hAnc : star.elim (t' .anchor) (fun j=>t' (.slope (.inr j))) =
      star.elim (t .anchor) (fun j=>t (.slope (.inr j))) := by cases star <;> rfl
  obtain ⟨_,hd,hJ⟩ := x2_cotype_full_out_orbit1444
    (fun b => t (.slope (.inl b))) (star.elim (t .anchor) (fun j=>t (.slope (.inr j)))) hs
    (fun i j => t (.w i j)) (fun i j => t (.wp i j))
    (fun i j => t (.outRest i j)) (fun i j => t (.rest i j))
    e Next Out Own (fun i j => t (.nxtCoef i j)) (fun i j => t (.outCoef i j))
    (fun i j => t (.ownCoef i j)) π
  cases star
  · exact ⟨hd h,hJ⟩
  · exact ⟨hd h,hJ⟩

#print axioms x2_mixed_owner_assignment_action0338
end RectangularH3.X2
