import ExactG59
namespace RectangularH3.G59
noncomputable section
variable {b c : ℕ}

theorem actual_own (ε : ℂ) (u₀ u : Fin b → ℂ) (v₀ v : Fin c → ℂ) :
    withoutCore (fun j l =>
      Sum.elim u (fun _ => 0) j * tilted ε 0 v₀ l +
      tilted ε 0 u₀ j * Sum.elim v (fun _ => 0) l) =
      ownStrip u v := by
  funext q
  rcases q with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩
  · simp [withoutCore,ownStrip]
  · cases f <;> simp [withoutCore,ownStrip,tilted,addVec]
  · cases e <;> simp [withoutCore,ownStrip,tilted,addVec]

theorem local_old_C (u : Fin b → ℂ) (q : Bool → ℂ) :
    withoutCore (fun j l => Sum.elim u (fun _ => 0) j * Sum.elim
        (fun _ : Fin c => 0) q l) =
      ownStrip (fun j => u j * q false) 0 + strip (fun j => u j * q true) 0 := by
  funext q'
  rcases q' with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩
  · simp [withoutCore,ownStrip,strip]
  · cases f <;> simp [withoutCore,ownStrip,strip]
  · cases e <;> simp [withoutCore,ownStrip,strip]

theorem local_old_B (q : Bool → ℂ) (v : Fin c → ℂ) :
    withoutCore (fun j l => Sum.elim (fun _ : Fin b => 0) q j *
        Sum.elim v (fun _ => 0) l) =
      ownStrip 0 (fun l => q false * v l) + strip 0 (fun l => q true * v l) := by
  funext q'
  rcases q' with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩
  · simp [withoutCore,ownStrip,strip]
  · cases f <;> simp [withoutCore,ownStrip,strip]
  · cases e <;> simp [withoutCore,ownStrip,strip]

#print axioms actual_own
#print axioms local_old_C
#print axioms local_old_B
end
end RectangularH3.G59
