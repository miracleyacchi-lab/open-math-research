import ContactCoordinate

namespace RectangularH3.Contact

variable {K A B T : Type*} [Field K] [DecidableEq A] [DecidableEq B]

def selectedRadial (d : T ↪ A) (e : T ↪ B) (i : T) : A × B → K :=
  fun (a,b) => if a = d i ∧ b = e i then 1 else 0

theorem selectedRadial_span_offdiag (d : T ↪ A) (e : T ↪ B)
    (w : A × B → K)
    (hw : w ∈ Submodule.span K (Set.range (selectedRadial d e))) :
    ∀ a b, (∀ i, a ≠ d i ∨ b ≠ e i) → w (a,b) = 0 := by
  intro a b h
  refine Submodule.span_induction (p := fun w _ => w (a,b) = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨i,rfl⟩
    rcases h i with hi|hi <;> simp [selectedRadial,hi]
  · rfl
  · intro u v _ _ hu hv
    simp [hu,hv]
  · intro c u _ hu
    simp [hu]

#print axioms selectedRadial_span_offdiag

theorem coordinate_direct_mod_selected_radials [Fintype A] [Fintype B] [Fintype T]
    (d : T ↪ A) (e : T ↪ B) (u : T → A → K) (v : T → B → K)
    (hk : ∀ i j : T, conormalTest (crossCoordConormal d e i)
      (fullLift d e i (u i) (v i)) j = 0)
    (hdiag : ∀ i, u i (d i) = 0 ∧ v i (e i) = 0)
    (h : (∑ k, fullLift d e k (u k) (v k)) ∈
      Submodule.span K (Set.range (selectedRadial d e))) :
    u = 0 ∧ v = 0 :=
  coordinate_conormal_direct d e u v hk hdiag (selectedRadial_span_offdiag d e _ h)

#print axioms coordinate_direct_mod_selected_radials
end RectangularH3.Contact
