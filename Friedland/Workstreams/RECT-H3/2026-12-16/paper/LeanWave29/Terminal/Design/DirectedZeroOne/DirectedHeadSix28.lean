import DirectedPatch28

namespace RectangularH3.ShortPencil.Steiner.Directed.Six
open Skolem (Layer nx pv Low row row_diag)
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {n t : ℕ}

theorem filled_face (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin t → I) (β : Fin t → J) (f : Face (Fin t)) (hf : Good f)
    (ownL : ∀ u j, cell (α u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (β v) (moment v) ∈ S)
    (ownD : ∀ u x, cell (α u) (β u) x ∈ S)
    (prod : ∀ w, ten (two (α f.1) (α f.2.1)) (two (β f.2.1) (β f.2.2)) w ∈ S) :
    ∀ u v w, Arc f u v → cell (α u) (β v) w ∈ S := by
  intro u v w h
  let i := f.1
  let j := f.2.1
  let k := f.2.2
  have hij : i≠j := hf.1
  have hik : i≠k := hf.2.1
  have hjk : j≠k := hf.2.2
  have H (z : Fin 3 → ℂ) :
      cell (α i) (β j) z + cell (α i) (β k) z + cell (α j) (β k) z ∈ S := by
    apply (S.add_mem_iff_left (ownD j z)).mp
    convert prod z using 1
    funext p
    simp only [i,j,k,two,cell,ten,Pi.add_apply]
    ring
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply three_cell S _ _ hij hik hjk (ownL _ _) (ownR _ _) _ w
    exact (S.add_mem_iff_left (ownR _ k)).mp
      ((S.add_mem_iff_left (ownR _ k)).mp (H (moment k)))
  · apply three_cell S _ _ hik hij hjk.symm (ownL _ _) (ownR _ _) _ w
    exact (S.add_mem_iff_right (ownR _ j)).mp
      ((S.add_mem_iff_left (ownL j _)).mp (H (moment j)))
  · apply three_cell S _ _ hjk hij.symm hik.symm (ownL _ _) (ownR _ _) _ w
    exact (S.add_mem_iff_right (S.add_mem (ownL i _) (ownL i _))).mp (H (moment i))

theorem four_patch_clean [NeZero n] (x : Fin n) :
    (∃ l, Arc (faces l) (patch x 0) (patch x 4)) ∧
    (∃ l, Arc (faces l) (patch x 1) (patch x 3)) ∧
    (∃ l, Arc (faces l) (patch x 3) (patch x 5)) ∧
    (∃ l, Arc (faces l) (patch x 4) (patch x 2)) ∧
    (∃ l, Arc (faces l) (patch x 5) (patch x 1)) := by
  have hlo : row (low x) (low x)=low x := by rw [row_diag,if_pos (low_low x)]
  have hhi : row (high x) (high x)=low x := by rw [row_diag,if_neg (high_high x),mate_high]
  have hnelo : high x≠row (low x) (low x) := by rw [hlo]; exact (low_ne_high x x).symm
  have hnehi : high x≠row (high x) (high x) := by rw [hhi]; exact (low_ne_high x x).symm
  refine ⟨same (low x) (high x) 0 (low_ne_high x x),?_,?_,?_,
    same (high x) (low x) 1 (low_ne_high x x).symm⟩
  · exact (cross (low x) (high x) 1 hnelo).1
  · exact (cross (high x) (high x) 1 hnehi).2
  · exact (cross (low x) (high x) 2 hnelo).2

abbrev Label (n : ℕ) := FaceLabels n ⊕ (Fin n × Fin 4)

def headX (A : Point n ≃ Fin t) (α : Fin t → I) : Label n → I → ℂ
  | .inl l => two (α (A (faces l).1)) (α (A (faces l).2.1))
  | .inr (l,j) => patchX α (A ∘ patch l) j

def headY (A : Point n ≃ Fin t) (β : Fin t → J) : Label n → J → ℂ
  | .inl l => two (β (A (faces l).2.1)) (β (A (faces l).2.2))
  | .inr (l,j) => patchY β (A ∘ patch l) j

theorem full_head [NeZero n] (A : Point n ≃ Fin t)
    (S : Submodule ℂ (I × J × Fin 3 → ℂ)) (α : Fin t → I) (β : Fin t → J)
    (ownL : ∀ u j, cell (α u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (β v) (moment v) ∈ S)
    (ownD : ∀ u x, cell (α u) (β u) x ∈ S)
    (prod : ∀ l w, ten (headX A α l) (headY A β l) w ∈ S) :
    ∀ u v w, cell (α u) (β v) w ∈ S := by
  have face_cell {u v : Point n} (h : ∃ l, Arc (faces l) u v) (w : Fin 3 → ℂ) :
      cell (α (A u)) (β (A v)) w ∈ S := by
    obtain ⟨l,hl⟩ := h
    exact filled_face S α β (transport A (faces l)) (good_map A.injective (faces_good l))
      ownL ownR ownD (prod (.inl l)) _ _ w (arc_map A hl)
  intro u v w
  by_cases hv : u=v
  · subst v; exact ownD _ _
  rcases classify (A.symm u) (A.symm v) (A.symm.injective.ne hv) with h|⟨l,i,j,h₁,h₂,hh⟩
  · simpa only [Equiv.apply_symm_apply] using face_cell h w
  · let p : Fin 6 ↪ Fin t := ⟨A ∘ patch l,A.injective.comp (patch_inj l)⟩
    obtain ⟨h04,h13,h35,h42,h51⟩ := four_patch_clean l
    have H := patch_recover S α β p (fun _ _ => ownL _ _) (fun _ _ => ownR _ _)
      (fun _ => ownD _) (face_cell h04) (face_cell h13) (face_cell h35)
      (face_cell h42) (face_cell h51) (fun i => prod (.inr (l,i))) i j hh w
    have eu : p i=u := by change A (patch l i)=u; rw [←h₁,Equiv.apply_symm_apply]
    have ev : p j=v := by change A (patch l j)=v; rw [←h₂,Equiv.apply_symm_apply]
    simpa only [eu,ev] using H

#print axioms four_patch_clean
#print axioms full_head
end
end RectangularH3.ShortPencil.Steiner.Directed.Six
