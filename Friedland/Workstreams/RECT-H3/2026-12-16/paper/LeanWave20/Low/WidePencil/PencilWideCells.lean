import PencilWideLocal

namespace RectangularH3.ShortPencil.Wide
noncomputable section
variable {s d m k : ℕ}

theorem all_wide_cells (hs : 0<s)
    (S : Submodule ℂ (Axis s d × ColAxis s d m k × Bool → ℂ))
    (ownL : ∀ u (j : ColAxis s d m k), cell (.inl u) j (pencil u) ∈ S)
    (ownR : ∀ (i : Axis s d) v, cell i (.inl (.inl v)) (pencil v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl (.inl u)) w ∈ S)
    (outside : ∀ i w, ten (xx i) (yy i) w ∈ S) :
    ∀ (i : Axis s d) (j : ColAxis s d m k) w, cell i j w ∈ S := by
  have pair (u v : Head s) (j j' : Extra m k) (hne : u ≠ v)
      (H : ∀ w, cell (.inl u) (.inr j) w + cell (.inl v) (.inr j') w ∈ S)
      (w : Bool → ℂ) :
      cell (.inl u) (.inr j) w ∈ S ∧ cell (.inl v) (.inr j') w ∈ S := by
    have hu : cell (.inl u) (.inr j) (pencil v) ∈ S :=
      (S.add_mem_iff_left (ownL v _)).mp (H (pencil v))
    have hv : cell (.inl v) (.inr j') (pencil u) ∈ S :=
      (S.add_mem_iff_right (ownL u _)).mp (H (pencil u))
    exact ⟨cell_two S _ _ hne (ownL u _) hu w, cell_two S _ _ hne.symm (ownL v _) hv w⟩
  have restCell (j : Extra m k) (u : Head s) (h : u ≠ missing s (turn j)) (w : Bool → ℂ) :
      cell (.inl u) (.inr j) w ∈ S := by
    obtain ⟨l,hl⟩ := (duo_cases u (turn j)).resolve_left h
    have H := pair (duo s (turn j) l false) (duo s (turn j) l true) j j
      (duo_ne _ _ _) (fun w => by
        convert outside (.inr (.inr (.inl (l,j)))) w using 1
        funext p
        simp only [xx,yy,cell,ten,Pi.add_apply]
        ring) w
    rcases hl with rfl|rfl
    · exact H.1
    · exact H.2
  have hne : last s ≠ first s := by
    intro h
    have H := congrArg Fin.val h
    simp only [last,first] at H
    omega
  have tails (q : Fin m) (w : Bool → ℂ) :=
    pair (last s) (first s) (.inl (q,false)) (.inl (q,true)) hne (fun w => by
      have h := S.add_mem (restCell (.inl (q,true)) _ hne w)
        (restCell (.inl (q,false)) _ hne.symm w)
      apply (S.add_mem_iff_left h).mp
      convert outside (.inr (.inr (.inr (.inl q)))) w using 1
      funext p
      simp only [xx,yy,cell,ten,Pi.add_apply]
      ring) w
  rintro i (j|j) w
  · exact base_cells hs S ownL ownR ownD outside i j w
  rcases i with u|i
  · by_cases h : u = missing s (turn j)
    · subst u
      rcases j with ⟨q,b⟩|q
      · cases b
        · exact (tails q w).1
        · exact (tails q w).2
      · exact outside (.inr (.inr (.inr (.inr q)))) w
    · exact restCell j u h w
  · exact outside (.inr (.inl (i,j))) w

#print axioms all_wide_cells
end
end RectangularH3.ShortPencil.Wide
