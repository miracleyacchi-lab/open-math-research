import FourDirections30

namespace RectangularH3.ShortPencil.Steiner.Directed.Four
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {t : ℕ}

theorem four_cell_all (S : Submodule ℂ (I × J × Fin 4 → ℂ)) (a : I) (b : J)
    (p : Fin 4 ↪ Fin t) (h : ∀ i, cell a b (mark (p i)) ∈ S) :
    ∀ w, cell a b w ∈ S :=
  four_cell S a b (p.injective.ne (by decide : (0:Fin 4)≠1))
    (p.injective.ne (by decide : (0:Fin 4)≠2))
    (p.injective.ne (by decide : (0:Fin 4)≠3))
    (p.injective.ne (by decide : (1:Fin 4)≠2))
    (p.injective.ne (by decide : (1:Fin 4)≠3))
    (p.injective.ne (by decide : (2:Fin 4)≠3)) (h 0) (h 1) (h 2) (h 3)

omit [DecidableEq I] [DecidableEq J] in
theorem chain_step (S : Submodule ℂ (I × J × Fin 4 → ℂ)) (F : Fin 4 → I × J × Fin 4 → ℂ)
    (ab : F 0 + F 1 ∈ S) (bc : F 1 + F 2 ∈ S)
    (last : F 3 ∈ S) (any : (∃ i, i ≠ 3 ∧ F i ∈ S) ∨ (∑ i, F i) ∈ S) :
    ∀ i, F i ∈ S := by
  have center : F 1 ∈ S := by
    rcases any with ⟨i,hi,H⟩|H
    · fin_cases i
      · exact (S.add_mem_iff_right H).mp ab
      · exact H
      · exact (S.add_mem_iff_left H).mp bc
      · exact False.elim (hi rfl)
    · rw [Fin.sum_univ_four] at H
      have C := (S.add_mem_iff_right ab).mp ((S.add_mem_iff_left last).mp H)
      exact (S.add_mem_iff_left C).mp bc
  intro i
  fin_cases i
  · exact (S.add_mem_iff_left center).mp ab
  · exact center
  · exact (S.add_mem_iff_right center).mp bc
  · exact last

theorem four_chain (S : Submodule ℂ (I × J × Fin 4 → ℂ))
    (α : Fin 4 → I) (β : Fin 4 → J) (p : Fin 4 ↪ Fin t)
    (own : ∀ i, cell (α i) (β i) (mark (p i)) ∈ S)
    (ab : ∀ w, cell (α 0) (β 0) w + cell (α 1) (β 1) w ∈ S)
    (bc : ∀ w, cell (α 1) (β 1) w + cell (α 2) (β 2) w ∈ S)
    (cd : ∀ w, cell (α 2) (β 2) w + cell (α 3) (β 3) w ∈ S) :
    ∀ i w, cell (α i) (β i) w ∈ S := by
  intro i
  apply four_cell_all S _ _ p
  intro k
  let w := mark (p k)
  let F := fun j => cell (α j) (β j) w
  have HC : F 2 ∈ S := by
    unfold F w
    fin_cases k
    · exact (S.add_mem_iff_right ((S.add_mem_iff_right (own 0)).mp (ab _))).mp (bc _)
    · exact (S.add_mem_iff_right (own 1)).mp (bc _)
    · exact own 2
    · exact (S.add_mem_iff_left (own 3)).mp (cd _)
  exact chain_step S F (ab w) (bc w) ((S.add_mem_iff_right HC).mp (cd w))
    (.inl ⟨2,by decide,HC⟩) i

def turn (c : Fin 4) := Equiv.swap c 3

@[simp] theorem turn_end (c : Fin 4) : turn c 3=c := Equiv.swap_apply_right _ _

/-- Removing a different color in each limb allows a single common
product to finish at most four residual triples.  In this statement
the omitted fourth cell has already been paid by a four-chain. -/
theorem flexible_three (S : Submodule ℂ (I × J × Fin 4 → ℂ)) (c : Fin 4)
    (α : Fin 4 → I) (β : Fin 4 → J) (p : Fin 4 ↪ Fin t)
    (own : ∀ i, cell (α i) (β i) (mark (p i)) ∈ S)
    (paid : ∀ w, cell (α c) (β c) w ∈ S)
    (ab : ∀ w, cell (α (turn c 0)) (β (turn c 0)) w + cell (α (turn c 1)) (β (turn c 1)) w ∈ S)
    (bc : ∀ w, cell (α (turn c 1)) (β (turn c 1)) w + cell (α (turn c 2)) (β (turn c 2)) w ∈ S) :
    (∀ k, k≠c → (∑ i, cell (α i) (β i) (mark (p k))) ∈ S) ∧
    ((∑ i, cell (α i) (β i) (mark (p c))) ∈ S → ∀ i w, cell (α i) (β i) w ∈ S) := by
  have recover (k : Fin 4) (H : k≠c ∨ (∑ i, cell (α i) (β i) (mark (p k))) ∈ S) :
      ∀ i, cell (α i) (β i) (mark (p k)) ∈ S := by
    let F := fun j => cell (α (turn c j)) (β (turn c j)) (mark (p k))
    have last : F 3 ∈ S := by simpa only [F,turn_end] using paid (mark (p k))
    have any : (∃ i, i≠3 ∧ F i ∈ S) ∨ (∑ i, F i) ∈ S := by
      rcases H with H|H
      · obtain ⟨l,hl⟩ := (turn c).surjective k
        refine .inl ⟨l,fun e => H (by rw [←hl,e,turn_end]),?_⟩
        unfold F
        rw [hl]
        exact own k
      · right
        change (∑ i, (fun j => cell (α j) (β j) (mark (p k))) (turn c i)) ∈ S
        rw [Equiv.sum_comp (turn c) (fun j => cell (α j) (β j) (mark (p k)))]
        exact H
    intro i
    obtain ⟨l,rfl⟩ := (turn c).surjective i
    exact chain_step S F (ab _) (bc _) last any l
  refine ⟨fun k h => S.sum_mem (fun i _ => recover k (.inl h) i),?_⟩
  intro H i
  apply four_cell_all S _ _ p
  intro k
  by_cases h : k=c
  · subst k; exact recover c (.inr H) i
  · exact recover k (.inl h) i

#print axioms four_chain
#print axioms flexible_three
end
end RectangularH3.ShortPencil.Steiner.Directed.Four
