import PencilSteinerExpandedStrip

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

def selectTurn {d p : ℕ} (v : Fin p → Fin 3) : Outside d p → Fin 3
  | .inl (_,k) => k
  | .inr j => v j

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {d s p : ℕ}

/-- The known part of a strip lets the omitted heads on leftover columns
depend on their position. Complete groups of three are unchanged. -/
theorem flexible_strip (hs : 0<s) (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin (3*s+1) → I) (β : Outside d p → J) (v : Fin p → Fin 3)
    (own : ∀ i j, cell (α i) (β j) (moment i)∈S)
    (prod : ∀ (j : Outside d p) (q : Fin s) (b : Bool) w,
      ten (two (α (cut s (selectTurn v j) q (lo b))) (α (cut s (selectTurn v j) q (hi b))))
        (e (β j)) w ∈ S)
    (cross : ∀ k b w,
      ten (two (α (skip s (lo b))) (α (skip s (hi b))))
        (two (β (.inl (k,lo b))) (β (.inl (k,hi b)))) w∈S) :
    (∀ i j w, i≠skip s (selectTurn v j) → cell (α i) (β j) w∈S) ∧
    (∀ i k m w, cell (α i) (β (.inl (k,m))) w∈S) := by
  have part (i : Fin (3*s+1)) (j : Outside d p) (w : Fin 3 → ℂ)
      (h : i≠skip s (selectTurn v j)) : cell (α i) (β j) w∈S := by
    obtain ⟨q,p',rfl⟩ := cut_cover hs (selectTurn v j) _ h
    apply chain_all S (fun p' => α (cut s (selectTurn v j) q p')) (fun _ => β j)
      (fun p' => cut s (selectTurn v j) q p')
      (fun i j h => by by_contra! hne; exact cut_ne _ _ _ _ hne h) (fun _ => own _ _) _ p'
    intro b w
    convert prod j q b w using 1
    funext p
    simp only [two,cell,ten,Pi.add_apply]
    ring
  refine ⟨part,?_⟩
  intro i k m w
  by_cases hi : i=skip s m
  · subst i
    apply chain_all S (fun i => α (skip s i)) (fun i => β (.inl (k,i))) (skip s)
      (fun i j h => by by_contra! hne; exact skip_ne hs _ _ hne h) (fun _ => own _ _) _ m
    intro b w
    have h := S.add_mem
      (part (skip s (lo b)) (.inl (k,hi b)) w (skip_ne hs _ _ (lo_ne_hi b)))
      (part (skip s (hi b)) (.inl (k,lo b)) w (skip_ne hs _ _ (lo_ne_hi b).symm))
    apply (S.add_mem_iff_left h).mp
    convert cross k b w using 1
    funext p
    simp only [two,cell,ten,Pi.add_apply]
    ring
  · exact part i (.inl (k,m)) w hi

#print axioms flexible_strip
end
end RectangularH3.ShortPencil.Steiner
