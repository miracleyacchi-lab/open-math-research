import PencilSteinerStrip
import PencilSteinerAssembly

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

abbrev Outside (d k : ℕ) := Out d ⊕ Fin k

def turn {d k : ℕ} : Outside d k → Fin 3
  | .inl (_,m) => m
  | .inr _ => 0

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {d s k : ℕ}

theorem expanded_strip (hs : 0<s) (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin (3*s+1) → I) (β : Outside d k → J)
    (own : ∀ i j, cell (α i) (β j) (moment i)∈S)
    (prod : ∀ (j : Outside d k) (q : Fin s) (b : Bool) w,
      ten (two (α (cut s (turn j) q (lo b))) (α (cut s (turn j) q (hi b)))) (e (β j)) w ∈ S)
    (cross : ∀ k b w,
      ten (two (α (skip s (lo b))) (α (skip s (hi b))))
        (two (β (.inl (k,lo b))) (β (.inl (k,hi b)))) w∈S)
    (tail : ∀ j w, cell (α (skip s 0)) (β (.inr j)) w ∈ S) :
    ∀ i j w, cell (α i) (β j) w∈S := by
  have part (j : Outside d k) (i : Fin (3*s+1)) (h : i≠skip s (turn j)) (w : Fin 3 → ℂ) :
      cell (α i) (β j) w∈S := by
    obtain ⟨q,p,rfl⟩ := cut_cover hs (turn j) _ h
    apply chain_all S (fun p => α (cut s (turn j) q p)) (fun _ => β j) (fun p => cut s (turn j) q p)
      (fun i j h => by by_contra! hne; exact cut_ne _ _ _ _ hne h) (fun _ => own _ _) _ p
    intro b w
    convert prod j q b w using 1
    funext p
    simp only [two,cell,ten,Pi.add_apply]
    ring
  have diagonal (k : Fin d) (m : Fin 3) (w : Fin 3 → ℂ) :
      cell (α (skip s m)) (β (.inl (k,m))) w ∈ S := by
    apply chain_all S (fun i => α (skip s i)) (fun i => β (.inl (k,i))) (skip s)
      (fun i j h => by by_contra! hne; exact skip_ne hs _ _ hne h) (fun _ => own _ _) _ m
    intro b w
    have h := S.add_mem
      (part (.inl (k,hi b)) (skip s (lo b)) (skip_ne hs _ _ (lo_ne_hi b)) w)
      (part (.inl (k,lo b)) (skip s (hi b)) (skip_ne hs _ _ (lo_ne_hi b).symm) w)
    apply (S.add_mem_iff_left h).mp
    convert cross k b w using 1
    funext p
    simp only [two,cell,ten,Pi.add_apply]
    ring
  intro i j w
  by_cases h : i=skip s (turn j)
  · subst i
    rcases j with ⟨i,m⟩|j
    · exact diagonal i m w
    · exact tail j w
  · exact part j i h w

#print axioms expanded_strip
end
end RectangularH3.ShortPencil.Steiner
