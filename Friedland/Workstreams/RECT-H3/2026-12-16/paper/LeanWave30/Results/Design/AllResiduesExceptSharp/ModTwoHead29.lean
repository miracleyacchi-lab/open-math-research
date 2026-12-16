import ModTwoBase29
import ModTwoPatch29
import ModTwoCross29

namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
noncomputable section

variable {I J : Type} [DecidableEq I] [DecidableEq J] {n : ℕ}

abbrev Added (n : ℕ) := Fin 4 ⊕ (Fin n × Bool × Bool)

def addedX (α : Fin (t n) → I) : Added n → I → ℂ
  | .inl k => patchX (α ∘ node n) k
  | .inr (q,false,b) => two (α (tail n q (lo b))) (α (tail n q (hi b)))
  | .inr (_,true,_) => two (α (node n 3)) (α (node n 4))

def addedY (β : Fin (t n) → J) : Added n → J → ℂ
  | .inl k => patchY (β ∘ node n) k
  | .inr (_,false,_) => two (β (node n 3)) (β (node n 4))
  | .inr (q,true,b) => two (β (tail n q (lo b))) (β (tail n q (hi b)))

def Unpaid (i j : Fin (t n)) := i=node n 4 ∧ (j=node n 1 ∨ j=node n 2)

/-- Every non-reserved head cell is full already, in a common ambient
submodule. No marked row outside the patch is needed for the patch. -/
theorem head_except_two (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin (t n) → I) (β : Fin (t n) → J)
    (left : ∀ i j, cell (α i) j (moment i) ∈ S)
    (right : ∀ i j, cell i (β j) (moment j) ∈ S)
    (diag : ∀ i w, cell (α i) (β i) w ∈ S)
    (past : ∀ i j w, cell (α (old n i)) (β (old n j)) w ∈ S)
    (prod : ∀ l w, ten (addedX α l) (addedY β l) w ∈ S) :
    ∀ i j, ¬ Unpaid i j → ∀ w, cell (α i) (β j) w ∈ S := by
  have before (i j : Fin 5) (hi : i.val<3) (hj : j.val<3) (w) :
      cell (α (node n i)) (β (node n j)) w ∈ S := by
    obtain ⟨u,hu⟩ := early_old (n:=n) hi
    obtain ⟨v,hv⟩ := early_old (n:=n) hj
    rw [hu,hv]
    exact past u v w
  have patch := recover_patch S (α ∘ node n) (β ∘ node n) (node n)
    (fun _ _ => left _ _) (fun _ _ => right _ _) (fun _ => diag _)
    (fun j w => by
      by_cases h : j.val<3
      · exact .inl (before 2 j (by decide) h w)
      · exact .inr (by omega))
    (fun l => prod (.inl l))
  have h34 : node n 3≠node n 4 := (node n).injective.ne (by decide)
  intro i j h w
  rcases unpack_tail i with ⟨i,rfl⟩|⟨i,k,rfl⟩ <;>
    rcases unpack_tail j with ⟨j,rfl⟩|⟨j,l,rfl⟩
  · by_cases he : i=j
    · subst j; exact diag _ w
    by_cases hb : i.val<3 ∧ j.val<3
    · exact before i j hb.1 hb.2 w
    apply patch i j _ w
    refine ⟨he,by omega,?_⟩
    rintro ⟨rfl,rfl|rfl⟩
    · exact h ⟨rfl,.inl rfl⟩
    · exact h ⟨rfl,.inr rfl⟩
  · have H := reverse_block S α β (tail n j) (fun r => tail_ne j r 3)
      (fun r => tail_ne j r 4) h34 left right (fun b => prod (.inr (j,true,b))) l w
    rcases (show i.val<3 ∨ i=3 ∨ i=4 by omega) with hi|rfl|rfl
    · obtain ⟨u,hu⟩ := early_old (n:=n) hi
      rw [hu]
      exact past u (Bose.pos j.succ l) w
    · exact H.1
    · exact H.2
  · have H := cross_block S α β (tail n i) (fun r => tail_ne i r 3)
      (fun r => tail_ne i r 4) h34 left right (fun b => prod (.inr (i,false,b))) k w
    rcases (show j.val<3 ∨ j=3 ∨ j=4 by omega) with hj|rfl|rfl
    · obtain ⟨v,hv⟩ := early_old (n:=n) hj
      rw [hv]
      exact past (Bose.pos i.succ k) v w
    · exact H.1
    · exact H.2
  · exact past (Bose.pos i.succ k) (Bose.pos j.succ l) w

#print axioms head_except_two
end
end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
