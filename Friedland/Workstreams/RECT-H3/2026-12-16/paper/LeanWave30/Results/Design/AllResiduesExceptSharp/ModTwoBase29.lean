import DirectedHeadSix28
import BoseGrid25

namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
noncomputable section

variable {I J : Type} [DecidableEq I] [DecidableEq J] {n : ℕ}

/-- Full old heads for both parities; all exterior labels have the same
coordinate type, so they can be reused in the enlarged head. -/
theorem old_head {s : ℕ} (hs : 0<s) (α : Fin (3*s) → I) (β : Fin (3*s) → J) :
    ∃ (K : Type) (_ : Fintype K) (x : K → I → ℂ) (y : K → J → ℂ),
      3*Fintype.card K = 3*s*(3*s-1) ∧
      ∀ S : Submodule ℂ (I × J × Fin 3 → ℂ),
        (∀ i j, cell (α i) j (moment i) ∈ S) →
        (∀ i j, cell i (β j) (moment j) ∈ S) →
        (∀ i w, cell (α i) (β i) w ∈ S) →
        (∀ l w, ten (x l) (y l) w ∈ S) →
        ∀ i j w, cell (α i) (β j) w ∈ S := by
  rcases (show (∃ m, s=2*m+1) ∨ (∃ m, s=2*m) from by
    by_cases h : s%2=1
    · exact .inl ⟨s/2,by omega⟩
    · exact .inr ⟨s/2,by omega⟩) with ⟨m,rfl⟩|⟨m,rfl⟩
  · obtain ⟨k,⟨D⟩⟩ := Bose.design m
    refine ⟨Fin k × Bool,inferInstance,fun l => lineX D α l.1 l.2,
      fun l => lineY D β l.1,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm k 2]
      exact D.budget
    · intro S left right diag prod
      exact Steiner.full_head D S α β left right diag (fun i j => prod (i,j))
  · let : NeZero m := ⟨by omega⟩
    let A : Six.Point m ≃ Fin (3*(2*m)) := Fintype.equivFinOfCardEq (Six.card_points m)
    refine ⟨Six.Label m,inferInstance,Six.headX A α,Six.headY A β,?_,?_⟩
    · simpa only [Six.Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm 4 m]
        using Six.total_budget (show 0<m by omega)
    · intro S left right diag prod
      exact Six.full_head A S α β left right diag prod

abbrev t (n : ℕ) := 3*(n+1)+2

def old (n : ℕ) : Fin (3*(n+1)) ↪ Fin (t n) where
  toFun i := ⟨i.val,by unfold t; omega⟩
  inj' _ _ h := Fin.ext (congrArg (fun i : Fin (t n) => i.val) h)

def node (n : ℕ) : Fin 5 ↪ Fin (t n) where
  toFun i := ⟨if i.val<3 then i.val else 3*n+i.val,by unfold t; split <;> omega⟩
  inj' i j h := by
    have H := congrArg Fin.val h
    dsimp at H
    split_ifs at H <;> exact Fin.ext (by omega)

def tail (n : ℕ) (j : Fin n) : Fin 3 ↪ Fin (t n) where
  toFun i := old n (Bose.pos j.succ i)
  inj' _ _ h := Bose.pos_inj j.succ ((old n).injective h)

theorem tail_ne (j : Fin n) (i : Fin 3) (k : Fin 5) : tail n j i ≠ node n k := by
  intro h
  have H := congrArg Fin.val h
  change 3*(j.val+1)+i.val = (if k.val<3 then k.val else 3*n+k.val) at H
  split at H <;> omega

theorem unpack (i : Fin (t n)) :
    (∃ j, i=old n j) ∨ i=node n 3 ∨ i=node n 4 := by
  have hi : i.val < 3*(n+1)+2 := i.isLt
  by_cases h : i.val < 3*(n+1)
  · exact .inl ⟨⟨i.val,h⟩,rfl⟩
  · right
    have h3 : (node n 3).val=3*n+3 := rfl
    have h4 : (node n 4).val=3*n+4 := rfl
    omega

theorem unpack_tail (i : Fin (t n)) :
    (∃ j, i=node n j) ∨ (∃ j k, i=tail n j k) := by
  rcases unpack i with ⟨j,rfl⟩|rfl|rfl
  · obtain ⟨q,k,rfl⟩ := Bose.pos_cover j
    cases q using Fin.cases with
    | zero =>
      left
      refine ⟨⟨k.val,by omega⟩,Fin.ext ?_⟩
      change 3*0+k.val=if k.val<3 then k.val else 3*n+k.val
      rw [if_pos k.isLt]
      omega
    | succ q => exact .inr ⟨q,k,rfl⟩
  · exact .inl ⟨3,rfl⟩
  · exact .inl ⟨4,rfl⟩

theorem early_old {i : Fin 5} (h : i.val < 3) : ∃ j, node n i=old n j := by
  refine ⟨⟨i.val,by omega⟩,Fin.ext ?_⟩
  change (if i.val<3 then i.val else 3*n+i.val)=i.val
  rw [if_pos h]

#print axioms old_head
#print axioms unpack_tail
end
end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
