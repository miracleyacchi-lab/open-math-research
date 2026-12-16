import FourChain30
import FourCyclic30

/-! In an ordinary exterior limb of t=4s+3 owners use s quadruples,
with a selected color as one member of the first quadruple. The three
unpaid nodes are the other colors. Their two links leave one scalar. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Four
noncomputable section

variable {n : ℕ} {I J : Type*} [DecidableEq I] [DecidableEq J]

def base (n : ℕ) : Fin 4 ↪ Point n where
  toFun i := ⟨i.val,by unfold size; omega⟩
  inj' _ _ h := Fin.ext (congrArg (fun i : Point n => i.val) h)

def chunk (c : Fin 4) (q : Fin (n+1)) : Fin 4 ↪ Point n where
  toFun i := ⟨if q.val=0 ∧ i.val=0 then c.val else 4*q.val+3+i.val,by unfold size; split <;> omega⟩
  inj' i j h := by
    have H := congrArg Fin.val h
    dsimp at H
    split_ifs at H <;> exact Fin.ext (by omega)

theorem chunk_zero (n : ℕ) (c : Fin 4) :
    chunk c (0:Fin (n+1)) 0=base n c := by
  apply Fin.ext
  change (if (0:ℕ)=0 ∧ (0:ℕ)=0 then c.val else 4*0+3+0)=c.val
  rw [if_pos ⟨rfl,rfl⟩]

theorem cover (c : Fin 4) (x : Point n) :
    (∃ q k, x=chunk c q k) ∨ (∃ j, x=base n j) := by
  by_cases h : x.val < 4
  · exact .inr ⟨⟨x.val,h⟩,rfl⟩
  · have hx : x.val < 4*(n+1)+3 := x.isLt
    refine .inl ⟨⟨(x.val-3)/4,by omega⟩,⟨(x.val-3)%4,by omega⟩,Fin.ext ?_⟩
    change x.val = if (x.val-3)/4=0 ∧ (x.val-3)%4=0 then c.val
      else 4*((x.val-3)/4)+3+(x.val-3)%4
    split <;> omega

abbrev Piece (n : ℕ) := (Fin (n+1) × Fin 3) ⊕ Bool

def src (c : Fin 4) : Piece n → Point n
  | .inl (q,i) => chunk c q i.castSucc
  | .inr b => base n (turn c (lo b).castSucc)

def dst (c : Fin 4) : Piece n → Point n
  | .inl (q,i) => chunk c q i.succ
  | .inr b => base n (turn c (hi b).castSucc)

theorem strip (S : Submodule ℂ (I × J × Fin 4 → ℂ)) (c : Fin 4)
    (α : Point n → I) (β : Point n → J)
    (own : ∀ i, cell (α i) (β i) (mark i) ∈ S)
    (link : ∀ (l : Piece n) w, cell (α (src c l)) (β (src c l)) w +
      cell (α (dst c l)) (β (dst c l)) w ∈ S) :
    (∀ k, k≠c → (∑ i, cell (α (base n i)) (β (base n i)) (mark (base n k))) ∈ S) ∧
    ((∑ i, cell (α (base n i)) (β (base n i)) (mark (base n c))) ∈ S →
      ∀ i w, cell (α i) (β i) w ∈ S) := by
  have blocks (q : Fin (n+1)) := four_chain S (α ∘ chunk c q) (β ∘ chunk c q) (chunk c q)
    (fun _ => own _) (link (.inl (q,0))) (link (.inl (q,1))) (link (.inl (q,2)))
  have paid (w) : cell (α (base n c)) (β (base n c)) w ∈ S := by
    rw [←chunk_zero]
    exact blocks 0 0 w
  have R := flexible_three S c (α ∘ base n) (β ∘ base n) (base n)
    (fun i => own _) paid (link (.inr false)) (link (.inr true))
  refine ⟨R.1,?_⟩
  intro H i w
  rcases cover c i with ⟨q,k,rfl⟩|⟨j,rfl⟩
  · exact blocks q k w
  · exact R.2 H j w

#print axioms cover
#print axioms strip
end
end RectangularH3.ShortPencil.Steiner.Directed.Four
