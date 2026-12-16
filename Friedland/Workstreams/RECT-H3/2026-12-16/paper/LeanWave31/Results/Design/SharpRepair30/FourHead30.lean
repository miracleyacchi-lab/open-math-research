import FourDirections30
import FourCyclic30

/-! A cyclic four-plane head. The two signed products on every translate
of {0,1}×{4k+2,4k+4} cover the first 4s differences, k=0,…,s−1.
The translate of {0,2}×{4s+1,1} then costs just one label and covers
the remaining two differences. This avoids a special core, roots of
unity and finite determinants. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Four
noncomputable section
variable {I J : Type*} [DecidableEq I] [DecidableEq J] {n : ℕ}

abbrev Labels (n : ℕ) := (Point n × Fin (n+1) × Bool) ⊕ Point n

def headX (α : Point n → I) : Labels n → I → ℂ
  | .inl (i,_,z) => sign (α i) (α (move i 1)) z
  | .inr i => two (α i) (α (move i 2))

def headY (β : Point n → J) : Labels n → J → ℂ
  | .inl (i,k,z) => sign (β (move i (4*k.val+2))) (β (move i (4*k.val+4))) z
  | .inr i => two (β (move i (4*(n+1)+1))) (β (move i 1))

theorem number (n : ℕ) : 2*Fintype.card (Labels n) = size n*(size n-1) := by
  simp only [Labels,Point,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  unfold size
  rw [show 4*(n+1)+3-1=4*(n+1)+2 by omega]
  ring

theorem full_head (S : Submodule ℂ (I × J × Fin 4 → ℂ)) (α : Point n → I) (β : Point n → J)
    (left : ∀ i j, cell (α i) j (mark i) ∈ S)
    (right : ∀ i j, cell i (β j) (mark j) ∈ S)
    (diag : ∀ i w, cell (α i) (β i) w ∈ S)
    (prod : ∀ l w, ten (headX α l) (headY β l) w ∈ S) :
    ∀ i j w, cell (α i) (β j) w ∈ S := by
  let P (i j : Point n) := ∀ w, cell (α i) (β j) w ∈ S
  have front : ∀ i d, 0<d → d≤4*(n+1) → P i (move i d) := by
    apply cover_intervals P
    intro i k
    have h1 : 1 < size n := by unfold size; omega
    have h2 : 4*k.val+2 < size n := by unfold size; omega
    have h4 : 4*k.val+4 < size n := by unfold size; omega
    exact rectangle S α β (stay_ne i (by omega) h1) (stay_ne i (by omega) h2)
      (stay_ne i (by omega) h4) (move_ne i (by omega : 1<4*k.val+2) h2)
      (move_ne i (by omega : 1<4*k.val+4) h4)
      (move_ne i (by omega : 4*k.val+2<4*k.val+4) h4)
      left right (fun z => prod (.inl (i,k,z)))
  apply cover_all P diag front
  intro i
  let k := 4*(n+1)+1
  have h1 : 1 < size n := by unfold size; omega
  have h2 : 2 < size n := by unfold size; omega
  have hk : k < size n := by unfold k size; omega
  have hki : 2<k := by unfold k; omega
  apply separate S (α i) (α (move i 2)) (β (move i k)) (β (move i 1))
    (stay_ne i (by omega) hk) (stay_ne i (by omega) h2) (stay_ne i (by omega) h1)
    (move_ne i hki hk).symm (move_ne i (by omega : 1<k) hk).symm
    (move_ne i (by decide : 1<2) h2).symm
    (left _ _) (right _ _) (left _ _) (right _ _)
  intro w
  have e1 := front i 1 (by omega) (by omega) w
  have e2 := front (move i 2) (k-2) (by omega) (by unfold k; omega) w
  rw [move_add,show 2+(k-2)=k by omega] at e2
  apply (S.add_mem_iff_left (S.add_mem e1 e2)).mp
  convert prod (.inr i) w using 1
  funext v
  simp only [cell,ten,headX,headY,two,k,Pi.add_apply]
  ring

#print axioms number
#print axioms full_head
end
end RectangularH3.ShortPencil.Steiner.Directed.Four
