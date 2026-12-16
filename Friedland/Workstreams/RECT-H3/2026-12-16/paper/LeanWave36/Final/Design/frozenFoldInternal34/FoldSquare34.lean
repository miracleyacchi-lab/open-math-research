import FoldSingle34
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f : ℕ} {S : T n g h f}

theorem old3 :
    Pack 6 (fun S : T 0 g h f => Active S → ∀ i j, Fixed S i (α j)) := by
  let a : Fin 6 → A 0 := fun i => Fin.ofNat _ (i.val/2)
  let b : Fin 6 → A 0 := fun i => Fin.ofNat _ (i.val/2+i.val%2+1)
  have h : ∀ i j : A 0, i=j ∨ ∃ k, a k=i ∧ b k=j := by unfold a b;decide
  refine Pack.ofType (Fintype.card_fin 6) (fun k => e (xA (a k)))
    (fun k => e (y (α (b k)))) ?_
  intro S prod H i j
  rcases h i j with rfl|⟨k,rfl,rfl⟩
  · exact diag_alpha H _
  exact prod k

theorem old5 :
    Pack 10 (fun S : T 1 g h f => Active S → ∀ i j, Fixed S i (α j)) := by
  let a : Fin 5 → A 1 := fun i => Fin.ofNat _ i.val
  let b : Fin 5 → A 1 := fun i => Fin.ofNat _ (i.val+1)
  let c : Fin 5 → A 1 := fun i => Fin.ofNat _ (i.val+2)
  let d : Fin 5 → A 1 := fun i => Fin.ofNat _ (i.val+4)
  have ne : ∀ k, a k≠b k ∧ c k≠d k ∧ a k≠c k ∧ a k≠d k ∧ b k≠c k ∧ b k≠d k := by unfold a b c d;decide
  have H : ∀ i j : A 1, i=j ∨ ∃ k, (i=a k ∨ i=b k) ∧ (j=c k ∨ j=d k) := by unfold a b c d;decide
  have prep := fun k : Fin 5 => single_sq (f:=f) (g:=g) (h:=h) (ne k).1
    (neA (ne k).2.1) (neA (ne k).2.2.1) (neA (ne k).2.2.2.1)
    (neA (ne k).2.2.2.2.1) (neA (ne k).2.2.2.2.2)
  have h := Pack.each prep
  rw [Fintype.card_fin] at h
  apply h.map
  intro S p h i j
  rcases H i j with rfl | ⟨k,hi,hj⟩
  · exact diag_alpha h _
  obtain ⟨⟨ac,bd⟩,⟨ad,bc⟩⟩ := p k h
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> assumption

theorem pair_of_squares {i j : A n} (ij : i≠j) (z : B n) :
    Pack 2 (fun S : T n g h f => Active S →
      (∀ b, Fixed S i (β z b)) ∧ (∀ b, Fixed S j (β z b))) := by
  have H := single_sq (f:=f) (g:=g) (h:=h) ij
    (neB (by simp : (z,false)≠(z,true))) (neAB _ _ _) (neAB _ _ _) (neAB _ _ _) (neAB _ _ _)
  apply H.map
  intro S p h
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := p h
  constructor <;> rintro (_|_) <;> assumption

theorem cross_link {i j : A n} {p q : B n} {b c : Bool} (ij : i≠j) (pq : p≠q) :
    Pack 1 (fun S : T n g h f => Active S → Fixed S i (β q c) → Fixed S j (β p b) →
      Fixed S i (β p b) ∧ Fixed S j (β q c)) :=
  single_cross ij (neB (fun e => pq (congrArg Prod.fst e))) (neAB _ _ _)
    (neAB _ _ _) (neAB _ _ _) (neAB _ _ _)

#print axioms old3
#print axioms old5
#print axioms pair_of_squares
#print axioms cross_link
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
