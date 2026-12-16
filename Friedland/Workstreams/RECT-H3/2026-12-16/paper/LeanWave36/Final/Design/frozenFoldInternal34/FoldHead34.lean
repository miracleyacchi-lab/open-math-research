import FoldForeign34
import FoldSingles34
import FoldLift34

namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f : ℕ}

def Core (S : T n g h f) := Active S →
    (∀ i j, Fixed S i j) ∧ (∀ i j, Paid S i j)

theorem all_heads {S : T n g h f}
    (A₀ : ∀ i j, Fixed S i (α j)) (A₁ : ∀ i j b, Fixed S i (β j b))
    (A₂ : ∀ p i j w, cell (xA i) (col p j) w ∈ S)
    (B₀ : ∀ i j b, Paid S i (β j b)) (B₁ : ∀ i j, Paid S i (outsider j)) :
    (∀ i j, Fixed S i j) ∧ (∀ i j, Paid S i j) := by
  constructor
  · rintro i (j|⟨p,k⟩)
    · obtain ⟨x|⟨y,b⟩,rfl⟩ := (labels n).surjective j
      · exact A₀ i x
      · exact A₁ i y b
    exact A₂ p i k
  rintro i (j|⟨p,k⟩)
  · obtain ⟨x|⟨y,b⟩,rfl⟩ := (labels n).surjective j
    · exact B₁ i (.inl x)
    · exact B₀ i y b
  exact B₁ i (.inr (p,k))

theorem core5 :
    Pack (8*pairs g h+15) (fun S : T 0 g h f => Core S) := by
  have A := (old3 (g:=g) (h:=h) (f:=f)).zip new3
  have B := (own2 (g:=g) (h:=h) (f:=f)).zip rest2
  have C := singleton_blocks (n:=0) (g:=g) (h:=h) (f:=f)
  have H := (A.zip B).zip C
  apply (H.with_count (show _ =8*pairs g h+15 by omega)).map
  rintro S ⟨⟨⟨p,q⟩,⟨u,v⟩⟩,r⟩ h
  exact all_heads (p h) (q h) (r h) (u h) (v h)

theorem core8 :
    Pack (13*pairs g h+33) (fun S : T 1 g h f => Core S) := by
  have A := (old5 (g:=g) (h:=h) (f:=f)).zip new5
  have B := (own3 (g:=g) (h:=h) (f:=f)).zip rest3
  have C := singleton_blocks (n:=1) (g:=g) (h:=h) (f:=f)
  have H := (A.zip B).zip C
  apply (H.with_count (show _ =13*pairs g h+33 by omega)).map
  rintro S ⟨⟨⟨p,q⟩,⟨u,v⟩⟩,r⟩ h
  exact all_heads (p h) (q h) (r h) (u h) (v h)

#print axioms core5
#print axioms core8
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
