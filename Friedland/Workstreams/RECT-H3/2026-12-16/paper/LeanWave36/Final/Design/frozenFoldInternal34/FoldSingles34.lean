import FoldSquare34
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f : ℕ}

theorem new3 :
    Pack 6 (fun S : T 0 g h f => Active S → ∀ i j b, Fixed S i (β j b)) := by
  have X := pair_of_squares (g:=g) (h:=h) (f:=f) (by decide : (0:A 0)≠1) 0
  have Y := pair_of_squares (g:=g) (h:=h) (f:=f) (by decide : (1:A 0)≠2) 1
  have sub := fun b : Bool => cross_link (g:=g) (h:=h) (f:=f) (b:=b) (c:=b)
    (by decide : (0:A 0)≠2) (by decide : (1:B 0)≠0)
  have Z := Pack.each sub
  rw [Fintype.card_bool] at Z
  apply ((X.zip Y).zip Z).map
  rintro S ⟨⟨x,y⟩,z⟩ H i j b
  obtain ⟨p,q⟩ := x H
  obtain ⟨r,s⟩ := y H
  obtain ⟨u,v⟩ := z b H (p b) (s b)
  have p' := p b
  have q' := q b
  have r' := r b
  have s' := s b
  fin_cases i <;> fin_cases j <;> assumption

theorem new5 :
    Pack 15 (fun S : T 1 g h f => Active S → ∀ i j b, Fixed S i (β j b)) := by
  have simple := fun j : B 1 => pair_of_squares (g:=g) (h:=h) (f:=f)
    (by decide : (3:A 1)≠4) j
  have X := Pack.each simple
  rw [Fintype.card_fin] at X
  have A₀ := pair_of_squares (g:=g) (h:=h) (f:=f) (by decide : (1:A 1)≠2) 0
  have A₁ := pair_of_squares (g:=g) (h:=h) (f:=f) (by decide : (2:A 1)≠0) 1
  have A₂ := pair_of_squares (g:=g) (h:=h) (f:=f) (by decide : (0:A 1)≠1) 2
  have B₀ := cross_link (g:=g) (h:=h) (f:=f) (b:=false) (c:=true)
    (by decide : (0:A 1)≠1) (by decide : (0:B 1)≠1)
  have B₁ := cross_link (g:=g) (h:=h) (f:=f) (b:=false) (c:=true)
    (by decide : (1:A 1)≠2) (by decide : (1:B 1)≠2)
  have B₂ := cross_link (g:=g) (h:=h) (f:=f) (b:=false) (c:=true)
    (by decide : (2:A 1)≠0) (by decide : (2:B 1)≠0)
  apply ((X.zip ((A₀.zip A₁).zip A₂)).zip ((B₀.zip B₁).zip B₂)).map
  rintro S ⟨⟨z,⟨⟨x,y⟩,t⟩⟩,⟨⟨p,q⟩,r⟩⟩ H i j b
  obtain ⟨a₁,a₂⟩ := x H
  obtain ⟨b₂,b₀⟩ := y H
  obtain ⟨c₀,c₁⟩ := t H
  obtain ⟨l,m⟩ := p H (b₀ true) (a₁ false)
  obtain ⟨o,s⟩ := q H (c₁ true) (b₂ false)
  obtain ⟨u,v⟩ := r H (a₂ true) (c₀ false)
  have a₀ : ∀ d, Fixed S 0 (β 0 d) := by rintro (_|_) <;> assumption
  have b₁ : ∀ d, Fixed S 1 (β 1 d) := by rintro (_|_) <;> assumption
  have c₂ : ∀ d, Fixed S 2 (β 2 d) := by rintro (_|_) <;> assumption
  fin_cases i
  · revert b;fin_cases j <;> assumption
  · revert b;fin_cases j <;> assumption
  · revert b;fin_cases j <;> assumption
  · exact (z j H).1 b
  · exact (z j H).2 b

#print axioms new3
#print axioms new5
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
