import FoldChart34
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f : ℕ}

theorem standard :
    Pack (headCost n g h+f*pairs g h) (fun S : T n g h f => Active S →
      ∀ p b j w, cell (xK p b) j w ∈ S) := by
  have H := project (fold (n:=n) (g:=g) (h:=h))
    ((full_double (f:=f)).zip extra_cols)
  apply H.map
  rintro S ⟨u,v⟩ h p b (j|j) w
  · have D := u h p j b w
    rw [Submodule.mem_comap,proj_cell] at D
    exact D
  · have D := v h j p b w
    rw [Submodule.mem_comap,proj_cell] at D
    exact D

theorem singleton_block (p : Block g h) :
    Pack (6+n*4) (fun S : T n g h f => Active S →
      ∀ i j w, cell (xA i) (col p j) w ∈ S) := by
  let E : (Fin 3 ⊕ Fin n × Bool) ≃ A n := Fintype.equivOfCardEq (by
    simp only [A,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega)
  have hi : Function.Injective (first (n:=n)) := fun _ _ h => Sum.inl.inj ((labels n).injective h)
  let a : Fin 3 ↪ Point n := ⟨fun i => first (E (.inl i)),fun _ _ h =>
    Sum.inl.inj (E.injective (hi h))⟩
  let b (k : Fin n) : Bool ↪ Point n := ⟨fun i => first (E (.inr (k,i))),fun _ _ h =>
    congrArg Prod.snd (Sum.inr.inj (E.injective (hi h)))⟩
  have sub := fun k : Fin n => two_four_cross (d:=0) (f:=f) p (b k)
  have V := Pack.each sub
  rw [Fintype.card_fin] at V
  have H := project fold ((three_four_cross p a).zip V)
  apply H.map
  rintro S ⟨l,r⟩ h i j w
  obtain ⟨i|⟨k,i⟩,rfl⟩ := E.surjective i
  · have D := l h i j w
    rw [Submodule.mem_comap,proj_cell] at D
    rw [←fold_a]
    exact D
  · have D := r k h i j w
    rw [Submodule.mem_comap,proj_cell] at D
    rw [←fold_a]
    exact D

theorem singleton_blocks :
    Pack (pairs g h*(6+n*4)) (fun S : T n g h f => Active S →
      ∀ p i j w, cell (xA i) (col p j) w ∈ S) := by
  have sub := fun p : Block g h => singleton_block (n:=n) (f:=f) p
  have H := Pack.each sub
  rw [card_block] at H
  exact H.map (fun _ B h p => B p h)

#print axioms standard
#print axioms singleton_blocks
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
