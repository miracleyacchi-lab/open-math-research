import ShearPair32

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

theorem three_old (a : Fin s) (z : Fin 3 ↪ Fin s) (j : Col s d f) :
    Pack 2 (fun S : Lab s d f => Owned a S → ∀ i w, cell (.inl (z i)) j w ∈ S) := by
  refine Pack.ofType Fintype.card_bool (fun b => two (.inl (z (lo b))) (.inl (z (hi b))))
    (fun _ => e j) ?_
  intro S prod H
  apply propagate S z (fun i w => cell (.inl (z i)) j w)
  · intro i x y u a b c
    funext q
    simp only [cell,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · exact fun i => H.oldRow (z i) j
  · intro b w
    convert prod b w using 1
    funext q
    simp only [cell,ten,two,Pi.add_apply]
    ring

set_option maxHeartbeats 40000 in
theorem column {u : ℕ} (a : Fin s) (he : s=d+3*u) (j : Col s d f) :
    Pack (d+u*2) (fun S : Lab s d f => Owned a S → ∀ i w, cell i j w ∈ S) := by
  let E : (Fin d ⊕ Fin u × Fin 3) ≃ Fin s := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega)
  let l (p : Fin d) := E (.inl p)
  let z (k : Fin u) : Fin 3 ↪ Fin s :=
    ⟨fun i => E (.inr (k,i)),fun _ _ e => congrArg Prod.snd (Sum.inr.inj (E.injective e))⟩
  have prep := fun p : Fin d => paired (s:=s) (d:=d) (f:=f) a (l p) p j
  have chain := fun k : Fin u => three_old (s:=s) (d:=d) (f:=f) a (z k) j
  have p1 := Pack.each prep
  have p2 := Pack.each chain
  rw [Fintype.card_fin,Nat.mul_one] at p1
  rw [Fintype.card_fin] at p2
  apply (p1.zip p2).map
  rintro S ⟨first,second⟩ H
  have ha : ∀ w, cell (.inl a) j w ∈ S := by
    obtain ⟨q|⟨k,i⟩,eq⟩ := E.surjective a
    · rw [←eq]; exact (first q H (.inl eq)).2
    · rw [←eq]; exact second k H i
  rintro (i|p)
  · obtain ⟨q|⟨k,i⟩,eq⟩ := E.surjective i
    · rw [←eq]; exact (first q H (.inr ha)).2
    · rw [←eq]; exact second k H i
  · exact (first p H (.inr ha)).1

set_option maxHeartbeats 40000 in
theorem exterior {u : ℕ} (a : Fin s) (he : s=d+3*u) :
    Pack (f*(d+u*2)) (fun S : Lab s d f => Owned a S → ∀ j i w, cell i (.inr j) w ∈ S) := by
  have work := fun j : Fin f => column (s:=s) (d:=d) (f:=f) (u:=u) a he (.inr j)
  have q := Pack.each work
  rw [Fintype.card_fin] at q
  exact q.map (fun _ Q H j => Q j H)

#print axioms exterior
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
