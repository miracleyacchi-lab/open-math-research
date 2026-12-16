import ShearExc33

/-! A single old reservation per free column. For three columns jointly
two links instead of three single labels recover all the reservations. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

def Solo (i : Fin s) : Unit ↪ Fin s := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩

theorem solo {u : ℕ} (a i : Fin s) (hi : a≠i) (h : s=d+3*u+1) (j : Col s d f) :
    Pack (d+u*2+1) (fun S : Lab s d f => Owned a S → Done S j) := by
  have n : a∉Set.range (Solo i) := by rintro ⟨z,e⟩;exact hi e.symm
  have p := reserve a (Solo i) n (by rw [Fintype.card_unit];exact h : s=d+3*u+Fintype.card Unit) j
  have q : Pack 1 (fun S : Lab s d f => ∀ w, cell (.inl i) j w ∈ S) :=
    Pack.one (e (.inl i)) (e j) (fun _ t => t)
  exact (p.zip q).map (fun _ t H => (t.1 H).done (fun _ => t.2))

theorem solo_link (a : Fin s) (r : Fin 3 ↪ Fin s) (j : Fin 3 → Col s d f) :
    Pack 2 (fun S : Lab s d f => Owned a S →
      (∀ i, Left S (j i) (Solo (r i))) → ∀ i, Done S (j i)) := by
  let X (b : Bool) : Row s d → ℂ := two (.inl (r (lo b))) (.inl (r (hi b)))
  let Y (b : Bool) : Col s d f → ℂ := two (j (lo b)) (j (hi b))
  refine Pack.ofType Fintype.card_bool X Y ?_
  intro S prod H known
  have off {i k : Fin 3} (ne : i≠k) : ∀ w, cell (.inl (r i)) (j k) w ∈ S := by
    apply (known k).2
    rintro ⟨_,e⟩
    exact ne (r.injective e.symm)
  have step := propagate S r (fun i w => cell (.inl (r i)) (j i) w) (by
    intro i x y z a b c
    funext k
    simp only [cell,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring) (fun i => H.oldRow _ _) (by
    intro b w
    have n : lo b≠hi b := by cases b <;> decide
    have cross := S.add_mem (off n w) (off n.symm w)
    apply (S.add_mem_iff_left cross).mp
    convert prod b w using 1
    funext q
    simp only [cell,ten,two,X,Y,Pi.add_apply]
    ring)
  exact fun i => (known i).done (fun _ => step i)

theorem solo_three {u : ℕ} (a : Fin s) (r : Fin 3 ↪ Fin s) (ne : a∉Set.range r)
    (h : s=d+3*u+1) (j : Fin 3 → Col s d f) :
    Pack (3*(d+u*2)+2) (fun S : Lab s d f => Owned a S → ∀ i, Done S (j i)) := by
  have n (i) : a∉Set.range (Solo (r i)) := by rintro ⟨_,e⟩;exact ne ⟨i,e⟩
  have sub := fun i : Fin 3 => reserve (u:=u) a (Solo (r i)) (n i) (by rw [Fintype.card_unit];exact h) (j i)
  have p := Pack.each sub
  rw [Fintype.card_fin] at p
  exact (p.zip (solo_link a r j)).map (fun _ t H => t.2 H (fun i => t.1 i H))

#print axioms solo
#print axioms solo_three
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
