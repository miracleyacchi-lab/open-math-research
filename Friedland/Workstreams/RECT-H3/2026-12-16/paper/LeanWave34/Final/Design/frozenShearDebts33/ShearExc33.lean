import ShearExterior32

/-! Reserve prescribed singleton rows on a free column. No reservation
contains the anchor, so the genuine double-row pairs still work. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ} {T : Type} [Fintype T]

def Done (S : Lab s d f) (j : Col s d f) :=
  ∀ i w, cell i j w ∈ S

def Left (S : Lab s d f) (j : Col s d f) (r : T → Fin s) :=
  (∀ p w, cell (.inr p) j w ∈ S) ∧ (∀ i, i∉Set.range r → ∀ w, cell (.inl i) j w ∈ S)

omit [Fintype T] in
theorem Left.done {S : Lab s d f} {j : Col s d f} {r : T → Fin s}
    (h : Left S j r) (p : ∀ t w, cell (.inl (r t)) j w ∈ S) : Done S j := by
  rintro (i|i)
  · by_cases h0 : i∈Set.range r
    · obtain ⟨t,rfl⟩ := h0
      exact p t
    exact h.2 i h0
  exact h.1 i

theorem reserve {u : ℕ} (a : Fin s) (r : T ↪ Fin s) (n : a∉Set.range r)
    (he : s=d+3*u+Fintype.card T) (j : Col s d f) :
    Pack (d+u*2) (fun S : Lab s d f => Owned a S → Left S j r) := by
  classical
  let B := ((Set.range r)ᶜ : Set (Fin s))
  let : Fintype B := Fintype.ofFinite _
  have eq : Fintype.card (Fin d ⊕ Fin u × Fin 3)=Fintype.card B := by
    unfold B
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin]
    omega
  let E := Fintype.equivOfCardEq eq
  let l (p : Fin d) := (E (.inl p)).val
  let z (k : Fin u) : Fin 3 ↪ Fin s :=
    ⟨fun i => (E (.inr (k,i))).val,fun _ _ e => congrArg Prod.snd (Sum.inr.inj (E.injective (Subtype.ext e)))⟩
  have prep := fun p : Fin d => paired (s:=s) (d:=d) (f:=f) a (l p) p j
  have chain := fun k : Fin u => three_old (s:=s) (d:=d) (f:=f) a (z k) j
  have p1 := Pack.each prep
  have p2 := Pack.each chain
  rw [Fintype.card_fin,Nat.mul_one] at p1
  rw [Fintype.card_fin] at p2
  apply (p1.zip p2).map
  rintro S ⟨first,second⟩ H
  have cover (i : Fin s) (hi : i∉Set.range r) : (∃ p, l p=i) ∨ ∃ k j, z k j=i := by
    obtain ⟨q|⟨k,j⟩,hg⟩ := E.surjective ⟨i,hi⟩
    · exact .inl ⟨q,congrArg Subtype.val hg⟩
    · exact .inr ⟨k,j,congrArg Subtype.val hg⟩
  have ha : ∀ w, cell (.inl a) j w ∈ S := by
    rcases cover a n with ⟨q,eq⟩|⟨k,i,eq⟩
    · rw [←eq];exact (first q H (.inl eq)).2
    · rw [←eq];exact second k H i
  refine ⟨fun p => (first p H (.inr ha)).1,?_⟩
  intro i hi
  rcases cover i hi with ⟨q,eq⟩|⟨k,i,eq⟩
  · rw [←eq]; exact (first q H (.inr ha)).2
  · rw [←eq]; exact second k H i

theorem colors (a : Fin s) (hs : 4≤s) : ∃ r : Fin 3 ↪ Fin s, a∉Set.range r := by
  let m : Unit ↪ Fin s := ⟨fun _ => a,fun _ _ _ => Subsingleton.elim _ _⟩
  let B := ((Set.range m)ᶜ : Set (Fin s))
  let : Fintype B := Fintype.ofFinite _
  have h : Fintype.card (Fin 3) ≤ Fintype.card B := by
    unfold B
    rw [Fintype.card_compl_set,Fintype.card_fin,Fintype.card_fin,Fintype.card_range,Fintype.card_unit]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨e.trans (Function.Embedding.subtype (· ∈ B)),?_⟩
  rintro ⟨k,he⟩
  exact (e k).property ⟨(),he.symm⟩

#print axioms reserve
#print axioms colors
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
