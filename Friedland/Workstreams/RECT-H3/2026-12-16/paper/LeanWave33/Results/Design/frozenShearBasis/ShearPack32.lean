import HeteroShear32
import DirectedHead27

/-! Budgeted assemblies. A proof supplies actual exterior rank-one
products **before** the linear submodule is given. This is not an
assumption that independent local rank tests specialize together. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section

abbrev Space (I J : Type) := Submodule ℂ (I × J × Fin 3 → ℂ)
variable {I J : Type} {n m : ℕ} {P Q : Space I J → Prop}

def Pack (n : ℕ) (P : Space I J → Prop) : Prop :=
  ∃ (x : Fin n → I → ℂ) (y : Fin n → J → ℂ),
    ∀ S : Space I J, (∀ i w, ten (x i) (y i) w ∈ S) → P S

theorem Pack.ofType {T : Type} [Fintype T] (h : Fintype.card T=n)
    (x : T → I → ℂ) (y : T → J → ℂ)
    (H : ∀ S : Space I J, (∀ i w, ten (x i) (y i) w ∈ S) → P S) : Pack n P := by
  let z := Fintype.equivFinOfCardEq h
  refine ⟨x ∘ z.symm,y ∘ z.symm, fun S prod => H S ?_⟩
  intro i w
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using prod (z i) w

theorem Pack.one (x : I → ℂ) (y : J → ℂ)
    (H : ∀ S : Space I J, (∀ w, ten x y w ∈ S) → P S) : Pack 1 P :=
  ⟨fun _ => x,fun _ => y,fun S prod => H S (prod 0)⟩

theorem Pack.map (p : Pack n P) (h : ∀ S, P S → Q S) : Pack n Q := by
  obtain ⟨x,y,H⟩ := p
  exact ⟨x,y,fun S e => h S (H S e)⟩

theorem Pack.zip (p : Pack n P) (q : Pack m Q) :
    Pack (n+m) (fun S => P S ∧ Q S) := by
  obtain ⟨x,y,H⟩ := p
  obtain ⟨u,v,G⟩ := q
  refine Pack.ofType (T:=Fin n ⊕ Fin m) (by simp) (Sum.elim x u) (Sum.elim y v) ?_
  exact fun S prod => ⟨H S (fun i => prod (.inl i)),G S (fun i => prod (.inr i))⟩

theorem Pack.each {T : Type} [Fintype T] {R : T → Space I J → Prop}
    (p : ∀ i : T, Pack n (R i)) : Pack (Fintype.card T*n) (fun S => ∀ i, R i S) := by
  unfold Pack at p
  choose x y H using p
  refine Pack.ofType (T:=T × Fin n) (by simp) (fun i => x i.1 i.2) (fun i => y i.1 i.2) ?_
  exact fun S prod i => H i S (fun j => prod (i,j))

theorem Pack.with_count (p : Pack n P) (eq : n=m) : Pack m P := eq ▸ p

#print axioms Pack.ofType
#print axioms Pack.zip
#print axioms Pack.each
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
