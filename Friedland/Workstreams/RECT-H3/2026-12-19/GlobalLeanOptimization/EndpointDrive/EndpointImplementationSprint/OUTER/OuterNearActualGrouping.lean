import OuterNearCollisionBudget
import OuterNearCollisionSites
import Mathlib.Data.Fintype.CardEmbedding

namespace RectangularH3.PaperOuter44.Receiver
noncomputable section

/-- Physical labels in one of the 24 residual third-axis coordinates. -/
def nearGroup (M : ℕ) (g : Fin 24) : Set (Fin M) :=
  {j | j.val % 24 = g.val}

def nearThirdIndex {M : ℕ} (j : Fin M) : Fin 24 :=
  ⟨j.val % 24,Nat.mod_lt _ (by decide)⟩

theorem mem_near_group_iff {M : ℕ} (g : Fin 24) (j : Fin M) :
    j ∈ nearGroup M g ↔ nearThirdIndex j = g := by
  change j.val % 24 = g.val ↔ _
  constructor
  · intro h
    apply Fin.ext
    exact h
  · intro h
    exact congrArg Fin.val h

instance (M : ℕ) (g : Fin 24) : Fintype (nearGroup M g) :=
  Fintype.ofFinite _

theorem near_group_card {M : ℕ} (g : Fin 24) :
    Fintype.card (nearGroup M g) ≤ (M+23)/24 := by
  classical
  let f : nearGroup M g → Fin ((M+23)/24) := fun j =>
    ⟨j.val.val / 24, by have := j.val.isLt; omega⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply Fin.ext
    have hq := congrArg Fin.val h
    change i.val.val / 24 = j.val.val / 24 at hq
    have hi : i.val.val % 24 = g.val := i.property
    have hj : j.val.val % 24 = g.val := j.property
    omega
  simpa using Fintype.card_le_of_injective f hinj

/-- Choose slots outside each actual group, fixing every evaluation label
literally. This is not a common specialization for different groups. -/
theorem near_actual_group_sites {M K d : ℕ}
    (hM : 5000≤M) (hK : M≤K+6) (hd : d≤6) (g : Fin 24) :
    ∃ e : NearSites (nearGroup M g) (Fin d) ↪ Fin M,
      (∀ i, e (.inl (.inl i))=i.val) ∧
      (d+1)*Fintype.card (nearGroup M g)≤K := by
  classical
  let S := nearGroup M g
  let n := Fintype.card S
  obtain ⟨hm,hk⟩ := near_collision_budget hM hK hd
  have h0 : n≤(M+23)/24 := near_group_card g
  have h1 : (d+1)*n≤(d+1)*((M+23)/24) := Nat.mul_le_mul_left _ h0
  have h2 : d*n+d≤M-n := by
    have hpay : (d+1)*n+d≤M := Nat.add_le_add_right h1 d |>.trans hm
    rw [Nat.add_mul,one_mul] at hpay
    omega
  let _ : Fintype (↥Sᶜ : Type) := Fintype.ofFinite _
  have hC : Fintype.card ((Fin d × S) ⊕ Fin d) ≤ Fintype.card (↥Sᶜ : Type) := by
    rw [Fintype.card_compl_set]
    simpa [n] using h2
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hC
  let E : NearSites S (Fin d) → Fin M := fun
    | .inl (.inl i) => i.val
    | .inl (.inr p) => (f (.inl p)).val
    | .inr w => (f (.inr w)).val
  have hE : Function.Injective E := by
    rintro ((i|p)|w) ((j|q)|v) h
    · exact congrArg (fun x : S => Sum.inl (Sum.inl x)) (Subtype.ext h)
    · have he : i.val = (f (.inl q)).val := h
      exact ((f (.inl q)).property (he ▸ i.property)).elim
    · have he : i.val = (f (.inr v)).val := h
      exact ((f (.inr v)).property (he ▸ i.property)).elim
    · have he : j.val = (f (.inl p)).val := h.symm
      exact ((f (.inl p)).property (he ▸ j.property)).elim
    · exact congrArg (fun x : Fin d × S => Sum.inl (Sum.inr x))
        (Sum.inl.inj (f.injective (Subtype.ext h)))
    · have he := f.injective (Subtype.ext h : (f (.inl p)) = f (.inr v)); cases he
    · have he : j.val = (f (.inr w)).val := h.symm
      exact ((f (.inr w)).property (he ▸ j.property)).elim
    · have he := f.injective (Subtype.ext h : (f (.inr w)) = f (.inl q)); cases he
    · exact congrArg Sum.inr (Sum.inr.inj (f.injective (Subtype.ext h)))
  exact ⟨⟨E,hE⟩,fun _ => rfl,h1.trans hk⟩

#print axioms near_actual_group_sites
end
end RectangularH3.PaperOuter44.Receiver
