import MixedContactExposure

/-!
# FORTYEIGHT §2: simultaneous full and singleton selection on one open.

The old full selection is an input, with exactly its full-only radial
denominator.  The new output has a fixed label map before the open is
taken, any prescribed smaller number of lifts, and the enlarged radial
denominator. The moving space S is not required to be constant.
-/

namespace RectangularH3.FortyEight.Mixed
open Module MvPolynomial Submodule
noncomputable section
variable {σ A B : Type*} [Fintype A] [Fintype B] {p k r d n : ℕ}

def selected (X : Fin r → A → ℂ) (Y : Fin r → B → ℂ)
    (I : Set (Fin r)) : Submodule ℂ (B → A → ℂ) :=
  span ℂ ((fun i => radial (X i) (Y i)) '' I)

/-- Pointwise hypothesis: full planes alone, independent modulo their
    own selected radials. This is the output shape of sym_joint31. -/
def batch (d : ℕ) (X : Fin r → A → ℂ) (Y : Fin r → B → ℂ)
    (t : Fin p ↪ Fin r) (S : Submodule ℂ (B → A → ℂ)) : Prop :=
  ∃ (u : Fin p × Fin d → A → ℂ) (v : Fin p × Fin d → B → ℂ),
    (∀ l, lift (X (t l.1)) (u l) (Y (t l.1)) (v l) ∈ S) ∧
    LinearIndependent ℂ (fun l => (selected X Y (Set.range t)).mkQ
      (lift (X (t l.1)) (u l) (Y (t l.1)) (v l)))

/-- Pointwise conclusion: the exact tangents in the moving space and
    linear independence modulo precisely the selected radials. -/
def packet (X : Fin r → A → ℂ) (Y : Fin r → B → ℂ)
    (I : Set (Fin r)) (labels : Fin n → Fin r) (S : Submodule ℂ (B → A → ℂ)) : Prop :=
  ∃ W : Fin n → B → A → ℂ,
    (∀ l, (∃ (u : A → ℂ) (v : B → ℂ), lift (X (labels l)) u (Y (labels l)) v = W l)
        ∧ W l ∈ S) ∧
    LinearIndependent ℂ (fun l => (selected X Y I).mkQ (W l))

/-- No preliminary genericity of the individual contact planes,
    and no independence of them from the remaining marks. -/
theorem select (act : Equiv.Perm (Fin r) → Equiv.Perm σ)
    (X U : Rows σ (Fin r) A) (Y V : Rows σ (Fin r) B)
    (hX : Spanning X) (hY : Spanning Y)
    (hx : Equivariant act X) (hu : Equivariant act U)
    (hy : Equivariant act Y) (hv : Equivariant act V)
    (hvel : ∃ z i, val X z i ≠ 0 ∧ val U z i ∉ span ℂ {val X z i})
    (t : Fin p ↪ Fin r) (s : Fin k ↪ Fin r) (hsep : ∀ i, s i ∉ Set.range t)
    (ha : p+2 ≤ Fintype.card A) (hb : p+2*(k-1) < Fintype.card B)
    (hsize : n ≤ p*d+k) (S : (σ → ℂ) → Submodule ℂ (B → A → ℂ))
    (hfull : Contact.Generic (fun z => batch d (val X z) (val Y z) t (S z)))
    (hsingle : Contact.Generic (fun z => ∀ i, lift (val X z (s i)) (val U z (s i))
        (val Y z (s i)) (val V z (s i)) ∈ S z)) :
    ∃ labels : Fin n → Fin r, (∀ l, labels l ∈ Set.range t ∪ Set.range s) ∧
      Contact.Generic (fun z => packet (val X z) (val Y z)
        (Set.range t ∪ Set.range s) labels (S z)) := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin n ↪ ((Fin p × Fin d) ⊕ Fin k)) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin,Fintype.card_sum,Fintype.card_prod] using hsize)
  let lab : ((Fin p × Fin d) ⊕ Fin k) → Fin r := Sum.elim (fun i => t i.1) s
  refine ⟨lab ∘ e,?_,?_⟩
  · intro l
    rw [Function.comp_apply]
    cases e l with
    | inl z => exact Or.inl (Set.mem_range_self z.1)
    | inr z => exact Or.inr (Set.mem_range_self z)
  have h₁ := Contact.generic_forall (fun i : Fin k => first_axis act X U hX hx hu t
    (s i) (hsep i) ha (one_nonradial act X U hx hu hvel (s i)))
  have h₂ := Contact.generic_forall (fun i : Fin k => second_axis act Y V hY hy hv t s
    i (hsep i) hb)
  apply ((hfull.and hsingle).and (h₁.and h₂)).mono
  rintro z ⟨⟨⟨u,v,huv,hi⟩,hs⟩,hxz,hyz⟩
  let W : ((Fin p × Fin d) ⊕ Fin k) → B → A → ℂ :=
    Sum.elim (fun l => lift (val X z (t l.1)) (u l) (val Y z (t l.1)) (v l))
      (fun i => lift (val X z (s i)) (val U z (s i)) (val Y z (s i)) (val V z (s i)))
  refine ⟨W ∘ e,?_,?_⟩
  · intro l
    simp only [Function.comp_apply]
    cases e l with
    | inl j => exact ⟨⟨u j,v j,rfl⟩,huv j⟩
    | inr j => exact ⟨⟨_,_,rfl⟩,hs j⟩
  · unfold selected at hi ⊢
    rw [← Set.range_comp] at hi
    rw [Set.image_union,← Set.range_comp,← Set.range_comp]
    have H := mixed_independent (val X z ∘ t) (val Y z ∘ t) u v Prod.fst
      (val X z ∘ s) (val U z ∘ s) (val Y z ∘ s) (val V z ∘ s)
      (fun i => (hxz i).1) (fun i => (hxz i).2) hyz hi
    exact H.comp e e.injective

#print axioms select
end
end RectangularH3.FortyEight.Mixed
