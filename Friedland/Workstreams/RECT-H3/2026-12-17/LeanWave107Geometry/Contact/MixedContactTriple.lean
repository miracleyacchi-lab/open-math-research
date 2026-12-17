import MixedContactSelection

/-!
# FORTYEIGHT §2 on literal triple marks

This file keeps the sum/product order of ActualJacobian28 without
importing the entire terminal chain.  The full-only input uses the
velocity and radial quotients of symJoint31; the output has the
quantifier order and label exclusion of familyContacts31.
-/

namespace RectangularH3.FortyEight.Mixed
open Module MvPolynomial Submodule
noncomputable section
variable {p d k r a b c H ρ N : ℕ}

abbrev Marks (r a b c : ℕ) :=
  (Fin r × (Fin a ⊕ Fin b)) ⊕ (Fin r × Fin c)

abbrev Velocity (r a b c : ℕ) :=
  Fin r × (Fin a ⊕ Fin b ⊕ Fin c)

abbrev markAction (a b c : ℕ) (g : Equiv.Perm (Fin r)) : Equiv.Perm (Marks r a b c) :=
  Equiv.sumCongr (Equiv.prodCongr g (Equiv.refl _)) (Equiv.prodCongr g (Equiv.refl _))

abbrev velAction (a b c : ℕ) (g : Equiv.Perm (Fin r)) : Equiv.Perm (Velocity r a b c) :=
  Equiv.prodCongr g (Equiv.refl _)

abbrev xAt (z : Marks r a b c → ℂ) (i : Fin r) (j : Fin a) := z (.inl (i,.inl j))
abbrev yAt (z : Marks r a b c → ℂ) (i : Fin r) (j : Fin b) := z (.inl (i,.inr j))

abbrev actual (z : Marks r a b c → ℂ) (i : Fin r) (u : Velocity r a b c → ℂ) :=
  lift (xAt z i) (fun j => u (i,.inl j)) (yAt z i) (fun j => u (i,.inr (.inl j)))

/-- The marks are the actual unconstrained triple coordinates. The input
    word need not be pointwise nonstationary: one witness suffices.
    The coefficient word can be taken from orbit_kernel31. -/
theorem triple_select (hab : a ≤ b) (hbr : b ≤ r)
    (ha : p + 2 ≤ a) (hb : p + 2*(k-1) < b) (hsize : H+ρ ≤ p*d+k)
    (t : Fin p ↪ Fin r) (s : Fin k ↪ Fin r) (hsep : ∀ i, s i ∉ Set.range t)
    (fullOut : Fin (r-p) ↪ Fin r) (hf : (Set.range fullOut)ᶜ = Set.range t)
    (out : Fin N ↪ Fin r) (ho : (Set.range out)ᶜ = Set.range t ∪ Set.range s)
    (w : Velocity r a b c → MvPolynomial (Marks r a b c) ℂ)
    (hw : ∀ (z : Marks r a b c → ℂ) (g : Equiv.Perm (Fin r)),
      eval (z ∘ markAction a b c g) ∘ w = (eval z ∘ w) ∘ velAction a b c g)
    (hact : ∃ (z : Marks r a b c → ℂ) (i : Fin r), xAt z i ≠ 0 ∧
      (fun j => eval z (w (i,.inl j))) ∉ span ℂ {xAt z i})
    (S : (Marks r a b c → ℂ) → Submodule ℂ (Fin b → Fin a → ℂ))
    (hdim : Contact.Generic (fun z => finrank ℂ (S z) = r+H))
    (hin : Contact.Generic (fun z => ∀ i, actual z i (eval z ∘ w) ∈ S z))
    (hfull : Contact.Generic (fun z =>
      ∃ u : Fin p → Fin d → Velocity r a b c → ℂ,
        (∀ i l, actual z (t i) (u i l) ∈ S z) ∧
        LinearIndependent ℂ (fun l : Fin p × Fin d =>
          (selected (xAt z) (yAt z) (Set.range fullOut)ᶜ).mkQ
            (actual z (t l.1) (u l.1 l.2)))))
    (T : (Marks r a b c → ℂ) → Fin r → Submodule ℂ (Fin b → Fin a → ℂ))
    (hT : ∀ z i u v, lift (xAt z i) u (yAt z i) v ∈ T z i) :
    ∃ labels : Fin (H+ρ) → Fin r, (∀ l, labels l ∉ Set.range out) ∧
      Contact.Generic (fun z => finrank ℂ (S z) = r+H ∧
        ∃ W : Fin (H+ρ) → Fin b → Fin a → ℂ,
          (∀ l, W l ∈ T z (labels l) ⊓ S z) ∧
          LinearIndependent ℂ (fun l =>
            (selected (xAt z) (yAt z) (Set.range out)ᶜ).mkQ (W l))) := by
  let ex : Fin r × Fin a ↪ Marks r a b c := ⟨fun ij => .inl (ij.1,.inl ij.2), by
    rintro ⟨i,j⟩ ⟨h,l⟩ he
    simpa using he⟩
  let ey : Fin r × Fin b ↪ Marks r a b c := ⟨fun ij => .inl (ij.1,.inr ij.2), by
    rintro ⟨i,j⟩ ⟨h,l⟩ he
    simpa using he⟩
  let X₁ : Rows (Marks r a b c) (Fin r) (Fin a) := fun i j => X (ex (i,j))
  let Y₁ : Rows (Marks r a b c) (Fin r) (Fin b) := fun i j => X (ey (i,j))
  let U : Rows (Marks r a b c) (Fin r) (Fin a) := fun i j => w (i,.inl j)
  let V : Rows (Marks r a b c) (Fin r) (Fin b) := fun i j => w (i,.inr (.inl j))
  let act := @markAction r a b c
  have hx (z : Marks r a b c → ℂ) : val X₁ z = xAt z := by
    funext i j
    exact eval_X _
  have hy (z : Marks r a b c → ℂ) : val Y₁ z = yAt z := by
    funext i j
    exact eval_X _
  have hX : Equivariant act X₁ := by
    intro g z i
    rw [hx,hx]
    rfl
  have hY : Equivariant act Y₁ := by
    intro g z i
    rw [hy,hy]
    rfl
  have hU : Equivariant act U := by
    intro g z i
    funext j
    exact congrFun (hw z g) (i,.inl j)
  have hV : Equivariant act V := by
    intro g z i
    funext j
    exact congrFun (hw z g) (i,.inr (.inl j))
  have hvel : ∃ z i, val X₁ z i ≠ 0 ∧ val U z i ∉ span ℂ {val X₁ z i} := by
    obtain ⟨z,i,h⟩ := hact
    refine ⟨z,i,?_⟩
    rw [hx]
    exact h
  have hbatch : Contact.Generic (fun z => batch d (val X₁ z) (val Y₁ z) t (S z)) := by
    apply hfull.mono
    rintro z ⟨u,hu,hi⟩
    rw [hx,hy]
    rw [hf] at hi
    exact ⟨fun l j => u l.1 l.2 (t l.1,.inl j),
      fun l j => u l.1 l.2 (t l.1,.inr (.inl j)),fun l => hu l.1 l.2,hi⟩
  have hs : Contact.Generic (fun z => ∀ i, lift (val X₁ z (s i)) (val U z (s i))
        (val Y₁ z (s i)) (val V z (s i)) ∈ S z) := by
    apply hin.mono
    intro z h i
    rw [hx,hy]
    exact h (s i)
  obtain ⟨labels,hl,hg⟩ := select act X₁ U Y₁ V (axes_span (hab.trans hbr) ex)
    (axes_span hbr ey) hX hU hY hV hvel t s hsep (by simpa using ha)
    (by simpa using hb) hsize S hbatch hs
  refine ⟨labels,fun l => ?_,(hdim.and hg).mono ?_⟩
  · change labels l ∈ (Set.range out)ᶜ
    rw [ho]
    exact hl l
  · rintro z ⟨hd,hz⟩
    rw [hx,hy,← ho] at hz
    obtain ⟨W,hW,hli⟩ := hz
    refine ⟨hd,W,?_,hli⟩
    intro l
    obtain ⟨⟨u,v,he⟩,hmem⟩ := hW l
    exact ⟨he ▸ hT z (labels l) u v,hmem⟩

#print axioms triple_select
end
end RectangularH3.FortyEight.Mixed
