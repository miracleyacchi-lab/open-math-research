import SharedSpineFirstBatchQSafe
import SharedSpineSchubertNormalAffineMatrix
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial
variable {K D B : Type} [Field K] [Infinite K] [DecidableEq B]
variable {b₀ k f d : ℕ}

abbrev FirstAffineRows (batch : Fin k → B) (first : B) (d : ℕ) :=
  {i : Fin k // batch i = first} × Fin d

/-- The selected original first-batch H entries in the common affine normal ring. -/
def firstAffineFrameVar (batch : Fin k → B) (first : B) :
    (FirstAffineRows batch first d × (Fin b₀ ⊕ D)) ↪ NormalFrameAffineVars b₀ k f d D where
  toFun t := Sum.inr (Sum.inl (t.1.1.val,t.2,t.1.2))
  inj' := by
    rintro ⟨⟨⟨i,hi⟩,l⟩,u⟩ ⟨⟨⟨j,hj⟩,l'⟩,v⟩ h
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl

/-- Specialize the first family to the genuine companion-frame shear before
choosing P. The other raw entries stay free in the same nonzero affine ring. -/
theorem firstAffine_shear_Q_safe (batch : Fin k → B) (first : B)
    (sel : FirstAffineRows batch first d ↪ Fin b₀)
    (r : FirstAffineRows batch first d → Fin b₀ → K)
    (θ : FirstAffineRows batch first d → D → K)
    (hr : LinearIndependent K r)
    (Q : MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) (hQ : Q ≠ 0) :
    ∃ (E : (Fin b₀ → K) ≃ₗ[K] (Fin b₀ → K))
      (C : (Fin b₀ → K) →ₗ[K] (D → K))
      (x : NormalFrameAffineVars b₀ k f d D → K),
      eval x Q ≠ 0 ∧
        ∀ t, x (firstAffineFrameVar batch first t) =
          t.2.elim (E (r t.1)) (θ t.1 + C (r t.1)) := by
  classical
  let incl := firstAffineFrameVar (b₀ := b₀) (D := D) (f := f) (d := d) batch first
  let X₁ := Set.range incl
  let E₁ := Equiv.ofInjective _ incl.injective
  let e := (Equiv.sumCongr E₁ (Equiv.refl (X₁ᶜ : Set _))).trans (Equiv.Set.sumCompl X₁)
  let Q₁ := rename e.symm Q
  have hQ₁ : Q₁ ≠ 0 := by
    intro h
    apply hQ
    apply rename_injective e.symm e.symm.injective
    simpa only [map_zero] using h
  obtain ⟨E,C,z,hz⟩ := first_batch_actual_shear_qsafe sel r θ hr Q₁ hQ₁
  let a := Sum.elim (fun (t : FirstAffineRows batch first d × (Fin b₀ ⊕ D)) =>
    t.2.elim (E (r t.1)) (θ t.1 + C (r t.1))) z
  let x := a ∘ e.symm
  refine ⟨E,C,x,?_,?_⟩
  · simpa only [Q₁, eval_rename, x, a] using hz
  · intro t
    have he : e (.inl t) = incl t := rfl
    rw [show firstAffineFrameVar batch first t = incl t from rfl, ← he]
    change a (e.symm (e (.inl t))) = _
    rw [e.symm_apply_apply]
    rfl

#print axioms firstAffine_shear_Q_safe
end RectangularH3.SharedSpine
