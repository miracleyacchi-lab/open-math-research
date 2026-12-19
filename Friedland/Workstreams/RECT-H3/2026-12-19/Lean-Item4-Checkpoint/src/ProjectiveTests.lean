import ProjectiveOmission

/-!
PROJECTIVE_RECORD §3, both families of coordinate tests in the actual
local annihilator, together with injectivity and owner independence.
All data are matrices of owner vectors and one fixed output frame.
-/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
variable {K A P T B U D σ : Type*} [Field K] [Fintype U] [Fintype B]
  [DecidableEq B] [Fintype D]

/-- The selected scalar positions vanish identically on the whole image,
before imposing the owner orthogonality constraints. -/
theorem anchor_test (F : Matrix D (Expanded A P T B) K)
    (x : U → A ⊕ T → K) (v : B → A ⊕ T → K) (φ : U ⊕ B → D → K) (p : P) :
    phi F (liftOwners P x v) φ (.inr (.inr p)) = 0 := by
  simp [phi,Fintype.sum_sum_type,liftOwners,join]

theorem tail_entry (F : Matrix D (Expanded A P T B) K)
    (x : U → A ⊕ T → K) (v : B → A ⊕ T → K) (φ : U ⊕ B → D → K) (b : B) (d : D) :
    phi F (liftOwners P x v) φ (.inl (.inr b,d)) = φ (.inr b) d := by
  simp [phi,Fintype.sum_sum_type,liftOwners,join,Pi.single_apply]

variable [Fintype A] [Fintype T] [Fintype P]

/-- All tests are made against the very same actual owner list. -/
structure Tests (F : Matrix D (Expanded A P T B) K)
    (X : U ⊕ B → Expanded A P T B → K) (z : B → D → K) : Prop where
  owner_rank : Function.Surjective (of X).mulVec
  assigned : ∀ b, F *ᵥ X (.inr b) = z b
  injective : ∀ φ : U ⊕ B → D → K,
    (∀ u, ∑ d, φ u d * (F *ᵥ X u) d = 0) → phi F X φ = 0 → φ = 0
  scalar : ∀ (φ : U ⊕ B → D → K) (p : P), phi F X φ (.inr (.inr p)) = 0
  tail : ∀ φ : U ⊕ B → D → K, (∀ u, ∑ d, φ u d * (F *ᵥ X u) d = 0) →
    ∀ b, ∑ d, phi F X φ (.inl (.inr b,d)) * z b d = 0

variable [DecidableEq A] [DecidableEq T]

theorem realize_tests (F : Matrix D (Expanded A P T B) K) (x : U → A ⊕ T → K)
    (hf : Frame (base F) x) (hr : Function.Surjective (of x).mulVec)
    (z : B → D → K) :
    ∃ v : B → A ⊕ T → K, Tests F (liftOwners P x v) z := by
  classical
  obtain ⟨v,hv⟩ := prescribe_images F x hf.1 z
  refine ⟨v,lift_owner_rank P x v hr,hv,
    (lift_interpolation F x v hf.2.2).phi_zero,anchor_test F x v,?_⟩
  intro φ hφ b
  simp_rw [tail_entry,← hv]
  exact hφ (.inr b)

/-- The tests remain available after intersecting with arbitrary nonempty
opens on the *same* raw frame/owner family, for every assignment of tail
image vectors.  The freeness requirement is a right-inverse property for
this one restricted block, not a separate general-position assumption. -/
theorem generic_tests (F : Matrix D (Expanded A P T B) (MvPolynomial σ K))
    (x : U → A ⊕ T → MvPolynomial σ K) (free : FreePair (base F) x)
    (hd : 1 ≤ Fintype.card D) (hsize : Fintype.card D ≤ Fintype.card A+Fintype.card T)
    (hu : Fintype.card U ≤ Fintype.card A+Fintype.card T)
    (hc : (Fintype.card A+Fintype.card U)*(Fintype.card D-1)+1 ≤
      (Fintype.card A+Fintype.card T)*Fintype.card D) :
    Contact.Generic (fun w : σ → K =>
      ∀ z : B → D → K, ∃ v : B → A ⊕ T → K,
        Tests (F.map (eval w)) (liftOwners P (fun i j => eval w (x i j)) v) z) := by
  apply (generic_with_owner_rank (base F) x free hd hsize hc).mono
  rintro w ⟨hf,hr⟩ z
  have he : (base F).map (eval w) = base (F.map (eval w)) := by
    ext d j
    cases j <;> rfl
  rw [he] at hf
  exact realize_tests _ _ hf (hr hu) z

#print axioms realize_tests
#print axioms generic_tests
end
end RectangularH3.Projective
