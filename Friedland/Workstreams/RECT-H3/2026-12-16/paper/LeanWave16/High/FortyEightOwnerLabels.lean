import FortyEightOwnerCuts

/-!
One common choice of actual first marks, indexed by their original labels.
A global general-position list restricts to every ordered tuple of distinct
columns. There is no independent choice of marks at each tuple.
-/
namespace RectangularH3.FortyEight
open Matrix MvPolynomial Module
noncomputable section
variable {n a q r b : ℕ} {K : Type*} [Field K]

theorem Joint.restrict {f : Fin b → Fin q → Dual K (Fin a → K)} (h : Joint a f)
    (e : Fin n ↪ Fin b) : Joint a (fun i => f (e i)) := by
  intro S hs
  let g := e.prodMap (Function.Embedding.refl (Fin q))
  let U := S.image g
  have hI := h U (Finset.card_image_le.trans hs)
  let t : S → U := fun s => ⟨g s.val,Finset.mem_image_of_mem _ s.property⟩
  have ht : Function.Injective t := by
    intro x y he
    exact Subtype.ext (g.injective (congrArg Subtype.val he))
  unfold LinearIndepOn at hI
  exact hI.comp t ht

abbrev OwnerLabels (p : Fin b → ℕ) := Σ i, Fin (p i)

def actualOwners {R : Type*} (p : Fin b → ℕ) (e : OwnerLabels p ↪ Fin r)
    (x : Fin r × Fin a → R) (i : Fin b) : Matrix (Fin (p i)) (Fin a) R :=
  of fun j k => x (e ⟨i,j⟩,k)

theorem owners_free (p : Fin b → ℕ) (e : OwnerLabels p ↪ Fin r)
    (A : ∀ i, Matrix (Fin (p i)) (Fin a) K) :
    ∃ x : Fin r × Fin a → K, ∀ i, (actualOwners p e X i).map (eval x) = A i := by
  let g := e.prodMap (Function.Embedding.refl (Fin a))
  let f : OwnerLabels p × Fin a → K := fun t => A t.1.1 t.1.2 t.2
  let x := Function.extend g f (fun _ => 0)
  refine ⟨x,?_⟩
  intro i
  ext j k
  change eval x (X (g (⟨i,j⟩,k))) = A i j k
  rw [eval_X]
  exact g.injective.extend_apply f (fun _ => 0) (⟨i,j⟩,k)

theorem owner_rank_of_surj {p : ℕ} (A : Matrix (Fin p) (Fin a) K)
    (h : Function.Surjective A.mulVec) :
    finrank K (ownerPlane A) = a-p := by
  have hi : LinearIndependent K A.row :=
    LinearIndependent.of_comp (dotProductBilin K K) (surj_rows_li A h)
  have ht := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span K (Set.range A.row))
  rw [finrank_span_eq_card hi,Fintype.card_fin,finrank_pi,Fintype.card_fin] at ht
  unfold ownerPlane
  omega

theorem generic_labels (K : Type*) [Field K] [Infinite K]
    (p : Fin b → ℕ) (e : OwnerLabels p ↪ Fin r) (hp : ∀ i, p i+q ≤ a) :
    Contact.Generic (fun x : Fin r × Fin a → K =>
      (∀ i, finrank K (ownerPlane (actualOwners p e x i)) = a-p i) ∧
      ∀ n : ℕ, ∀ t : Fin (n+1) ↪ Fin b,
        ProductBound q (fun i => ownerPlane (actualOwners p e x (t i)))) := by
  classical
  let A : ∀ i, Matrix (Fin (p i)) (Fin a) (MvPolynomial (Fin r × Fin a) K) :=
    actualOwners p e X
  have hx (x : Fin r × Fin a → K) (i : Fin b) :
      (A i).map (eval x) = actualOwners p e x i := by
    ext j k
    simp [A,actualOwners]
  have hfree : ∀ (A' : ∀ i, Matrix (Fin (p i)) (Fin a) K),
      ∃ x : Fin r × Fin a → K, ∀ i, (A i).map (eval x) = A' i := owners_free p e
  have hrank (i : Fin b) :
      Contact.Generic (fun x : Fin r × Fin a → K => Function.Surjective ((A i).map (eval x)).mulVec) := by
    let u (j : Fin b) : Fin (p j) ↪ Fin a :=
      Fin.castLEEmb (show p j ≤ a from (Nat.le_add_right _ _).trans (hp j))
    obtain ⟨x,h⟩ := hfree (fun j => unitRows K (u j))
    apply Contact.generic_surjective
    refine ⟨x,?_⟩
    rw [h]
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,unitRows_gram K (u i)⟩
  apply ((Contact.generic_forall hrank).and (generic_owner_lists p hp A hfree)).mono
  rintro x ⟨h,⟨f,hf,hg⟩⟩
  simp_rw [hx] at h hf
  refine ⟨fun i => owner_rank_of_surj _ (h i),?_⟩
  intro m t C
  exact cut_product_bound _ C (fun i => f (t i)) (fun i => hf (t i)) (hg.restrict t)

#print axioms generic_labels
end
end RectangularH3.FortyEight
