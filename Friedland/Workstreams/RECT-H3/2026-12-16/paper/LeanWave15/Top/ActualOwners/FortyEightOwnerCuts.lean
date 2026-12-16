import FortyEightOwnerGeneric
import FortyEightOwnerElim

/-!
FORTYEIGHT §3 for actual parent planes determined by disjoint free
owner marks. The final open is on the owner parameters alone. The bound
then holds for *every* family of cuts, including correlated moving cuts.
-/
namespace RectangularH3.FortyEight
open Matrix MvPolynomial Module
noncomputable section
variable {n a q : ℕ} {K σ : Type*} [Field K] [Infinite K]

theorem generic_owner_lists (p : Fin n → ℕ) (hp : ∀ i, p i+q ≤ a)
    (A : ∀ i, Matrix (Fin (p i)) (Fin a) (MvPolynomial σ K))
    (free : ∀ (A' : ∀ i, Matrix (Fin (p i)) (Fin a) K),
      ∃ x : σ → K, ∀ i, (A i).map (eval x) = A' i) :
    Contact.Generic (fun x : σ → K =>
      ∃ f : Fin n → Fin q → Dual K (Fin a → K),
        (∀ i j, f i j ∈ ownerPlane ((A i).map (eval x))) ∧ Joint a f) := by
  let T := Fin n × Fin q × Fin a
  let U : ∀ i, Matrix (Fin (p i)) (Fin a) (MvPolynomial (σ ⊕ T) K) :=
    fun i => (A i).map (rename Sum.inl)
  let F : Fin n → Matrix (Fin q) (Fin a) (MvPolynomial (σ ⊕ T) K) :=
    fun i => of (fun j k => X (Sum.inr (i,j,k)))
  have base (x : σ → K) (y : T → K) (i : Fin n) :
      (U i).map (eval (Sum.elim x y)) = (A i).map (eval x) := by
    ext j k
    simp [U,eval_rename,Function.comp_def]
  have extfree : ∀ (A' : ∀ i, Matrix (Fin (p i)) (Fin a) K)
      (F' : Fin n → Matrix (Fin q) (Fin a) K), ∃ z : σ ⊕ T → K,
      (∀ i, (U i).map (eval z) = A' i) ∧ (∀ i, (F i).map (eval z) = F' i) := by
    intro G H
    obtain ⟨x,hx⟩ := free G
    let y : T → K := fun t => H t.1 t.2.1 t.2.2
    refine ⟨Sum.elim x y, fun i => (base x y i).trans (hx i),?_⟩
    intro i
    ext j k
    simp [F,y]
  obtain ⟨y,hy⟩ := freeze_aux (generic_joint p hp U F extfree)
  apply hy.mono
  intro x h
  simp_rw [base] at h
  exact ⟨_,fun i j => owner_member _ _ j,h⟩

def ProductBound (q : ℕ) (P : Fin (n+1) → Submodule K (Dual K (Fin a → K))) : Prop :=
  ∀ C : Fin (n+1) → Submodule K (Dual K (Fin a → K)),
    B (n+1) q a - (∑ i, (finrank K (P i) - finrank K
      (P i ⊓ C i : Submodule K (Dual K (Fin a → K))))) * B n q a ≤
      finrank K (productSpace fun i => P i ⊓ C i)

theorem generic_owner_cuts (p : Fin (n+1) → ℕ) (hp : ∀ i, p i+q ≤ a)
    (A : ∀ i, Matrix (Fin (p i)) (Fin a) (MvPolynomial σ K))
    (free : ∀ (A' : ∀ i, Matrix (Fin (p i)) (Fin a) K),
      ∃ x : σ → K, ∀ i, (A i).map (eval x) = A' i) :
    Contact.Generic (fun x : σ → K =>
      ProductBound q fun i => ownerPlane ((A i).map (eval x))) := by
  apply (generic_owner_lists p hp A free).mono
  rintro x ⟨f,hf,hg⟩ C
  exact cut_product_bound _ C f hf hg

#print axioms generic_owner_lists
#print axioms generic_owner_cuts
end
end RectangularH3.FortyEight
