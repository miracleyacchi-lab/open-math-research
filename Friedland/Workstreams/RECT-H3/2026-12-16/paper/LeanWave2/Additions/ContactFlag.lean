import ContactQuotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The CROSS_COST §1 flag loss via a single reference arm.
No interchangeability of ranks is needed; the hypothesis is just an
upper bound on the increment after the chosen arm. -/

namespace RectangularH3.Contact
open Module
variable {K V T : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem flag_bound (U : Submodule K V) (W : T → Submodule K V)
    (L : Finset T) (δ : ℕ)
    (h : ∀ t ∈ L, finrank K ↥(U ⊔ W t) ≤ finrank K U + δ) :
    finrank K ↥(U ⊔ L.sup W) ≤ finrank K U + L.card * δ := by
  classical
  induction L using Finset.induction with
  | empty => rw [Finset.sup_empty, sup_bot_eq]; simp
  | @insert t L ht ih =>
    have hi := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have ht' := h t (Finset.mem_insert_self _ _)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ W t) (U ⊔ L.sup W)
    have hu := Submodule.finrank_mono (show U ≤ (U ⊔ W t) ⊓ (U ⊔ L.sup W) from
      le_inf le_sup_left le_sup_left)
    have he : (U ⊔ W t) ⊔ (U ⊔ L.sup W) = U ⊔ (W t ⊔ L.sup W) := by
      rw [sup_assoc, ← sup_assoc (W t), sup_comm (W t) U, ← sup_assoc, sup_left_idem, sup_assoc]
    rw [he] at hdim
    rw [Finset.sup_insert,Finset.card_insert_of_notMem ht,Nat.succ_mul]
    omega

theorem flag_loss [Fintype T] (W : T → Submodule K V) (i : T)
    (full : Finset.univ.sup W = ⊤) (δ : ℕ)
    (h : ∀ j, j ≠ i → finrank K ↥(W i ⊔ W j) ≤ finrank K (W i) + δ) :
    finrank K V - finrank K (W i) ≤ (Fintype.card T - 1) * δ := by
  classical
  have h' := flag_bound (W i) W (Finset.univ.erase i) δ
      (fun j hj => h j (Finset.mem_erase.mp hj).1)
  rw [← Finset.sup_insert, Finset.insert_erase (Finset.mem_univ i), full,
    finrank_top, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h'
  omega

#print axioms flag_loss
end RectangularH3.Contact

namespace RectangularH3.Contact
open Module

/-- The first CROSS_COST bound holds without a pair-rank assumption.
The rank ceiling w need only hold on the selected marks. -/
theorem quotient_flag_loss {K V A B R T : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype T] [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B]
    (s : T ↪ R) (x : R → A → K) (y : R → B → K)
    (h : Function.Surjective (pairMatrix s x y).mulVec)
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (hr : ∀ r, Q (radial x y r) = 0) (i : T) (w : ℕ)
    (hw : ∀ j, finrank K (imageArm Q x y (s j)) ≤ w) :
    finrank K V - w ≤ (Fintype.card T - 1) * w := by
  refine le_trans (Nat.sub_le_sub_left (hw i) (finrank K V)) ?_
  apply flag_loss (fun q => imageArm Q x y (s q)) i (quotient_span s x y h Q hQ hr) w
  intro j _
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (imageArm Q x y (s i)) (imageArm Q x y (s j))
  have hj := hw j
  omega

#print axioms quotient_flag_loss
end RectangularH3.Contact
