import ProjectiveTests

/-!
The local part of PROJECTIVE_RECORD (P), expressed in the dimensions of the
paper. Numerical cuts are ordinary Nat inequalities written additively, not
truncated upper bounds. The actual common frame includes omitted axes.
-/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section

/-- The sharp count including the n≤a' branch, the k≤q branch, and d'=1. -/
theorem local_arithmetic {a k q p u d r : ℕ}
    (hp : p ≤ k) (hpq : p ≤ q) (hu : k+u ≤ a) (hq : q ≤ d)
    (hr : 1 ≤ r) (hrd : r ≤ d)
    (hwidth : p+u+d ≤ a) (hcost : p+u+(k-q)*(d-1)+1 ≤ a) :
    r ≤ k-p + (a-k-u) ∧ a-q-u ≤ k-p + (a-k-u) ∧
    (k-p+(a-q-u))*(r-1)+1 ≤ (k-p+(a-k-u))*r := by
  let t := k-p+(a-k-u)
  have ht : a = p+u+t := by unfold t; omega
  have h1 : k-p+(a-q-u) ≤ t+(k-q) := by unfold t; omega
  have h2 := Nat.mul_le_mul_right (r-1) h1
  rw [Nat.add_mul t] at h2
  have h3 := Nat.mul_le_mul_left (k-q) (Nat.sub_le_sub_right hrd 1)
  have h4 : t*r = t*(r-1)+t := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hr]
  change r ≤ t ∧ a-q-u ≤ t ∧ _ ≤ t*r
  omega

abbrev LocalParameters (A P T B U D : Type*) :=
  (D × Expanded A P T B) ⊕ (U × (A ⊕ T))

def fullFrame {K A P T B U D : Type*} (w : LocalParameters A P T B U D → K) :
    Matrix D (Expanded A P T B) K := of fun d j => w (.inl (d,j))

def retainedOwners {K A P T B U D : Type*} (w : LocalParameters A P T B U D → K) :
    U → A ⊕ T → K := fun u j => w (.inr (u,j))

/-- Genuine owner vectors, both types of annihilating coordinate test, and
injectivity of Φ, all at once with the prescribed omitted tail images. -/
theorem local_tests (K A P T B U D : Type*) [Field K] [Fintype A] [Fintype P]
    [Fintype T] [Fintype B] [Fintype U] [Fintype D] [DecidableEq B]
    (hd : 1 ≤ Fintype.card D) (hsize : Fintype.card D ≤ Fintype.card A+Fintype.card T)
    (hu : Fintype.card U ≤ Fintype.card A+Fintype.card T)
    (hc : (Fintype.card A+Fintype.card U)*(Fintype.card D-1)+1 ≤
      (Fintype.card A+Fintype.card T)*Fintype.card D) :
    Contact.Generic (fun w : LocalParameters A P T B U D → K =>
      ∀ z : B → D → K, ∃ v : B → A ⊕ T → K,
        Tests (fullFrame w) (liftOwners P (retainedOwners w) v) z) := by
  classical
  let F : Matrix D (Expanded A P T B) (MvPolynomial (LocalParameters A P T B U D) K) :=
    of fun d j => X (.inl (d,j))
  let x : U → A ⊕ T → MvPolynomial (LocalParameters A P T B U D) K :=
    fun i j => X (.inr (i,j))
  have hf : FreePair (base F) x := by
    intro G y
    let H : Matrix D (Expanded A P T B) K := joinMatrix G 0 0
    refine ⟨Sum.elim (fun p => H p.1 p.2) (fun p => y p.1 p.2),?_,?_⟩
    · ext d j
      cases j <;> simp [base,F,H,joinMatrix,join]
    · funext u j
      simp [x]
  apply (generic_tests F x hf hd hsize hu hc).mono
  intro w hw
  have hF : F.map (eval w) = fullFrame w := by
    ext d j
    simp [F,fullFrame]
  have hx : (fun i j => eval w (x i j)) = retainedOwners w := by
    funext i j
    simp [x,retainedOwners]
  rwa [hF,hx] at hw

/-- Numerical specialization. k selected anchors, p omitted anchor positions,
u omitted tails, a−q owners, r=q_l actual output dimension; d is only the
common bound. All inequalities are weak, so equality in either gate is covered. -/
theorem projective_record_local (K : Type*) [Field K] {a k q p u d r : ℕ}
    (hp : p ≤ k) (hpq : p ≤ q) (hu : k+u ≤ a) (hq : q ≤ d)
    (hr : 1 ≤ r) (hrd : r ≤ d)
    (hwidth : p+u+d ≤ a) (hcost : p+u+(k-q)*(d-1)+1 ≤ a) :
    Contact.Generic (fun w : LocalParameters (Fin (k-p)) (Fin p) (Fin (a-k-u))
        (Fin u) (Fin (a-q-u)) (Fin r) → K =>
      ∀ z : Fin u → Fin r → K, ∃ v : Fin u → Fin (k-p) ⊕ Fin (a-k-u) → K,
        Tests (fullFrame w) (liftOwners (Fin p) (retainedOwners w) v) z) := by
  obtain ⟨hs,hv,hc⟩ := local_arithmetic hp hpq hu hq hr hrd hwidth hcost
  apply local_tests
  · simpa only [Fintype.card_fin] using hr
  · simpa only [Fintype.card_fin] using hs
  · simpa only [Fintype.card_fin] using hv
  · simpa only [Fintype.card_fin] using hc

#print axioms projective_record_local
end
end RectangularH3.Projective
