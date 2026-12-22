import X2NearNextBankExtend1237
import X2NearCompensationChart1237
import X2NearPhysicalRead0922

namespace RectangularH3.X2
open Module LinearMap

variable {b r m n d : ℕ} {K : Type*} [Field K]

/-- Complete the actual full pair bank on the original next-owner labels.
All labels outside pn, in particular p, are unchanged. The evaluation
on each compensation vector and all original cancellation equations
are preserved. This is a *local* polynomial witness construction, not
permission to replace independently constructed data at a final common
configuration. -/
theorem near_next_bank_actual1237
    (y : Fin r → Fin b → K)
    (p : Fin m → Fin r) (pn : Fin n ↪ Fin r)
    (hDis : Disjoint (Set.range p) (Set.range pn))
    (w : Fin d → Fin m → K) (v : Fin d → Fin n → K)
    (hBudget : b + d ≤ finrank K (Submodule.span K (Set.range (y ∘ p))) + n)
    (hCancel : ∀ l i, (∑ j, w l j * y (p j) i) + ∑ j, v l j * y (pn j) i = 0) :
    ∃ y' : Fin r → Fin b → K,
      (∀ pt, pt ∉ Set.range pn → y' pt = y pt) ∧
      (∀ j, y' (p j) = y (p j)) ∧
      (∀ l i, (∑ j, w l j * y' (p j) i) + ∑ j, v l j * y' (pn j) i = 0) ∧
      (Submodule.span K (Set.range (y' ∘ p)) ⊔ Submodule.span K (Set.range (y' ∘ pn)) = ⊤) := by
  classical
  let U := Submodule.span K (Set.range (y ∘ p))
  let B := Pi.basisFun K (Fin n)
  let F : (Fin n → K) →ₗ[K] (Fin b → K) := Fintype.linearCombination K (y ∘ pn)
  obtain ⟨F',hPres,hFull⟩ := near_next_bank_extend1237 U v F hBudget
  let y' := Function.extend pn (F' ∘ B) y
  have hOld (pt) (h : pt ∉ Set.range pn) : y' pt = y pt := by
    exact Function.extend_apply' _ _ _ h
  have hP (j) : y' (p j) = y (p j) :=
    hOld (p j) (fun he => Set.disjoint_left.mp hDis ⟨j,rfl⟩ he)
  have hPN (j) : y' (pn j) = F' (B j) := pn.injective.extend_apply (F' ∘ B) y j
  have hmap : Fintype.linearCombination K (y' ∘ pn) = F' := by
    apply B.ext
    intro j
    rw [show B j = Pi.single j 1 from Pi.basisFun_apply K (Fin n) j,
      Fintype.linearCombination_apply_single, one_smul]
    simpa only [Function.comp_apply, B, Pi.basisFun_apply] using hPN j
  have hcancel (l : Fin d) (i : Fin b) :
      (∑ j, w l j * y' (p j) i) + ∑ j, v l j * y' (pn j) i = 0 := by
    simp_rw [hP]
    have h := congrFun (hPres l) i
    rw [← hmap] at h
    change (Fintype.linearCombination K (y' ∘ pn) (v l)) i =
      (Fintype.linearCombination K (y ∘ pn) (v l)) i at h
    have hh : (∑ j, v l j * y' (pn j) i) = ∑ j, v l j * y (pn j) i := by
      simpa [Fintype.linearCombination_apply, Pi.smul_apply, smul_eq_mul] using h
    rw [hh]
    exact hCancel l i
  refine ⟨y',hOld,hP,hcancel,?_⟩
  rw [show y' ∘ p = y ∘ p from funext hP]
  change U ⊔ Submodule.span K (Set.range (y' ∘ pn)) = ⊤
  rw [← Fintype.range_linearCombination, hmap]
  exact hFull

/-- The zero-carry physical matrix is unchanged when only next-owner
points are used to supply the full ambient compensation pivot. -/
theorem near_native_zero_next_bank_unchanged1237
    {a c : ℕ} {H I J : Type*} [Fintype J] [DecidableEq J]
    (g : Fin a) (P : (Fin b → ℂ) →ₗ[ℂ] (I → ℂ))
    (Q : (Fin c → ℂ) →ₗ[ℂ] (J → ℂ))
    (y y' : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : H → Fin r) (basic : Fin m → H) (pn : Fin n → Fin r) (s : H → ℂ)
    (dir : Fin a → ℂ) (tilt : Fin n → Fin a → ℂ)
    (w : Fin d → Fin m → ℂ) (v : Fin d → Fin n → ℂ)
    (hy : ∀ h, y' (p h) = y (p h)) :
    nearNativePhysical0922 g P Q y' z p basic pn s dir tilt w v 0 =
      nearNativePhysical0922 g P Q y z p basic pn s dir tilt w v 0 := by
  ext i j
  cases j with
  | inl h => simp [nearNativePhysical0922,hy]
  | inr q => simp [nearNativePhysical0922,literal_quartic_physical_read_0245,hy]

#print axioms near_native_zero_next_bank_unchanged1237
#print axioms near_next_bank_actual1237
end RectangularH3.X2
