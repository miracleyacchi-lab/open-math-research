import X2NearNextBankActual1237
import X2NearFullBankPivot1300
import X2NearUniversalCompensation1237

namespace RectangularH3.X2
open MvPolynomial
open scoped BigOperators

variable {a b c r m n d : ℕ} {I J : Type*} [Fintype J] [DecidableEq J]

/-- A genuine zero-carry local receiver can be lifted to the universal
compensation chart without changing its own or any protectedMarks marks.
The only second factors allowed to move lie on the original next-label
embedding. This gives a local specialization of one raw polynomial
family; it does not glue distinct receivers' local witnesses. -/
theorem near_local_original_raw1300
    (g : Fin a) (P : (Fin b → ℂ) →ₗ[ℂ] (I → ℂ))
    (Q : (Fin c → ℂ) →ₗ[ℂ] (J → ℂ))
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : Fin m → Fin r) (pn : Fin n ↪ Fin r)
    (protectedMarks : Set (Fin r))
    (hDis : Disjoint (Set.range p) (Set.range pn))
    (hProtected : Disjoint protectedMarks (Set.range pn))
    (s : Fin m → ℂ) (dir : Fin a → ℂ) (tilt : Fin n → Fin a → ℂ)
    (w : Fin d → Fin m → ℂ) (v : Fin d → Fin n → ℂ)
    (hBudget : b + d ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (y ∘ p))) + n)
    (hCancel : ∀ l i, (∑ j, w l j * y (p j) i) + ∑ j, v l j * y (pn j) i = 0) :
    ∃ (y' : Fin r → Fin b → ℂ) (t : NearCompExtra1237 b m n d → ℂ),
      (∀ pt, pt ∉ Set.range pn → y' pt = y pt) ∧
      (∀ pt ∈ protectedMarks, y' pt = y pt) ∧
      (∀ j, y' (p j) = y (p j)) ∧
      (∀ l, (fun j => eval (Sum.elim (fun a => y' a.1 a.2) t)
        (nearUniversalCompensation1237 p pn l j)) = Sum.elim (w l) (v l)) ∧
      nearNativePhysical0922 g P Q y' z p id pn s dir tilt w v 0 =
        nearNativePhysical0922 g P Q y z p id pn s dir tilt w v 0 := by
  obtain ⟨y',hOld,hP,hCancellation,hFull⟩ :=
    near_next_bank_actual1237 y p pn hDis w v hBudget hCancel
  obtain ⟨pick,hPick⟩ := near_full_bank_pivot1300 y' p pn hFull
  obtain ⟨t,ht⟩ := near_universal_compensation_lift1237 p pn y' pick hPick w v hCancellation
  exact ⟨y',t,hOld,fun pt hp => hOld pt (fun h => Set.disjoint_left.mp hProtected hp h),
    hP,ht,near_native_zero_next_bank_unchanged1237 g P Q y y' z p id pn s dir tilt w v hP⟩

#print axioms near_local_original_raw1300
end RectangularH3.X2
