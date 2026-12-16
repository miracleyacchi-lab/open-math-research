import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases

/-! Exact change-of-coordinates argument for three blocks replacing one
mark. No quotient basis in a moving kernel is chosen. -/
namespace RectangularH3.Four
noncomputable section

variable {P : Type*} [DecidableEq P]
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

abbrev Two := Fin 2 → ℂ
abbrev Coeff (P : Type*) := P × Fin 2 → ℂ

def exclusive (p : P) : Coeff P →ₗ[ℂ] Two where
  toFun v i := v (p,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def single (p : P) : Two →ₗ[ℂ] Coeff P where
  toFun v i := if i.1 = p then v i.2 else 0
  map_add' v w := by funext i; by_cases h : i.1 = p <;> simp [h]
  map_smul' t v := by funext i; by_cases h : i.1 = p <;> simp [h]

theorem exclusive_single (p : P) (u : Two) :
    exclusive p (single p u) = u := by
  funext i
  simp [exclusive,single]

def transfer (p : P) (E F : Coeff P ≃ₗ[ℂ] W) : Two →ₗ[ℂ] Two :=
  (exclusive p).comp (E.symm.toLinearMap.comp (F.toLinearMap.comp (single p)))

theorem transfer_injective (p : P) (E F : Coeff P ≃ₗ[ℂ] W)
    (h : ∀ v, exclusive p v = 0 → E v = F v) :
    Function.Injective (transfer p E F) := by
  intro u v huv
  have he : transfer p E F (u-v) = 0 := by
    rw [map_sub,huv,sub_self]
  let w := E.symm (F (single p (u-v)))
  have hw : exclusive p w = 0 := he
  have h' : E w = F (single p (u-v)) := E.apply_symm_apply _
  rw [h w hw] at h'
  have hEq := F.injective h'
  apply sub_eq_zero.mp
  rw [← exclusive_single p (u-v),← hEq,hw]

def pivotChange (p : P) (E F : Coeff P ≃ₗ[ℂ] W)
    (h : ∀ v, exclusive p v = 0 → E v = F v) : Two ≃ₗ[ℂ] Two :=
  LinearEquiv.ofBijective (transfer p E F) ⟨transfer_injective p E F h,
    LinearMap.surjective_of_injective (transfer_injective p E F h)⟩

def evaluate (i : Fin 2) : Two →ₗ[ℂ] ℂ where
  toFun u := u i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def probe (p : P) (E F : Coeff P ≃ₗ[ℂ] W)
    (h : ∀ v, exclusive p v = 0 → E v = F v) (i : Fin 2) : Two →ₗ[ℂ] ℂ :=
  (evaluate i).comp (pivotChange p E F h).symm.toLinearMap

theorem probe_apply (p : P) (E F : Coeff P ≃ₗ[ℂ] W)
    (h : ∀ v, exclusive p v = 0 → E v = F v)
    (v : Coeff P) (u : Two) (i : Fin 2) (he : E v + F (single p u) = 0) :
    probe p E F h i (exclusive p v) = -u i := by
  have hv : v = E.symm (F (single p (-u))) := by
    apply E.injective
    rw [E.apply_symm_apply,map_neg,map_neg]
    exact eq_neg_of_add_eq_zero_left he
  rw [hv]
  change probe p E F h i (pivotChange p E F h (-u)) = _
  change (pivotChange p E F h).symm (pivotChange p E F h (-u)) i = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

def twoUnit (i : Fin 2) : Two := fun j => if j = i then 1 else 0

theorem probe_coords (L : Two →ₗ[ℂ] ℂ) (u : Two) :
    L u = L (twoUnit 0)*u 0 + L (twoUnit 1)*u 1 := by
  have he : u = u 0 • twoUnit 0 + u 1 • twoUnit 1 := by
    funext i
    fin_cases i <;> simp [twoUnit]
  conv_lhs => rw [he]
  simp [mul_comm]

#print axioms probe_apply
end
end RectangularH3.Four
