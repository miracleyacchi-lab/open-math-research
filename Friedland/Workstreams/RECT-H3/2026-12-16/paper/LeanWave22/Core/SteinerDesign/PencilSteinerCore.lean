import PencilHeteroLocal
import Mathlib.Tactic.FinCases

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

variable {t : ℕ}

def moment (i : Fin t) : Fin 3 → ℂ := fun j => (i.val : ℂ)^j.val

theorem three_dirs {u v w : Fin t} (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (x : Fin 3 → ℂ) :
    ∃ α β γ : ℂ, x = α • moment u + β • moment v + γ • moment w := by
  let X : ℂ := u.val
  let Y : ℂ := v.val
  let Z : ℂ := w.val
  have neq {i j : Fin t} (h : i≠j) : ((j.val : ℂ) - i.val) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    apply h
    exact Fin.ext (by exact_mod_cast e.symm)
  let γ := (x 2-(X+Y)*x 1+X*Y*x 0)/((Z-X)*(Z-Y))
  let β := (x 1-X*x 0-(Z-X)*γ)/(Y-X)
  let α := x 0-β-γ
  have H : β*(Y-X)=x 1-X*x 0-(Z-X)*γ :=
    div_mul_cancel₀ _ (neq huv)
  have G : γ*((Z-X)*(Z-Y))=x 2-(X+Y)*x 1+X*Y*x 0 :=
    div_mul_cancel₀ _ (mul_ne_zero (neq huw) (neq hvw))
  refine ⟨α,β,γ,?_⟩
  funext j
  fin_cases j
  · simp [moment,α]; ring
  · change x 1 = α*(X^1)+β*(Y^1)+γ*(Z^1)
    dsimp only [α]
    linear_combination -H
  · change x 2 = α*(X^2)+β*(Y^2)+γ*(Z^2)
    dsimp only [α]
    linear_combination -G - (X+Y)*H

variable {I J : Type*} [DecidableEq I] [DecidableEq J]
variable (S : Submodule ℂ (I × J × Fin 3 → ℂ))

theorem three_cell (i : I) (j : J) {u v w : Fin t} (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hu : cell i j (moment u) ∈ S) (hv : cell i j (moment v) ∈ S)
    (hw : cell i j (moment w) ∈ S) (x : Fin 3 → ℂ) : cell i j x ∈ S := by
  obtain ⟨α,β,γ,rfl⟩ := three_dirs huv huw hvw x
  have E : cell i j (α • moment u + β • moment v + γ • moment w) =
      α • cell i j (moment u) + β • cell i j (moment v) + γ • cell i j (moment w) := by
    funext p
    simp only [cell,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [E]
  exact S.add_mem (S.add_mem (S.smul_mem _ hu) (S.smul_mem _ hv)) (S.smul_mem _ hw)

/-- A common 3-vector on each neighboring pair, with a different owner
direction at each of the three cells, supplies the full 9-dimensional block. -/
theorem chain (i₁ i₂ i₃ : I) (j₁ j₂ j₃ : J) {u v w : Fin t}
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hu : cell i₁ j₁ (moment u) ∈ S)
    (hv : cell i₂ j₂ (moment v) ∈ S)
    (hw : cell i₃ j₃ (moment w) ∈ S)
    (h₁ : ∀ x, cell i₁ j₁ x + cell i₂ j₂ x ∈ S)
    (h₂ : ∀ x, cell i₂ j₂ x + cell i₃ j₃ x ∈ S)
    (x : Fin 3 → ℂ) : cell i₁ j₁ x ∈ S ∧ cell i₂ j₂ x ∈ S ∧ cell i₃ j₃ x ∈ S := by
  have a₂ := (S.add_mem_iff_right hu).mp (h₁ (moment u))
  have b₁ := (S.add_mem_iff_left hv).mp (h₁ (moment v))
  have b₃ := (S.add_mem_iff_right hv).mp (h₂ (moment v))
  have c₂ := (S.add_mem_iff_left hw).mp (h₂ (moment w))
  have c₁ := (S.add_mem_iff_left c₂).mp (h₁ (moment w))
  have a₃ := (S.add_mem_iff_right a₂).mp (h₂ (moment u))
  exact ⟨three_cell S _ _ huv huw hvw hu b₁ c₁ x,
    three_cell S _ _ huv huw hvw a₂ hv c₂ x,
    three_cell S _ _ huv huw hvw a₃ b₃ hw x⟩

omit [DecidableEq I] [DecidableEq J] in
theorem split_weights (f g : I × J × Fin 3 → ℂ) {x y : ℂ} (hxy : x≠y)
    (h₀ : f+g∈S) (h₁ : x • f+y • g∈S) : f∈S ∧ g∈S := by
  have hy : y-x≠0 := sub_ne_zero.mpr (Ne.symm hxy)
  have E : x • f+y • g-x • (f+g)=(y-x) • g := by
    funext p
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h := S.sub_mem h₁ (S.smul_mem x h₀)
  rw [E] at h
  have hg : g∈S := by simpa only [inv_smul_smul₀ hy] using S.smul_mem (y-x)⁻¹ h
  exact ⟨(S.add_mem_iff_left hg).mp h₀,hg⟩

#print axioms chain
#print axioms split_weights
end
end RectangularH3.ShortPencil.Steiner
