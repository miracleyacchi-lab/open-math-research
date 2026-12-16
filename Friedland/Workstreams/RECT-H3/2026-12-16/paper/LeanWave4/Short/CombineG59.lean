import RowTopG59
import FillG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {b c d q : ℕ}

/-- For any local old-column and derivative-column lists satisfying the
explicit independent completion, the resulting quotient span contains
every two-strip vector. No genericity or dimension argument is assumed. -/
theorem combine_strips (S : Submodule ℂ (CornerRow b c → ℂ))
    (y : Fin d → Fin b → ℂ) (z : Fin d → Fin c → ℂ)
    (u : Fin q → Fin b → ℂ) (v : Fin q → Fin c → ℂ)
    (hy : ∀ s, strip (y s) 0 ∈ S) (hz : ∀ s, strip 0 (z s) ∈ S)
    (hv : ∀ t, strip (u t) (v t) ∈ S)
    (hf : ∀ (Y : Fin b → ℂ) (Z : Fin c → ℂ), ∃ α β : Fin d → ℂ, ∃ γ : Fin q → ℂ,
      (∀ j, Y j = (∑ s, α s * y s j) + ∑ t, γ t * u t j) ∧
      (∀ l, Z l = (∑ s, β s * z s l) + ∑ t, γ t * v t l)) :
    ∀ U V, strip U V ∈ S := by
  intro U V
  obtain ⟨α,β,γ,hα,hβ⟩ := hf U V
  have ha := S.sum_mem (t := Finset.univ) (fun s _ => S.smul_mem (α s) (hy s))
  have hb := S.sum_mem (t := Finset.univ) (fun s _ => S.smul_mem (β s) (hz s))
  have hc := S.sum_mem (t := Finset.univ) (fun t _ => S.smul_mem (γ t) (hv t))
  convert S.add_mem (S.add_mem ha hb) hc using 1
  funext w
  rcases w with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩
  · simp [strip]
  · cases f
    · simp [strip]
    · simpa [strip] using hα j
  · cases e
    · simp [strip]
    · simpa [strip] using hβ l

#print axioms combine_strips
end
end RectangularH3.G59
