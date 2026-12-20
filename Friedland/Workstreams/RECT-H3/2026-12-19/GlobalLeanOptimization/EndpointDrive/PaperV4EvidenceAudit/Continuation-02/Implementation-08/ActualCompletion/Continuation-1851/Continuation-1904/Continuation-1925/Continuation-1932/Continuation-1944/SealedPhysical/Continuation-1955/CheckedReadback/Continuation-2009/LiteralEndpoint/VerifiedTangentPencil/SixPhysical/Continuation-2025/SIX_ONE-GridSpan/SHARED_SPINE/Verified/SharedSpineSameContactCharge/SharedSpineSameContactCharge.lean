import SharedSpineSameFlag
import SharedSpineExactMovement

namespace RectangularH3.SharedSpine
open Module
open scoped TensorProduct

/-- Formula (4) where the contact-space dimension is not caller-chosen:
it is the finrank of the same literal contact tensor submodule M used by
the selected and outside flags. LIFTS contact identity and the Schubert
incidence count for the same labels remain genuine mathematical inputs. -/
theorem formula4_from_same_contact_flag
    {P S : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    {w m s H : ℕ} {ι : Type*}
    (F : Fin w → P) (J : Fin w → Submodule ℂ S)
    (hF : LinearIndependent ℂ F) (hJ : ∀ i, finrank ℂ (J i) = m)
    (C₀ : Submodule ℂ P) (hC₀ : ∀ i, F i ∈ C₀)
    (M : Submodule ℂ (P ⊗[ℂ] S))
    (hM : ∀ i (v : J i), F i ⊗ₜ[ℂ] (v : S) ∈ M)
    (Pout : ι → Submodule ℂ P) (Jout : ι → Submodule ℂ S)
    (hspan : (⨆ i, Jout i) = ⊤)
    (honto : ∀ i (u : P ⧸ C₀), ∃ p ∈ Pout i, C₀.mkQ p = u)
    (hMout : ∀ i {p : P} {v : S}, p ∈ Pout i → v ∈ Jout i → p ⊗ₜ[ℂ] v ∈ M)
    (hdim : finrank ℂ (P ⧸ C₀) = s) (hS : finrank ℂ S = H)
    (L c f r p j ν σ k : ℚ)
    (hL : 0 < L) (hLc : L < c) (hf : 0 < f) (hfL : f ≤ L)
    (hw : 0 < w) (hm : 0 < m) (hj : 0 ≤ j)
    (hH : m ≤ H) (hk : 0 ≤ k)
    (hν : 0 < ν) (hσ : 0 ≤ σ)
    (hrel : (m:ℚ)+j = L-(w:ℚ)) (hp : p=L+f-(H:ℚ)) (hw' : p=(w:ℚ)+(s:ℚ))
    (hslack : r*L = c*(L+f)+σ)
    (hcontact : r*(m:ℚ) = ν+σ+(c-p)*(H:ℚ)+(finrank ℂ M:ℚ))
    (hSchubert : k*((m:ℚ)+j)*(s:ℚ) ≤ p*(H:ℚ)) :
    k*(f/L) < (1+f/L)*(1/(1-L/c)+f/L) := by
  have hr := same_contact_flag_lower F J hF hJ C₀ hC₀ M hM Pout Jout hspan honto
    hMout hdim hS
  have hlow : (s:ℚ)*(H:ℚ)+(w:ℚ)*(m:ℚ) ≤ (finrank ℂ M:ℚ) := by exact_mod_cast hr
  exact formula4_of_contact_dimensions L c f r p (w:ℚ) (m:ℚ) j (s:ℚ) (H:ℚ) ν σ
    (finrank ℂ M:ℚ) k hL hLc hf hfL (by exact_mod_cast hw) (by exact_mod_cast hm) hj
    (by exact_mod_cast hH) hk hν hσ hrel hp hw' hslack hcontact hlow hSchubert

#print axioms formula4_from_same_contact_flag
end RectangularH3.SharedSpine
