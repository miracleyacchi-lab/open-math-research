import PathConstruction
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {ι : Type} {n N F H k w e t : ℕ} {low : Bool}

/-- An extra term that factors through the old pencil on either side
does not change the derivative from its kernel to its cokernel. -/
theorem invisible (A : Domain low n (H+1) k w e t →ₗ[ℂ] Target low n (H+1) k w e t)
    (L : Module.End ℂ (Target low n (H+1) k w e t))
    (U : Module.End ℂ (Domain low n (H+1) k w e t)) (x : Source n (H+1) k) :
    let J := family low n (H+1) k w e t
    let P := project low n (H+1) k w e t
    let y := put low n (H+1) k w e t x
    P ((A + L.comp J + J.comp U) y) = P (A y) := by
  have h := mem_ker.mp (put_ker low n (H+1) k w e t x)
  have z := DFunLike.congr_fun (project_zero low n (H+1) k w e t)
    (U (put low n (H+1) k w e t x))
  simp only [LinearMap.comp_apply,LinearMap.zero_apply] at z
  simp only [LinearMap.add_apply, LinearMap.comp_apply,h,map_zero,add_zero,map_add,z]

/-- For the application to actual factors only the values on a basis
of the donor space need to agree after projection. -/
theorem lift_on_basis (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1)) (he : ∀ z, leading p *ᵥ E z=z.1)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ)
    (ε : ℂ) (b : Basis ι ℂ (Source n (H+1) k))
    (B : Domain low n (H+1) k w e t →ₗ[ℂ] Target low n (H+1) k w e t)
    (hc : ∀ i, project low n (H+1) k w e t (B (put low n (H+1) k w e t (b i))) =
        project low n (H+1) k w e t (outputs low t e p E M D ε (b i)))
    (hr : finrank ℂ (range (arrayMap low t p E M D ε)) =
      min ((H+1+k)*n) ((H+1)*n+2*(H+1)*w+e*w)) (bad : Set ℂ) (hb : bad.Finite) :
    ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧
      finrank ℂ (range (family low n (H+1) k w e t + θ • B)) =
        min (finrank ℂ (Domain low n (H+1) k w e t)) (finrank ℂ (Target low n (H+1) k w e t)) := by
  have eq : (project low n (H+1) k w e t).comp (B.comp (put low n (H+1) k w e t)) =
      arrayMap low t p E M D ε := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hc]
    exact (raw_read low t ht p E M D ε (b i)).trans (physical_eq low t ht p E he M D ε (b i))
  exact full_pencil B _ (fun x => DFunLike.congr_fun eq x) hr bad hb
#print axioms invisible
#print axioms lift_on_basis
end
end ResearchVerification.Friedland.RectH2.Chain
