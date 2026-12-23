import EvenDivisorPrefixMem1442
import EvenDivisorCoordinateRank1442
import X2GenericRankOrbits0113
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial Module
open RectangularH3.Contact RectangularH3.X2
open scoped BigOperators Matrix
noncomputable section

/-- Exact rank-nullity readback of the original flat polynomial row
matrix on the given finite-dimensional solution space. -/
theorem prefixSolution_dim1442 {N l B k:ℕ}
    (D:Submodule ℂ (Form1442 l k)) (P Q:(Fin B→ℂ)→ₗ[ℂ](Fin k→ℂ))
    (j:ℕ) (p:NormalRaw1442 N l B→ℂ) :
    Module.finrank ℂ (prefixSolution1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) j)+
      ((prefixNormalPoly1442 (N:=N) D P Q j).map (eval p)).rank=Module.finrank ℂ D := by
  classical
  rw [prefixSolution1442,Submodule.finrank_map_subtype_eq]
  let b : Basis (Fin (Module.finrank ℂ D)) ℂ D := Module.finBasis ℂ D
  let A : D →ₗ[ℂ] (Fin N × Fin 2 → ℂ) :=
    prefixNormalMap1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) j
  let M : Matrix (Fin N × Fin 2) (Fin (Module.finrank ℂ D)) ℂ :=
    (prefixNormalPoly1442 D P Q j).map (eval p)
  have hentry (r : Fin N × Fin 2) (u : Fin (Module.finrank ℂ D)) :
      M r u = A (b u) r := prefixNormalPoly_read1442 D P Q j p r u
  exact @coordinate_rank_nullity1442 D (Fin N × Fin 2)
    (Fin (Module.finrank ℂ D)) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance b A M hentry

/-- All prefix ranks attain their maximum on one polynomial open in the
same actual extra-point raw variables. Nothing is maximized by choosing
different parameters for different prefixes. -/
theorem generic_prefix_max1442 {N l B k:ℕ}
    (D:Submodule ℂ (Form1442 l k)) (P Q:(Fin B→ℂ)→ₗ[ℂ](Fin k→ℂ)) :
    Contact.Generic (fun p:NormalRaw1442 N l B→ℂ=>∀ j≤N,∀ p':NormalRaw1442 N l B→ℂ,
      Module.finrank ℂ (prefixSolution1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) j)≤
      Module.finrank ℂ (prefixSolution1442 D P Q (normalRawZ1442 p') (normalRawY1442 p') j)) := by
  classical
  have hg (j:Fin (N+1)) : Contact.Generic (fun p:NormalRaw1442 N l B→ℂ=>∀ p':NormalRaw1442 N l B→ℂ,
      ((prefixNormalPoly1442 D P Q j.val).map (eval p')).rank≤
      ((prefixNormalPoly1442 D P Q j.val).map (eval p)).rank) := by
    obtain ⟨p0,hp0⟩:=rank_attains_max_0113 (prefixNormalPoly1442 (N:=N) D P Q j.val)
    exact (generic_rank_at_least_witness_0113 _ p0).mono (fun p h p'=> (hp0 p').trans h)
  apply (generic_forall hg).mono
  intro p h j hj p'
  have h1:=prefixSolution_dim1442 D P Q j p
  have h2:=prefixSolution_dim1442 D P Q j p'
  have h3:=h ⟨j,by omega⟩ p'
  change ((prefixNormalPoly1442 D P Q j).map (eval p')).rank≤((prefixNormalPoly1442 D P Q j).map (eval p)).rank at h3
  omega

#print axioms prefixSolution_dim1442
#print axioms generic_prefix_max1442
end
end RectangularH3.EvenDivisor
