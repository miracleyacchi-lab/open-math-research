import FiveCoreOriginalRosterPairWitnesses
import FiveCoreRosterDiagonalSupplies
import FiveCoreOriginalRowAssembly
import FiveCoreActualDifferentialSurj

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

/-- The original FIVECORE six-row construction at every allowed (B,H).
One actual physical point has all five B-dimensional row images and
surjective first-order motions in the original row-chart presentation.
There are no extra rank or open-condition hypotheses. -/
theorem original_fivecore_core_differential {B H : ℕ} (hb : 2*B ≤ H) (ht : H ≤ 3*B) :
    ∃ (X : Fin (6*B-H) → Fin 6 → ℂ) (Y : Fin (6*B-H) → Fin B → ℂ)
      (P : Matrix (Fin H) (Fin 6 × Fin B) ℂ),
      Function.Injective (radialColumns X Y).mulVecLin ∧
      Function.Surjective P.mulVecLin ∧
      LinearMap.range (radialColumns X Y).mulVecLin = LinearMap.ker P.mulVecLin ∧
      (∀ i : Fin 6, i.val < 5 → Function.Injective (rowMap P i).mulVec) ∧
      originalCompatibleDifferential X Y P rosterSelected = ⊤ := by
  classical
  obtain ⟨A,Bp,C,hmix,⟨eB⟩,⟨eH⟩,⟨eR⟩⟩ := original_roster_exists hb ht
  let e : ∀ g : OriginalRoster A Bp C, Fin (rosterR g) ⊕ Fin (rosterH g) ≃
      Fin 6 × Fin (rosterN g) := fun g => (originalRosterType g).split
  obtain ⟨x,y,hpair,hpiv,hrow⟩ := shared_actual_factor_rows e rosterSelected
    (original_roster_pair_witnesses hmix)
    (fun g => by
      obtain ⟨x,y,H,_⟩ := original_roster_diagonal_supplies g
      exact ⟨x,y,H⟩)
    (fun g i hi => by
      obtain ⟨x,y,_,H⟩ := original_roster_diagonal_supplies g
      exact ⟨x,y,H i hi⟩)
  let X := fun v : Fin (6*B-H) => x (eR v).1 (eR v).2
  let Y := fun v : Fin (6*B-H) => groupVector (eR v).1 (y (eR v).1 (eR v).2) ∘ eB
  let F := fun g => physicalBlockChart (x g) (y g) (e g)
  let P := (physicalBlockQuotient F).submatrix eH ((Equiv.refl (Fin 6)).prodCongr eB)
  obtain ⟨hX,hP,hExact⟩ := physical_original_chart_exact x y e eB eH eR hpiv
  refine ⟨X,Y,P,hX,hP,hExact,?_,?_⟩
  · intro i hi
    exact original_assembled_row_injective F eB eH i (fun g => hrow g i hi)
  · have hz : P * radialColumns X Y = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro i
      have H : (radialColumns X Y).mulVecLin (Pi.single i 1) ∈ LinearMap.ker P.mulVecLin := by
        rw [← hExact]
        exact ⟨_,rfl⟩
      rw [← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
      exact LinearMap.mem_ker.mp H
    apply original_compatible_differential_surjective X Y P rosterSelected hz
    intro T
    exact same_physical_blocks_original_cotangent_zero x y F rosterSelected
      eB eH eR hpair T hExact hX

#print axioms original_fivecore_core_differential
end RectangularH3.FiveCorePoles.Cotangent
