import FiveCoreOriginalRosterPairWitnesses
import FiveCoreRosterDiagonalSupplies
import FiveCoreOriginalRowAssembly
import FiveCoreActualCoreTangent
import FiveCoreRosterFirstThree
import FiveCoreFirstThreeAssembly
import FiveCoreSharedReserveOpen

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

/-- The original FIVECORE six-row construction at every allowed (B,H).
One actual physical point has all five B-dimensional row images and
surjective first-order motions in the original row-chart presentation.
There are no extra rank or open-condition hypotheses. -/
theorem original_fivecore_core_reserve {B H : ℕ} (hb : 2*B ≤ H) (ht : H ≤ 3*B) :
    ∃ (X : Fin (6*B-H) → Fin 6 → ℂ) (Y : Fin (6*B-H) → Fin B → ℂ)
      (P : Matrix (Fin H) (Fin 6 × Fin B) ℂ),
      Function.Injective (radialColumns X Y).mulVecLin ∧
      Function.Surjective P.mulVecLin ∧
      LinearMap.range (radialColumns X Y).mulVecLin = LinearMap.ker P.mulVecLin ∧
      (∀ i : Fin 6, i.val < 5 → Function.Injective (rowMap P i).mulVec) ∧
      Submodule.span ℂ (actualCoreMotions X Y P rosterSelected) = ⊤ ∧
      Function.Surjective (physicalFirstThreeRows P).mulVec := by
  classical
  obtain ⟨A,Bp,C,hmix,⟨eB⟩,⟨eH⟩,⟨eR⟩⟩ := original_roster_exists hb ht
  let e : ∀ g : OriginalRoster A Bp C, Fin (rosterR g) ⊕ Fin (rosterH g) ≃
      Fin 6 × Fin (rosterN g) := fun g => (originalRosterType g).split
  obtain ⟨x,y,hpair,hpiv,hrow,hthree⟩ := shared_actual_factor_reserve e rosterSelected
    (original_roster_pair_witnesses hmix)
    (fun g => by
      obtain ⟨x,y,H,_⟩ := original_roster_diagonal_supplies g
      exact ⟨x,y,H⟩)
    (fun g i hi => by
      obtain ⟨x,y,_,H⟩ := original_roster_diagonal_supplies g
      exact ⟨x,y,H i hi⟩)
    original_roster_firstThree
  let X := fun v : Fin (6*B-H) => x (eR v).1 (eR v).2
  let Y := fun v : Fin (6*B-H) => groupVector (eR v).1 (y (eR v).1 (eR v).2) ∘ eB
  let F := fun g => physicalBlockChart (x g) (y g) (e g)
  let P := (physicalBlockQuotient F).submatrix eH ((Equiv.refl (Fin 6)).prodCongr eB)
  obtain ⟨hX,hP,hExact⟩ := physical_original_chart_exact x y e eB eH eR hpiv
  refine ⟨X,Y,P,hX,hP,hExact,?_,?_,?_⟩
  · intro i hi
    exact original_assembled_row_injective F eB eH i (fun g => hrow g i hi)
  · apply actual_core_tangent_span X Y P rosterSelected hX hP hExact
    intro T
    exact same_physical_blocks_original_cotangent_zero x y F rosterSelected
      eB eH eR hpair T hExact hX

  · exact original_firstThree_onto F eB eH hthree

#print axioms original_fivecore_core_reserve
end RectangularH3.FiveCorePoles.Cotangent
