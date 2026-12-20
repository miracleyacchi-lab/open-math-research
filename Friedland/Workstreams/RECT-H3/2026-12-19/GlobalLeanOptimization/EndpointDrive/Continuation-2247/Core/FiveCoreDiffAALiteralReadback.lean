import FiveCorePhysicalPairFinite
import FiveCore_diffAARankZero
import Mathlib.Tactic.FinCases

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
namespace DiffAAPhysical
open RectH3.Generated.FiveCore_diffAA

def x (g : Fin 2) : Fin 4 → Fin 6 → ℤ := if g=0 then sourceX else targetX
def y (g : Fin 2) : Fin 4 → Fin 1 → ℤ := if g=0 then sourceY else targetY
def Q (g : Fin 2) : Matrix (Fin 2) (Fin 6 × Fin 1) ℤ :=
  (if g=0 then sourceF else targetF).submatrix id finProdFinEquiv

def selected (i : Fin 6) : Prop := i.val < 5
instance (i : Fin 6) : Decidable (selected i) := inferInstanceAs (Decidable (_ < _))

def rows : Fin 11 → PhysicalPairRow 6 1 1 4 2 :=
  ![.snd 0 0,.snd 1 0,.snd 2 0,.snd 3 0,.omitted 5 0 0,.omitted 5 0 1,
    .chosen 0 0 0,.chosen 1 0 0,.chosen 2 0 0,.chosen 3 0 0,.chosen 4 0 0]

def cols : Fin 8 ≃ Fin 4 × Fin 2 := (@finProdFinEquiv 4 2).symm

theorem integer_readback (i : Fin 11) (j : Fin 8) :
    physicalPairFinite x y Q selected 0 1 (rows i) (cols j) = cotangentInt i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem actual_original_diffAA_pair_injective :
    Function.Injective (physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => (Q g).map (Int.castRingHom ℂ)) selected 0 1).mulVec := by
  let A := physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => (Q g).map (Int.castRingHom ℂ)) selected 0 1
  apply original_injective_of_submatrix A rows cols
  have hi : (physicalPairFinite x y Q selected 0 1).submatrix rows cols =
      cotangentInt := Matrix.ext integer_readback
  have hm : (physicalPairFinite x y Q selected 0 1).map (Int.castRingHom ℂ) = A := by
    rw [physicalPairFinite_eq_over,physicalPairOver_map]
    rfl
  have he := congrArg (fun M : Matrix (Fin 11) (Fin 8) ℤ => M.map (Int.castRingHom ℂ)) hi
  change ((physicalPairFinite x y Q selected 0 1).map
    (Int.castRingHom ℂ)).submatrix rows cols = cotangentInt.map (Int.castRingHom ℂ) at he
  rw [hm] at he
  rw [he]
  exact cotangentCharZero

#print axioms integer_readback
#print axioms actual_original_diffAA_pair_injective
end DiffAAPhysical
end RectangularH3.FiveCorePoles.Cotangent
