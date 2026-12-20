import FiveCorePhysicalPairFinite
import FiveCore_diffCCRankZero
import Mathlib.Tactic.FinCases

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
namespace DiffCCPhysical
open RectH3.Generated.FiveCore_diffCC

def n : Bool → ℕ | false => 1 | true => 1
def r : Bool → ℕ | false => 3 | true => 3
def h : Bool → ℕ | false => 3 | true => 3

def x : ∀ g : Bool, Fin (r g) → Fin 6 → ℤ
  | false => sourceX
  | true => targetX
def y : ∀ g : Bool, Fin (r g) → Fin (n g) → ℤ
  | false => sourceY
  | true => targetY
def Q : ∀ g : Bool, Matrix (Fin (h g)) (Fin 6 × Fin (n g)) ℤ
  | false => sourceF.submatrix id finProdFinEquiv
  | true => targetF.submatrix id finProdFinEquiv

def selected (i : Fin 6) : Prop := i.val < 5
instance (i : Fin 6) : Decidable (selected i) := inferInstanceAs (Decidable (_ < _))

def rows : Fin 11 → PhysicalPairRow 6 1 1 3 3 :=
  ![.snd 0 0,.snd 1 0,.snd 2 0,.omitted 5 0 0,.omitted 5 0 1,.omitted 5 0 2,.chosen 0 0 0,.chosen 1 0 0,.chosen 2 0 0,.chosen 3 0 0,.chosen 4 0 0]

def cols : Fin 9 ≃ Fin 3 × Fin 3 := (@finProdFinEquiv 3 3).symm

theorem integer_readback (i : Fin 11) (j : Fin 9) :
    physicalPairFinite x y Q selected false true (rows i) (cols j) = cotangentInt i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem actual_original_diffCC_pair_injective :
    Function.Injective (physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => (Q g).map (Int.castRingHom ℂ)) selected false true).mulVec := by
  let A := physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => (Q g).map (Int.castRingHom ℂ)) selected false true
  apply original_injective_of_submatrix A rows cols
  have hi : (physicalPairFinite x y Q selected false true).submatrix rows cols =
      cotangentInt := Matrix.ext integer_readback
  have hm : (physicalPairFinite x y Q selected false true).map (Int.castRingHom ℂ) = A := by
    rw [physicalPairFinite_eq_over,physicalPairOver_map]
    rfl
  have he := congrArg (fun M : Matrix (Fin 11) (Fin 9) ℤ => M.map (Int.castRingHom ℂ)) hi
  change ((physicalPairFinite x y Q selected false true).map
    (Int.castRingHom ℂ)).submatrix rows cols = cotangentInt.map (Int.castRingHom ℂ) at he
  rw [hm] at he
  exact he.symm ▸ cotangentCharZero

#print axioms integer_readback
#print axioms actual_original_diffCC_pair_injective
end DiffCCPhysical
end RectangularH3.FiveCorePoles.Cotangent
