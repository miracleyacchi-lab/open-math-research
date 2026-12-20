import FiveCorePhysicalPairFinite
import FiveCore_sameCRankZero
import Mathlib.Tactic.FinCases

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
namespace SameCPhysical
open RectH3.Generated.FiveCore_sameC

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

def rows : Fin 29 → PhysicalPairRow 6 1 1 3 3 :=
  ![.snd 0 0,.snd 1 0,.snd 2 0,.fst 0 0,.fst 0 1,.fst 0 2,.fst 0 3,.fst 0 4,.fst 0 5,.fst 1 0,.fst 1 1,.fst 1 2,.fst 1 3,.fst 1 4,.fst 1 5,.fst 2 0,.fst 2 1,.fst 2 2,.fst 2 3,.fst 2 4,.fst 2 5,.omitted 5 0 0,.omitted 5 0 1,.omitted 5 0 2,.chosen 0 0 0,.chosen 1 0 0,.chosen 2 0 0,.chosen 3 0 0,.chosen 4 0 0]

def cols : Fin 9 ≃ Fin 3 × Fin 3 := (@finProdFinEquiv 3 3).symm

theorem integer_readback (i : Fin 29) (j : Fin 9) :
    physicalPairFinite x y Q selected false false (rows i) (cols j) = cotangentInt i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem actual_original_sameC_pair_injective :
    Function.Injective (physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => (Q g).map (Int.castRingHom ℂ)) selected false false).mulVec := by
  let A := physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => (Q g).map (Int.castRingHom ℂ)) selected false false
  apply original_injective_of_submatrix A rows cols
  have hi : (physicalPairFinite x y Q selected false false).submatrix rows cols =
      cotangentInt := Matrix.ext integer_readback
  have hm : (physicalPairFinite x y Q selected false false).map (Int.castRingHom ℂ) = A := by
    rw [physicalPairFinite_eq_over,physicalPairOver_map]
    rfl
  have he := congrArg (fun M : Matrix (Fin 29) (Fin 9) ℤ => M.map (Int.castRingHom ℂ)) hi
  change ((physicalPairFinite x y Q selected false false).map
    (Int.castRingHom ℂ)).submatrix rows cols = cotangentInt.map (Int.castRingHom ℂ) at he
  rw [hm] at he
  exact he.symm ▸ cotangentCharZero

#print axioms integer_readback
#print axioms actual_original_sameC_pair_injective
end SameCPhysical
end RectangularH3.FiveCorePoles.Cotangent
