import BandPilotGaleMod1422
import D8GaleFactored1422
import BandPairActualResidual1015
import BandLiteralWindowProduct

namespace RectangularH3.BandPilotGale
open Gale Matrix LowDeficit.BAND
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def galePairN : Matrix (Fin 13 × Fin 13) (Fin 34) (ZMod 1009) :=
  fun ji e => pairPilotN ji.swap e

private theorem galePairN_mul (z : Fin 34 → ZMod 1009) (j i : Fin 13) :
    galePairN.mulVec z (j,i) = pairPilotN.mulVec z (i,j) := rfl

theorem gale_physical_pair1445 (V : Fin 13 → Fin 13 → ZMod 1009)
    (h : pairZero1422 xInt yInt V) :
    pilotPairMatrix.mulVec (fun ij => V ij.2 ij.1) = 0 := by
  funext r
  change _ = (0 : ZMod 1009)
  simp only [pilotPairMatrix,pairMatrix,Matrix.mulVec, dotProduct,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hr := h r
  simp only [xInt_mod_pilot,yInt_mod_pilot,Finset.mul_sum] at hr
  convert hr using 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

def galeX (t : Fin 135) (i : Fin 13) : ZMod 1009 := pilot1395.coordX t i
def galeY (t : Fin 135) (j : Fin 13) : ZMod 1009 := pilot1395.coordY t j

private theorem galeX_read (t : Fin 135) (i : Fin 13) : (xInt t i : ZMod 1009) = galeX t i :=
  xInt_mod_pilot t i
private theorem galeY_read (t : Fin 135) (i : Fin 13) : (yInt t i : ZMod 1009) = galeY t i :=
  yInt_mod_pilot t i

theorem gale_physical_arm1445 (t : Big) (z : Fin 34 → ZMod 1009)
    (h : armsZero1422 xInt yInt (repSlot t) (fun j i => galePairN.mulVec z (j,i))) :
    ((retainedArmRows (galeX (repSlot t)) (galeY (repSlot t))) *
      pairPilotN).mulVec z = 0 := by
  rw [← Matrix.mulVec_mulVec]
  funext r
  change _ = (0 : ZMod 1009)
  cases r with
  | inl i =>
    rw [retainedArmRows_left]
    simpa only [galeY_read,galePairN_mul] using h.1 i.val
  | inr j =>
    rw [retainedArmRows_right]
    simpa only [galeX_read,galePairN_mul] using h.2 j.val

/-- The older BAND pair and retained-arm semantics feed the new single nested
Gale witness without any old third-axis weights or window transport. -/
theorem grid_13_13_95_of_physical_factors1445
    (H : Big → Matrix (Fin 34) (Fin 10) (ZMod 1009))
    (hPair : PairActualReconstruction1015)
    (hArm : ∀ t z, ((retainedArmRows (galeX (repSlot t))
      (galeY (repSlot t))) * pairPilotN).mulVec z = 0 →
        ∃ w, z = (H t).mulVec w)
    (hRed : Function.Injective (galeReduced1422 lInt H).mulVec) :
    GridSpan 13 13 95 135 := by
  apply grid_13_13_95_of_pilot_mod_test1422
  apply actual_gale_inj_of_factored1422 repSlot lInt xInt yInt galePairN H
    (fun i => (pairPilotFree i).swap)
  · intro a b
    have h := congrFun (congrFun pairPilotN_free a) b
    simpa only [galePairN,Prod.swap_swap,Matrix.submatrix_apply,id_eq,Matrix.one_apply] using h
  · intro V hv
    let v : Fin 13 × Fin 13 → ZMod 1009 := fun ij => V ij.2 ij.1
    have hn := hPair v (gale_physical_pair1445 V hv)
    exact ⟨v ∘ pairPilotFree, fun j i => (congrFun hn (i,j)).symm⟩
  · exact fun t z hz => hArm t z (gale_physical_arm1445 t z hz)
  · exact hRed

#print axioms gale_physical_pair1445
#print axioms gale_physical_arm1445
#print axioms grid_13_13_95_of_physical_factors1445
end RectangularH3.BandPilotGale
