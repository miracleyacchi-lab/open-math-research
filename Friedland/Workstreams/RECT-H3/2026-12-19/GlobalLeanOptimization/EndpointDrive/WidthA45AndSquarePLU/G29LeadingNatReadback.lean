import G29OrdinaryNatReadback
import G29PivotFixtures
namespace RectangularH3.External.G29
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 12000

def ordinaryNatEntryPQ01 (k : Fin 2) (i : Fin 1103) (p : Fin 24) (q : Fin 46) : Nat :=
  let xy := fastPointPair01 k.val i.val
  (((crossXNat01 k.val xy.1)[p.val]!) *
    ((crossYNat01 k.val xy.2)[q.val]!)) % 1009

private theorem cast_product_mod1009 (a b : Nat) :
    ((a*b%1009 : Nat) : F01) = (a : F01) * (b : F01) := by
  rw [ZMod.natCast_mod, Nat.cast_mul]

private theorem castNatEntryPQ01 (k : Fin 2) (i : Fin 1103) (p : Fin 24) (q : Fin 46) :
    (ordinaryNatEntryPQ01 k i p q : F01) = ordinaryXResidue01 k i p * ordinaryYResidue01 k i q := by
  let xy := fastPointPair01 k.val i.val
  let a := (crossXNat01 k.val xy.1)[p.val]!
  let b := (crossYNat01 k.val xy.2)[q.val]!
  exact (cast_product_mod1009 a b).trans
    (congrArg₂ (· * ·) (ordinaryXResidue_fast k i p).symm
      (ordinaryYResidue_fast k i q).symm)

theorem ordinaryEntryAtPair01 (k : Fin 2) (i : Fin 1103) (p : Fin 24) (q : Fin 46) :
    ordinaryMatrix01 k i (ordinaryCoords01 (p,q)) = (ordinaryNatEntryPQ01 k i p q : F01) := by
  calc
    _ = shared01_product k (pointRowX (ordinaryPick01 k i))
        (pointRowY (ordinaryPick01 k i)) p q := ordinaryMatrix01_readback k i p q
    _ = ordinaryXResidue01 k i p * ordinaryYResidue01 k i q := rfl
    _ = _ := (castNatEntryPQ01 k i p q).symm

def ordinaryNatEntry01 (k : Fin 2) (i : Fin 1103) (j : Fin 1104) : Nat :=
  ordinaryNatEntryPQ01 k i (ordinaryCoords01.symm j).1 (ordinaryCoords01.symm j).2

theorem ordinaryNatEntry01_eq (k : Fin 2) (i : Fin 1103) (j : Fin 1104) :
    ordinaryMatrix01 k i j = (ordinaryNatEntry01 k i j : F01) := by
  let pq := ordinaryCoords01.symm j
  have hj : ordinaryCoords01 (pq.1,pq.2) = j := ordinaryCoords01.apply_symm_apply j
  exact (congrArg (ordinaryMatrix01 k i) hj.symm).trans (ordinaryEntryAtPair01 k i pq.1 pq.2)

#print axioms ordinaryEntryAtPair01
#print axioms ordinaryNatEntry01_eq
end
end RectangularH3.External.G29
