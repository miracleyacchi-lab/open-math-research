import BandWindow0CarryExact
import BandLiteralWindowProduct
import Mathlib.Algebra.BigOperators.Fin

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

/-- Restrict a supported sum using its original axis labels. -/
private theorem band_interval_sum_0925 {n c : Nat} (lo : Nat) (h : lo+n ≤ c)
    (f : Fin c → ZMod 1009) :
    (∑ k : Fin c, if lo ≤ k.val ∧ k.val < lo+n then f k else 0) =
      ∑ j : Fin n, f ⟨lo+j.val, by have := j.isLt; omega⟩ := by
  let e : Fin n ↪ Fin c :=
    ⟨fun j => ⟨lo+j.val, by have := j.isLt; omega⟩,fun i j hij => by
      have hh := congrArg Fin.val hij
      change lo+i.val=lo+j.val at hh
      exact Fin.ext (by omega)⟩
  have he (k : Fin c) : k ∈ Finset.univ.map e ↔ lo ≤ k.val ∧ k.val < lo+n := by
    constructor
    · intro hk
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hk
      have hh := congrArg Fin.val hj
      change lo+j.val=k.val at hh
      have := j.isLt
      omega
    · rintro ⟨hklo,hkhi⟩
      refine Finset.mem_map.mpr ⟨⟨k.val-lo,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
      change lo+(k.val-lo)=k.val
      omega
  calc
    _ = ∑ k ∈ Finset.univ.map e, if lo ≤ k.val ∧ k.val < lo+n then f k else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      exact if_neg (fun hd => hk ((he k).mpr hd))
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      change (if lo ≤ lo+j.val ∧ lo+j.val < lo+n then f (e j) else 0) = f (e j)
      have := j.isLt
      rw [if_pos (by omega)]

def win1Physical0925
    (K3 K4 : Matrix (Fin 34) (Fin 10) (ZMod 1009)) :
    Matrix (Fin 24) (Fin 6 ⊕ (Fin 10 ⊕ Fin 10)) (ZMod 1009) :=
  let t : Fin 135 := 96
  (retainedArmRows (K:=ZMod 1009) (a:=13) (b:=13) (pilot1395.coordX t) (pilot1395.coordY t) * pairPilotN *
    win1FirstLiveColumns K3 K4).submatrix win0ArmIndex id

theorem win1_actual_weighted_payload_0925
    (u : TensorIndex 13 13 95 → ZMod 1009)
    (K3 K4 : Matrix (Fin 34) (Fin 10) (ZMod 1009))
    (f : Fin 6 → ZMod 1009) (d3 d4 : Fin 10 → ZMod 1009)
    (h2 : pairPilotN.mulVec (win0CarryReadout.mulVec f) = fun p => u (p.1,p.2,2))
    (h3 : pairPilotN.mulVec (K3.mulVec d3) = fun p => u (p.1,p.2,3))
    (h4 : pairPilotN.mulVec (K4.mulVec d4) = fun p => u (p.1,p.2,4)) :
    (pairPilotN * win1FirstLiveColumns K3 K4).mulVec (Sum.elim f (Sum.elim d3 d4)) =
      fun p => ∑ k : Fin 95, pilot1395.coordZ (96 : Fin 135) k * u (p.1,p.2,k) := by
  let t : Fin 135 := 96
  let V := win1FirstLiveColumns K3 K4
  let v := Sum.elim f (Sum.elim d3 d4)
  let W := pairPilotN * V
  let q (k : Nat) : ZMod 1009 := pilot1395.bandWeight 1 k
  have hv : V.mulVec v = q 2 • win0CarryReadout.mulVec f +
      (q 3 • K3.mulVec d3 + q 4 • K4.mulVec d4) :=
    funext (win1_first_live_column_action K3 K4 f d3 d4)
  have hz (k : Fin 95) : pilot1395.coordZ t k =
      if 2 ≤ k.val ∧ k.val < 5 then q k.val else 0 :=
    pilot1395.coordZ_on_window 1 (by decide) (by decide) k
  have hW : W.mulVec v = fun p => ∑ k : Fin 95, pilot1395.coordZ t k * u (p.1,p.2,k) := by
    funext p
    change (pairPilotN * V).mulVec v p = _
    rw [← Matrix.mulVec_mulVec,hv]
    change pairPilotN.mulVecLin
      (q 2 • win0CarryReadout.mulVec f + (q 3 • K3.mulVec d3 + q 4 • K4.mulVec d4)) p = _
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change q 2 * pairPilotN.mulVec (win0CarryReadout.mulVec f) p +
      (q 3 * pairPilotN.mulVec (K3.mulVec d3) p + q 4 * pairPilotN.mulVec (K4.mulVec d4) p) = _
    rw [h2,h3,h4]
    simp only [hz,ite_mul,zero_mul]
    rw [band_interval_sum_0925 (n:=3) 2 (by decide)]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    rfl
  exact hW

#print axioms win1_actual_weighted_payload_0925
end RectangularH3.LowDeficit.BAND
