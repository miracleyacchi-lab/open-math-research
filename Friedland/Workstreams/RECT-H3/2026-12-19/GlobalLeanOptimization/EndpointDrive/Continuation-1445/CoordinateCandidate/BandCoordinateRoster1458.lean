import BandCoordinateData1458
import GaleCoordinateComplement1458
namespace RectangularH3.BandCoordinate1458
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
private def pts : Array Nat := #[13,39,52,65,91,104,143,156,1,27,66,79,92,118,131,144,157,2,15,28,54,67,80,93,132,145,3,29,42,55,68,81,94,120,133,146,17,30,43,69,108,121,134,147,160,5,18,31,44,109,122,135,148,161,6,45,58,71,84,97,110,136,149,162,7,20,46,59,72,85,98,111,124,34,47,60,73,99,112,138,151,164,9,22,35,87,100,113,126,152,165,10,23,36,49,62,75,88,101,127,11,24,50,63,89,115,128,141,167,25,38,51,64,90,116,129,142,168,0,26,78,117,130,14,40,53,105,41,106,119,158,16,107,159,4,56,82,95,57,70,83,96,19,32,123,33,137,150,163,8,21,86,125,48,61,74,139,114,140,153,166,37,76,102,154,12,77,103,155]
private def ipt : Array Nat := #[118,8,17,26,134,45,54,64,149,82,91,100,165,0,123,18,131,36,46,142,65,150,83,92,101,109,119,9,19,27,37,47,143,145,73,84,93,161,110,1,124,127,28,38,48,55,66,74,153,94,102,111,2,125,20,29,135,138,56,67,75,154,95,103,112,3,10,21,30,39,139,57,68,76,155,96,162,166,120,11,22,31,136,140,58,69,151,85,97,104,113,4,12,23,32,137,141,59,70,77,86,98,163,167,5,126,128,132,40,49,60,71,78,87,157,105,114,121,13,129,33,41,50,144,72,152,88,99,106,115,122,14,24,34,42,51,61,146,79,156,158,107,116,6,15,25,35,43,52,62,147,80,89,159,164,168,7,16,130,133,44,53,63,148,81,90,160,108,117]
private def tags : Array Nat := #[12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,95,96,97,98,99,0,1,2,3,4,5,6,7,8,9,10,11]
private def itags : Array Nat := #[123,124,125,126,127,128,129,130,131,132,133,134,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,118,119,120,121,122,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117]
private def fwd (i : Fin 169) : Fin 169 := ⟨pts[i.val]! % 169, Nat.mod_lt _ (by decide)⟩
private def bwd (i : Fin 169) : Fin 169 := ⟨ipt[i.val]! % 169, Nat.mod_lt _ (by decide)⟩
private theorem left : ∀ i, bwd (fwd i) = i := by decide +kernel
private theorem right : ∀ i, fwd (bwd i) = i := by decide +kernel
def e : Fin 118 ⊕ Fin 51 ≃ Fin 13 × Fin 13 :=
  finSumFinEquiv.trans ((Equiv.mk fwd bwd left right).trans (finProdFinEquiv (m := 13) (n := 13)).symm)
private def fTag (i : Fin 135) : Fin 135 := ⟨tags[i.val]! % 135, Nat.mod_lt _ (by decide)⟩
private def gTag (i : Fin 135) : Fin 135 := ⟨itags[i.val]! % 135, Nat.mod_lt _ (by decide)⟩
private theorem leftTag : ∀ i, gTag (fTag i) = i := by decide +kernel
private theorem rightTag : ∀ i, fTag (gTag i) = i := by decide +kernel
def labelEquiv : Fin 118 ⊕ Fin 17 ≃ Fin 135 :=
  finSumFinEquiv.trans (Equiv.mk fTag gTag leftTag rightTag)
theorem retained_cell1458 : ∀ w : Fin 51, e (.inr w) = cell w := by decide +kernel
def rawX : Fin 118 ⊕ Fin 17 → Fin 13 → ℤ
  | .inl q, i => if i = (e (.inl q)).2 then 1 else 0
  | .inr s, i => x s i
def rawY : Fin 118 ⊕ Fin 17 → Fin 13 → ℤ
  | .inl q, j => if j = (e (.inl q)).1 then 1 else 0
  | .inr s, j => y s j
theorem raw_coordinate_zeros1458
    (V : Fin 13 → Fin 13 → ZMod 1009)
    (hv : RectangularH3.Gale.pairZero1422 rawX rawY V) :
    ∀ q, V (e (.inl q)).1 (e (.inl q)).2 = 0 := by
  refine RectangularH3.Gale.pair_zero_on_coordinate_complement1458 e
    (fun r p => rawX r p.1 * rawY r p.2) ?_ rawX rawY (fun _ _ _ => rfl) V hv
  intro q i j
  simp only [rawX,rawY]
  split_ifs <;> simp_all
theorem raw_pair_restriction1458
    (V : Fin 13 → Fin 13 → ZMod 1009)
    (hv : RectangularH3.Gale.pairZero1422 rawX rawY V) :
    Matrix.mulVec (physical : Matrix (Fin 17) (Fin 51) (ZMod 1009))
      (fun w => V (cell w).1 (cell w).2) = 0 := by
  have h := RectangularH3.Gale.pair_zero_on_support1458 e rawX rawY V hv
    (raw_coordinate_zeros1458 V hv)
  have hm :
      (fun (s : Fin 17) (w : Fin 51) => (rawY (.inr s) (e (.inr w)).1 : ZMod 1009) *
        (rawX (.inr s) (e (.inr w)).2 : ZMod 1009) : Matrix (Fin 17) (Fin 51) (ZMod 1009))
      = physical := by
    funext s w
    rw [retained_cell1458]
    simp [rawY,rawX,physical]
  rw [hm] at h
  simpa only [retained_cell1458] using h
#print axioms retained_cell1458
#print axioms raw_coordinate_zeros1458
#print axioms raw_pair_restriction1458
end RectangularH3.BandCoordinate1458
