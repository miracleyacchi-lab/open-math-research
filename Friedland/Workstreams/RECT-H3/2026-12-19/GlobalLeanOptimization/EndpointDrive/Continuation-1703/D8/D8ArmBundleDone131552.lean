import D8ArmBundleB131552
import BandNormalizedKernelBridge1200

namespace RectangularH3.D8Arm1552.M13
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem covered (P : Fin 49 → Prop)
    (h0 : ∀ i : Fin 7, P (row0to7 i))
    (h7 : ∀ i : Fin 7, P (row7to14 i))
    (h14 : ∀ i : Fin 7, P (row14to21 i))
    (h21 : ∀ i : Fin 7, P (row21to28 i))
    (h28 : ∀ i : Fin 7, P (row28to35 i))
    (h35 : ∀ i : Fin 7, P (row35to42 i))
    (h42 : ∀ i : Fin 7, P (row42to49 i))
    (i : Fin 49) : P i := by
  by_cases hh7 : i.val < 7
  · let j : Fin 7 := ⟨i.val-0, by have := i.isLt; omega⟩
    have he : row0to7 j = i := Fin.ext (by dsimp [row0to7,j]; omega)
    exact he ▸ h0 j
  by_cases hh14 : i.val < 14
  · let j : Fin 7 := ⟨i.val-7, by have := i.isLt; omega⟩
    have he : row7to14 j = i := Fin.ext (by dsimp [row7to14,j]; omega)
    exact he ▸ h7 j
  by_cases hh21 : i.val < 21
  · let j : Fin 7 := ⟨i.val-14, by have := i.isLt; omega⟩
    have he : row14to21 j = i := Fin.ext (by dsimp [row14to21,j]; omega)
    exact he ▸ h14 j
  by_cases hh28 : i.val < 28
  · let j : Fin 7 := ⟨i.val-21, by have := i.isLt; omega⟩
    have he : row21to28 j = i := Fin.ext (by dsimp [row21to28,j]; omega)
    exact he ▸ h21 j
  by_cases hh35 : i.val < 35
  · let j : Fin 7 := ⟨i.val-28, by have := i.isLt; omega⟩
    have he : row28to35 j = i := Fin.ext (by dsimp [row28to35,j]; omega)
    exact he ▸ h28 j
  by_cases hh42 : i.val < 42
  · let j : Fin 7 := ⟨i.val-35, by have := i.isLt; omega⟩
    have he : row35to42 j = i := Fin.ext (by dsimp [row35to42,j]; omega)
    exact he ▸ h35 j
  let j : Fin 7 := ⟨i.val-42, by have := i.isLt; omega⟩
  have he : row42to49 j = i := Fin.ext (by dsimp [row42to49,j]; omega)
  exact he ▸ h42 j
attribute [local irreducible] physNat am aw res u q
theorem exact_all (i : Fin 49) (k : Fin 57) :
    (physNat 13 i k : ZMod 1009) = (am i k : ZMod 1009) := by
  have hh := covered (fun i => ∀ k : Fin 57, physNat 13 i k % 1009 = am i k)
    original0to7 original7to14 original14to21 original21to28 original28to35 original35to42 original42to49 i k
  have he := congrArg (Nat.cast : Nat → ZMod 1009) hh
  simpa only [ZMod.natCast_mod] using he
theorem words_all : ∀ i, pack beta (List.ofFn (am i)) = aw i :=
  covered (fun i => pack beta (List.ofFn (am i)) = aw i) words0to7 words7to14 words14to21 words21to28 words28to35 words35to42 words42to49
theorem norm_all (i : Fin 49) (k : Fin 57) :
    (∑ j : Fin 49, (u i j : ZMod 1009) * (am j k : ZMod 1009)) = (res i k : ZMod 1009) :=
  normalize_calc1552 i k words_all
    (covered (fun i => (∑ j : Fin 49, u i j * aw j) =
      pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (q i))) packed0to7 packed7to14 packed14to21 packed21to28 packed28to35 packed35to42 packed42to49 i)
def actualMat : Matrix (Fin 49) (Fin 57) (ZMod 1009) := fun i k => (am i k : ZMod 1009)
def leftMat : Matrix (Fin 49) (Fin 49) (ZMod 1009) := fun i j => (u i j : ZMod 1009)
private theorem typedPivot (i j : Fin 49) :
    (res i (ce (.inl j)) : ZMod 1009) = (1 : Matrix (Fin 49) (Fin 49) (ZMod 1009)) i j := by
  have h := covered (fun i => ∀ j : Fin 49, res i (ce (.inl j)) = if i=j then 1 else 0)
    piv0to7 piv7to14 piv14to21 piv21to28 piv28to35 piv35to42 piv42to49 i j
  rw [h, Matrix.one_apply]
  split <;> rfl
private theorem typedFree (i : Fin 49) (j : Fin 8) :
    (res i (ce (.inr j)) : ZMod 1009) = -hMark (ce (.inl i)) j := by
  have h := covered (fun i => ∀ j : Fin 8, res i (ce (.inr j)) = (1009 - htop i j) % 1009)
    free0to7 free7to14 free14to21 free21to28 free28to35 free35to42 free42to49 i j
  have hj : htop i j < 1009 := by unfold htop hnat; exact Nat.mod_lt _ (by decide)
  calc
    (res i (ce (.inr j)) : ZMod 1009) = -(htop i j : ZMod 1009) := by
      rw [h,ZMod.natCast_mod,Nat.cast_sub hj.le,show ((1009 : Nat) : ZMod 1009)=0 by decide,zero_sub]
    _ = _ := rfl
theorem typed_normalized (i : Fin 49) (k : Fin 49 ⊕ Fin 8) :
    (leftMat * actualMat) i (ce k) = k.elim
      (fun j => (1 : Matrix (Fin 49) (Fin 49) (ZMod 1009)) i j)
      (fun j => -hMark (ce (.inl i)) j) := by
  have he := (Matrix.mul_apply (M:=leftMat) (N:=actualMat) (i:=i) (k:=ce k)).trans (norm_all i (ce k))
  rcases k with j | j
  · exact he.trans (typedPivot i j)
  · exact he.trans (typedFree i j)
#print axioms exact_all
#print axioms typed_normalized

end RectangularH3.D8Arm1552.M13

namespace RectangularH3.D8Arm1552.M13
open RectangularH3.D8Coordinate1522 RectangularH3.Gale
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
theorem actual_arm_containment1552 (z : Fin 57 → ZMod 1009)
    (hz : armsZero1422 actualX actualY (rawMark 13) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 57, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using selected_zero1552 13 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce hfree typed_normalized z hk).symm⟩
#print axioms actual_arm_containment1552

end RectangularH3.D8Arm1552.M13
