import Band91Window0ActualConstraint1818
import Band91Window0NativeKernel1818
import BandOneSidedCarry1818

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev initGroupFlat1818 : Fin 3 × Fin 11 ≃ Fin 33 :=
  finProdFinEquiv

def window0PostSelect1818 (g : Fin 3) : Matrix (Fin 11) (Fin 9) (ZMod 1009) :=
  bWindow01818.submatrix (fun f => initGroupFlat1818 (g,f)) id

def window0PostReader1818 (k : Fin 91) : Matrix (Fin 35) (Fin 9) (ZMod 1009) :=
  if hk : k.val < 3 then band91InitialReader1818 ⟨k.val,hk⟩ * window0PostSelect1818 ⟨k.val,hk⟩
  else 0

attribute [local irreducible] bWindow01818 band91InitialReader1818

/-- The true initial physical three-slice state is carried through the first
window to nine variables. Only slice 2 remains active; if the nine variables
are zero then all first three physical slices vanish, including the retired
two. No reverse AN condition is required. -/
theorem band91_window0_actual_carry1818
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0)
    (s : Band91InitialThreeState1818 u) :
    bandCarry1818 s.z 2 3 window0PostReader1818 := by
  let flat := band91FlattenActive1818 u s
  let q (f : Fin 9) : ZMod 1009 := flat (window0NormIndex1818 (.inr f))
  have hN : bWindow01818.mulVec q = flat :=
    window0_kernel_reconstruct1818 flat (band91_window0_C_zero1818 u h s)
  have hp (g : Fin 3) : (window0PostSelect1818 g).mulVec q = s.active g := by
    funext f
    change (bWindow01818.mulVec q) (initGroupFlat1818 (g,f)) = s.active g f
    exact (congrFun hN (initGroupFlat1818 (g,f))).trans
      (congrArg₂ s.active (window0_owner_of_product1818 g f) (window0_column_of_product1818 g f))
  refine ⟨q,?_,?_⟩
  · intro k hlo hhi
    let g : Fin 3 := ⟨k.val,hhi⟩
    have he : band91FirstThree1818 g = k := Fin.ext rfl
    have hh := s.read g
    rw [he] at hh
    simp only [window0PostReader1818,hhi,dite_true]
    rw [← Matrix.mulVec_mulVec, hp g]
    exact hh
  · intro hq k hhi
    let g : Fin 3 := ⟨k.val,hhi⟩
    have he : band91FirstThree1818 g = k := Fin.ext rfl
    have hg := hp g
    rw [hq,Matrix.mulVec_zero] at hg
    have hh := s.read g
    rw [he,← hg,Matrix.mulVec_zero] at hh
    exact hh.symm

#print axioms band91_window0_actual_carry1818
end RectangularH3.LowDeficit.BAND
