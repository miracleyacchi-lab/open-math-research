import Band91PairNativeKernel1818
import Band91FlatPhysicalPair1818
import Band91PhysicalSliceArms1818
import Band91Arm0NativeKernel1818
import Band91Arm1NativeKernel1818
import Band91Arm2NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix

abbrev band91FirstThree1818 (j : Fin 3) : Fin 91 := Fin.castLE (by decide) j

def band91InitialReader1818 (g : Fin 3) : Matrix (Fin 35) (Fin 11) (ZMod 1009) :=
  if g.val=0 then nArm01818
  else if g.val=1 then nArm11818
  else nArm21818

/-- A one-sided state: physical conormal slices read in the exact common
radial-pair frame, and the first three slices read in their exact arm
frames, on the same physical configuration. No reverse implication. -/
structure Band91InitialThreeState1818 (u : TensorIndex 13 13 91 → ZMod 1009) where
  z : Fin 91 → Fin 35 → ZMod 1009
  active : Fin 3 → Fin 11 → ZMod 1009
  raw : ∀ i j k, u (i,j,k) = ∑ v : Fin 35, (pairNat1818 i j v : ZMod 1009) * z k v
  read : ∀ g : Fin 3, (band91InitialReader1818 g).mulVec (active g) = z (band91FirstThree1818 g)

attribute [local irreducible] pairRawPhysical1818 nArm01818 nArm11818 nArm21818

theorem band91_pair_slice_read1818
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0) :
    ∃ z : Fin 91 → Fin 35 → ZMod 1009,
      ∀ i j k, u (i,j,k) = ∑ v : Fin 35, (pairNat1818 i j v : ZMod 1009) * z k v := by
  let x (k : Fin 91) (q : Fin 169) := u ((band91FlatPairIndex1818 q).1,(band91FlatPairIndex1818 q).2,k)
  let z (k : Fin 91) (f : Fin 35) := x k (pairNormIndex1818 (.inr f))
  refine ⟨z,?_⟩
  intro i j k
  have hx : pairPhysicalMatrix1818.mulVec (x k) = 0 := band91_flat_conormal_pair1818 u h k
  have hp := pair_kernel_reconstruct1818 (x k) hx
  let q := band91FlatPairIndex1818.symm (i,j)
  have hq : band91FlatPairIndex1818 q = (i,j) := band91FlatPairIndex1818.apply_symm_apply _
  have hcoef (v : Fin 35) : pairNMatrix1818 q v = (pairNat1818 i j v : ZMod 1009) := by
    change (pairNat1818 (band91FlatPairIndex1818 q).1 (band91FlatPairIndex1818 q).2 v : ZMod 1009) = _
    rw [hq]
  have he := congrFun hp q
  change (∑ v : Fin 35, pairNMatrix1818 q v * z k v) =
    u ((band91FlatPairIndex1818 q).1,(band91FlatPairIndex1818 q).2,k) at he
  simpa only [hcoef,hq] using he.symm

theorem band91_initial_three_state1818
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0) :
    Nonempty (Band91InitialThreeState1818 u) := by
  obtain ⟨z,hz⟩ := band91_pair_slice_read1818 u h
  have h0 : Matrix.mulVec arm0PhysicalMatrix1818 (z 0) = 0 := band91_actual_slice_arms1818 u h 0 (z 0) (fun i j => hz i j 0)
  have h1 : Matrix.mulVec arm1PhysicalMatrix1818 (z 1) = 0 := band91_actual_slice_arms1818 u h 1 (z 1) (fun i j => hz i j 1)
  have h2 : Matrix.mulVec arm2PhysicalMatrix1818 (z 2) = 0 := band91_actual_slice_arms1818 u h 2 (z 2) (fun i j => hz i j 2)
  let active (g : Fin 3) (f : Fin 11) : ZMod 1009 :=
    if g.val=0 then z 0 (arm0Index1818 (.inr f))
    else if g.val=1 then z 1 (arm1Index1818 (.inr f))
    else z 2 (arm2Index1818 (.inr f))
  refine ⟨⟨z,active,hz,?_⟩⟩
  intro g
  have hg : g=0 ∨ g=1 ∨ g=2 := by
    have hlt := g.isLt
    have h : g.val = 0 ∨ g.val = 1 ∨ g.val = 2 := by omega
    rcases h with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hg with h'|h'|h' <;> subst g
  · exact arm0_kernel_reconstruct1818 (z 0) h0
  · exact arm1_kernel_reconstruct1818 (z 1) h1
  · exact arm2_kernel_reconstruct1818 (z 2) h2

#print axioms band91_pair_slice_read1818
#print axioms band91_initial_three_state1818
end RectangularH3.LowDeficit.BAND
