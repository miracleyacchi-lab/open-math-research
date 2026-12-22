import Band91PairPhysicalWords1818

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix

abbrev band91FlatPairIndex1818 : Fin 169 ≃ (Fin 13 × Fin 13) :=
  (finProdFinEquiv (m:=13) (n:=13)).symm

def band91FlatPhysicalPair1818 : Matrix (Fin 134) (Fin 169) (ZMod 1009) :=
  pairRawPhysical1818

theorem band91_pair_flat_read1818 :
    band91FlatPhysicalPair1818 = pair91seed1.submatrix id band91FlatPairIndex1818 := by
  ext t v
  rfl

theorem band91_pair_flatten_zero1818
    (x : (Fin 13 × Fin 13) → ZMod 1009) (hx : pair91seed1.mulVec x = 0) :
    band91FlatPhysicalPair1818.mulVec (x ∘ band91FlatPairIndex1818) = 0 := by
  rw [band91_pair_flat_read1818, Matrix.submatrix_mulVec_equiv]
  have h : ((x ∘ band91FlatPairIndex1818) ∘ band91FlatPairIndex1818.symm) = x := by
    funext p
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rw [h,hx]
  rfl

theorem band91_flat_conormal_pair1818
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0)
    (k : Fin 91) :
    band91FlatPhysicalPair1818.mulVec
      (fun q => u ((band91FlatPairIndex1818 q).1,(band91FlatPairIndex1818 q).2,k)) = 0 :=
  band91_pair_flatten_zero1818 (fun q => u (q.1,q.2,k)) (literal_pair91seed1_zero1741 u h k)

#print axioms band91_pair_flat_read1818
#print axioms band91_flat_conormal_pair1818
end RectangularH3.LowDeficit.BAND
