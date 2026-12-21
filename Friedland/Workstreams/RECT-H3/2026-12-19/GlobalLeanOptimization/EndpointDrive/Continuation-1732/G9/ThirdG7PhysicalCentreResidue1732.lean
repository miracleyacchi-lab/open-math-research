import ThirdG7StackedCentre1624

namespace RectangularH3.ThirdG9
open Matrix
variable {K I P Q : Type*} [Field K] [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq P] [DecidableEq Q]

/-- The same centre lift used by the prefix constraints, as a literal
zero-pivot representative without choosing any new vectors. -/
noncomputable def g7FirstActualResidue (U : Matrix I P K) (V : Matrix Q I K)
    (p : P → I) (hp : (U.submatrix p id).det ≠ 0) (hVU : V * U = 0)
    (x : I → K) (hx : V *ᵥ x = 0) : (g7LiteralStacked V p).ker :=
  let h := actualCentreLift_erase V U p hp hVU x hx
  ⟨x - U *ᵥ actualCentreLiftCoords U p x, LinearMap.mem_ker.mpr (Prod.ext h.2 h.1)⟩

theorem g7_centre_residue_pairing_readback
    (U : Matrix I P K) (V : Matrix Q I K) (p : P → I) (q : Q → I)
    (hp : (U.submatrix p id).det ≠ 0) (hq : (Vᵀ.submatrix q id).det ≠ 0)
    (hVU : V * U = 0) (hUV : Uᵀ * Vᵀ = 0)
    (x y : I → K) (hx : V *ᵥ x = 0) (hy : Uᵀ *ᵥ y = 0) :
    dotProduct (g7FirstActualResidue U V p hp hVU x hx).val
      (g7FirstActualResidue Vᵀ Uᵀ q hq hUV y hy).val = dotProduct x y := by
  let x' := g7FirstActualResidue U V p hp hVU x hx
  let z := actualCentreLiftCoords Vᵀ q y
  have hZ : V *ᵥ x'.val = 0 := by
    have hh : (x'.val ∘ p, V *ᵥ x'.val) = 0 := LinearMap.mem_ker.mp x'.property
    exact congrArg Prod.snd hh
  have hf : dotProduct x'.val (Vᵀ *ᵥ z) = 0 := by
    rw [Matrix.dotProduct_transpose_mulVec,hZ,dotProduct_zero]
  change dotProduct x'.val (y - Vᵀ *ᵥ z) = dotProduct x y
  rw [dotProduct_sub,hf,sub_zero]
  change dotProduct (x - U *ᵥ actualCentreLiftCoords U p x) y = dotProduct x y
  rw [sub_dotProduct]
  have ht : dotProduct (U *ᵥ actualCentreLiftCoords U p x) y = 0 := by
    calc
      _ = dotProduct y (U *ᵥ actualCentreLiftCoords U p x) := dotProduct_comm _ _
      _ = dotProduct (actualCentreLiftCoords U p x) (Uᵀ *ᵥ y) := by
        simpa only [Matrix.transpose_transpose] using
          Matrix.dotProduct_transpose_mulVec Uᵀ y (actualCentreLiftCoords U p x)
      _ = 0 := by rw [hy,dotProduct_zero]
  rw [ht,sub_zero]

#print axioms g7_centre_residue_pairing_readback
end RectangularH3.ThirdG9
