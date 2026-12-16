import PaperSmallSlotChecks62
import PaperSmallSlotLift62

open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Wide29.Forest39.Raster
def idx : JS ≃ Fin 36 := finSumFinEquiv

/- The first 26 rows are literal integral pure products, not residues. -/
def rawBase36 : Matrix (Fin 36) (Fin 36) ℤ := fun i k =>
  if i.val<26 then ((x i.val (k.val/6)*y i.val (k.val%6) : Nat) : ℤ)
  else if complement.getD (i.val-26) 0=k.val then 1 else 0

def rawTest36 (z : Fin 26) : Matrix (Fin 36) (Fin 36) ℤ := fun i k =>
  if i.val<26 then rawBase36 i k else directionEntry z.val (i.val-26) k.val

def rawBasis : Matrix JS JS ℤ := rawBase36.submatrix idx idx
def rawTest (z : Fin 26) : Matrix JS JS ℤ := (rawTest36 z).submatrix idx idx
def inv36 : Matrix (Fin 36) (Fin 36) P :=
  (lhs tEntry).map (Int.castRingHom P)
def invBasis : Matrix JS JS P := inv36.submatrix idx idx
def projMatrix (z : Fin 26) : Matrix (Fin 10) (Fin 10) P := rhs (qEntry z.val)
def invProj (z : Fin 26) : Matrix (Fin 10) (Fin 10) P :=
  (lhs (vEntry z.val)).map (Int.castRingHom P)

private theorem mapBase : rawBase36.map (Int.castRingHom P)=rhs baseEntry := by
  ext i k
  by_cases h : i.val<26
  · simp [rawBase36,baseEntry,rhs,h,ZMod.natCast_mod]
  · simp [rawBase36,baseEntry,rhs,h]

private theorem literal_base_inv : modm rawBasis*invBasis=1 := by
  change (rawBase36.submatrix idx idx).map (Int.castRingHom P) *
    inv36.submatrix idx idx=1
  have ht : rawBase36.map (Int.castRingHom P)*inv36=1 := by
    rw [mapBase]
    exact base_mod_check
  rw [← Matrix.submatrix_map,Matrix.submatrix_mul_equiv,ht,Matrix.submatrix_one_equiv]

private theorem same_pure_top (z : Fin 26) (i : Fin 26) (k : JS) :
    rawTest z (Sum.inl i) k=rawBasis (Sum.inl i) k := by
  have h : (idx (Sum.inl i)).val<26 := i.isLt
  simp [rawTest,rawBasis,rawTest36,h]

private theorem actual_projection (z : Fin 26) (i k : Fin 10) :
    (modm (rawTest z)*invBasis) (Sum.inr i) (Sum.inr k)=projMatrix z i k := by
  change (((rawTest36 z).submatrix idx idx).map (Int.castRingHom P) *
      inv36.submatrix idx idx) (Sum.inr i) (Sum.inr k)=_
  rw [← Matrix.submatrix_map,Matrix.submatrix_mul_equiv]
  have hi : (idx (Sum.inr i)).val=26+i.val := rfl
  have hk : (idx (Sum.inr k)).val=26+k.val := rfl
  have hin : ¬(idx (Sum.inr i)).val<26 := by rw [hi]; omega
  have hsub : (idx (Sum.inr i)).val-26=i.val := by rw [hi];omega
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply,
    Int.coe_castRingHom, rawTest36, if_neg hin, hsub, Int.cast_natCast,
    inv36,lhs,liftRow,hk]
  exact projected_mod_check z i k

theorem seed_basis_nonzero : (rawBasis.map (Int.castRingHom ℂ)).det≠0 :=
  base_nonzero rawBasis invBasis literal_base_inv

theorem seed_transverse_nonzero (z : Fin 26) :
    ((rawTest z).map (Int.castRingHom ℂ)).det≠0 :=
  project_nonzero (rawTest z) rawBasis invBasis (projMatrix z) (invProj z)
    literal_base_inv (same_pure_top z) (actual_projection z) (quotient_mod_check z)

#print axioms seed_basis_nonzero
#print axioms seed_transverse_nonzero
end RectangularH3.Paper.SmallSeam
