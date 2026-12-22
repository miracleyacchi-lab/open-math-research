import StarPhysical0338
import StarSeeds0411
import StarCrossFinite0338
namespace RectangularH3.StarBlocks0338
open Matrix Packed5

def crossRowEquiv : CrossRows ≃ Fin 20 :=
  (Equiv.prodCongr (Equiv.refl (Fin 5)) finProdFinEquiv).trans finProdFinEquiv
def crossColEquiv : CrossCols ≃ Fin 20 :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def crossReadNat : CrossRows → CrossCols → ℕ
  | (a,j,k),.inl (t,u) => if u=k then
      entry CrossFinite.X t a * entry CrossFinite.Y t j else 0
  | (a,j,k),.inr (t,u) => if u=j then
      entry CrossFinite.X (5+t) a * entry CrossFinite.Z (5+t) k else 0

theorem cross_read_20 : ∀ (i : CrossRows) (j : CrossCols),
    CrossFinite.crossNat (crossRowEquiv i) (crossColEquiv j) = crossReadNat i j := by decide +kernel

noncomputable def crossFrom (b c r : ℕ) : Marks b c r 2 ℂ where
  x0 _ _ := 0
  y0 _ _ := 0
  z0 _ _ := 0
  x1 j t i := entry CrossFinite.X (j.val*5+t.val) i
  y1 j t k := match k with
    | .inl _ => 0
    | .inr u => entry CrossFinite.Y (j.val*5+t.val) u
  z1 j t k := match k with
    | .inl _ => 0
    | .inr u => entry CrossFinite.Z (j.val*5+t.val) u

theorem cross_from_read (b c r : ℕ) :
    ((phys (crossFrom b c r)).submatrix (row (.inr (.inr pair01))) (col (.inr (.inr pair01)))) =
      (Matrix.of (fun i j : Fin 20 => (CrossFinite.crossNat i j : ℂ))).submatrix
        crossRowEquiv crossColEquiv := by
  ext i j
  change CrossRows at i
  change CrossCols at j
  change phys (crossFrom b c r) (row (.inr (.inr pair01)) i) (col (.inr (.inr pair01)) j) =
    (CrossFinite.crossNat (crossRowEquiv i) (crossColEquiv j) : ℂ)
  rw [cross_read_20]
  rcases i with ⟨a,u,v⟩
  rcases j with ⟨t,s⟩|⟨t,s⟩ <;>
    simp [phys,row,col,gx,gy,gz,crossFrom,pair01,crossReadNat]

theorem actual_cross_seed (b c r : ℕ) :
    Function.Surjective ((phys (crossFrom b c r)).submatrix (row (.inr (.inr pair01))) (col (.inr (.inr pair01)))).mulVec := by
  rw [cross_from_read]
  exact submatrix_equiv_surj _ crossRowEquiv crossColEquiv CrossFinite.cross_complex_surj

#print axioms cross_read_20
#print axioms actual_cross_seed
end RectangularH3.StarBlocks0338
