import SplitModLift155
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.SmallWide.Split186
open Matrix
open RectangularH3.SmallWide.RepChart153
open RectangularH3.SmallWide.SplitReverse153
noncomputable section

private theorem map_submatrix' {R U I J I' J' : Type*} (f : R → U)
    (A : Matrix I J R) (i : I' → I) (j : J' → J) :
    (A.submatrix i j).map f = (A.map f).submatrix i j := rfl

/-- A single nested ticket uses the true successor chart of its own owner.
Its tail kernel is computed inside that same donor coefficient frame. -/
def ticketRows {R : Type*} [CommRing R] {r b n s l d e k t : ℕ}
    (Y : Matrix (Fin r) (Fin b) R)
    (owner : Fin n → Fin r) (succ : Fin s → Fin r)
    (es : Fin b ≃ Fin s ⊕ Fin l)
    (ed : Fin n ≃ Fin l ⊕ Fin d)
    (et : Fin d ≃ Fin e ⊕ Fin k)
    (earlier : Fin e → Fin n) (core : Fin t → Fin n) : Matrix (Fin k) (Fin b) R :=
  let S := rawKernelFrame (Y.submatrix succ id) es
  let A := (Y.submatrix owner id * S)ᵀ
  let W := rawKernelFrame A ed
  let T := rawKernelFrame (W.submatrix earlier id) et
  ((W.submatrix core id * T)ᵀ * Y.submatrix (owner ∘ core) id)

theorem ticketRows_map {R U : Type*} [CommRing R] [CommRing U]
    {r b n s l d e k t : ℕ}
    (f : R →+* U) (Y : Matrix (Fin r) (Fin b) R)
    (owner : Fin n → Fin r) (succ : Fin s → Fin r)
    (es : Fin b ≃ Fin s ⊕ Fin l) (ed : Fin n ≃ Fin l ⊕ Fin d)
    (et : Fin d ≃ Fin e ⊕ Fin k) (earlier : Fin e → Fin n) (core : Fin t → Fin n) :
    (ticketRows Y owner succ es ed et earlier core).map f =
      ticketRows (Y.map f) owner succ es ed et earlier core := by
  simp only [ticketRows, Matrix.map_mul, Matrix.transpose_map, map_submatrix',
    rawKernelFrame_map]

/-- All three blocks (pure marks, two genuine nested tickets) have the
same raw input and are projected by one receiving frame. -/
def twoTicketSeat {R : Type*} [CommRing R] {r b h w u k₁ k₂ : ℕ}
    (Y : Matrix (Fin r) (Fin b) R)
    (receiver : Fin h → Fin r) (er : Fin b ≃ Fin h ⊕ Fin w)
    (pure : Fin u → Fin r)
    (T₁ : Matrix (Fin k₁) (Fin b) R) (T₂ : Matrix (Fin k₂) (Fin b) R)
    (order : Fin w ≃ Fin u ⊕ (Fin k₁ ⊕ Fin k₂)) : Matrix (Fin w) (Fin w) R :=
  ((Matrix.fromRows (Y.submatrix pure id) (Matrix.fromRows T₁ T₂)).submatrix order id) *
    rawKernelFrame (Y.submatrix receiver id) er

theorem twoTicketSeat_map {R U : Type*} [CommRing R] [CommRing U] {r b h w u k₁ k₂ : ℕ}
    (f : R →+* U) (Y : Matrix (Fin r) (Fin b) R)
    (receiver : Fin h → Fin r) (er : Fin b ≃ Fin h ⊕ Fin w)
    (pure : Fin u → Fin r)
    (T₁ : Matrix (Fin k₁) (Fin b) R) (T₂ : Matrix (Fin k₂) (Fin b) R)
    (order : Fin w ≃ Fin u ⊕ (Fin k₁ ⊕ Fin k₂)) :
    (twoTicketSeat Y receiver er pure T₁ T₂ order).map f =
      twoTicketSeat (Y.map f) receiver er pure (T₁.map f) (T₂.map f) order := by
  rw [twoTicketSeat, Matrix.map_mul, rawKernelFrame_map, twoTicketSeat]
  congr 1
  ext i j
  rcases h : order i with a|(a|a) <;>
    simp only [Matrix.map_apply, Matrix.submatrix_apply, h] <;> rfl

/-- The determinant of a single combined integer chart can be certified
modularly. Rank of either ticket separately is not a sufficient hypothesis. -/
theorem twoTicketSeat_ZMod_surj {F : Type*} [Field F] [CharZero F] {p r b h w u k₁ k₂ : ℕ}
    (Y : Matrix (Fin r) (Fin b) ℤ) (receiver : Fin h → Fin r)
    (er : Fin b ≃ Fin h ⊕ Fin w) (pure : Fin u → Fin r)
    (T₁ : Matrix (Fin k₁) (Fin b) ℤ) (T₂ : Matrix (Fin k₂) (Fin b) ℤ)
    (order : Fin w ≃ Fin u ⊕ (Fin k₁ ⊕ Fin k₂))
    (hd : (twoTicketSeat (Y.map (Int.castRingHom (ZMod p))) receiver er pure
      (T₁.map (Int.castRingHom (ZMod p))) (T₂.map (Int.castRingHom (ZMod p))) order).det ≠ 0) :
    Function.Surjective
      (twoTicketSeat (Y.map (Int.castRingHom F)) receiver er pure
        (T₁.map (Int.castRingHom F)) (T₂.map (Int.castRingHom F)) order).mulVec := by
  rw [← twoTicketSeat_map]
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply Ne.isUnit
  apply det_nonzero_cast_of_mod (p:=p)
  rw [twoTicketSeat_map]
  exact hd

#print axioms ticketRows_map
#print axioms twoTicketSeat_ZMod_surj
end
end RectangularH3.SmallWide.Split186
