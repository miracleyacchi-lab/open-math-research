import PairedClearSeatGuard194
import TwoTicketShared186

/-! Use the literal catalog middle quotient for both masked tickets.
The numerical input proves rank over the same symbolic raw marks used
by the physical rows, even if additional chart guards are needed. -/
namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split153
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153
noncomputable section

variable {a b c r u k₁ k₂ : ℕ} {M : Fin a → ℕ} {g : Fin a}
variable (R : (Σ i, Fin (M i)) ≃ Fin r) (F : MidFrames b M)
variable (pure : Fin u → Fin r) (C₁ : TicketChart r b k₁) (C₂ : TicketChart r b k₂)
variable (order : Fin (b-M g) ≃ Fin u ⊕ (Fin k₁ ⊕ Fin k₂))

abbrev twoTicketRaw194 : Matrix (Fin r) (Fin b) (MvPolynomial (RawVar r b) ℂ) :=
  fun i j => X (i,j)

def twoTicketRows194 (x : RawVar r b → ℂ) : Fin (b-M g) → Coords b :=
  (Matrix.fromRows ((Matrix.of (middleRaw x)).submatrix pure id)
    (Matrix.fromRows (C₁.eval (Matrix.of (middleRaw x)))
      (C₂.eval (Matrix.of (middleRaw x))))).submatrix order id

def twoTicketSymbol194 : Matrix (Fin (b-M g)) (Fin (b-M g)) (MvPolynomial (RawVar r b) ℂ) :=
  (twoTicketSeat twoTicketRaw194 (lab R g) (F g).symm pure
    (C₁.eval twoTicketRaw194) (C₂.eval twoTicketRaw194) order)ᵀ

theorem twoTicketSymbol_eval194 (x : RawVar r b → ℂ) :
    (twoTicketSymbol194 (g:=g) R F pure C₁ C₂ order).map (eval x) =
      (twoTicketSeat (Matrix.of (middleRaw x)) (lab R g) (F g).symm pure
        (C₁.eval (Matrix.of (middleRaw x))) (C₂.eval (Matrix.of (middleRaw x))) order)ᵀ := by
  have h : (twoTicketRaw194 (r:=r) (b:=b)).map (eval x) = Matrix.of (middleRaw x) := by
    ext i j
    exact eval_X (i,j)
  rw [twoTicketSymbol194, Matrix.transpose_map, twoTicketSeat_map,
    C₁.eval_map, C₂.eval_map, h]

theorem twoTicketSymbol_project194 (x : RawVar r b → ℂ) (j : Fin (b-M g)) :
    vecMul (twoTicketRows194 (g:=g) pure C₁ C₂ order x j) (middleChart R F x g) =
      ((twoTicketSymbol194 (g:=g) R F pure C₁ C₂ order).map (eval x)).col j := by
  rw [twoTicketSymbol_eval194, middleChart, middlePoly, eval_polyHead]
  have h : (markRows (b:=b) (lab R g)).map (eval x) =
      (Matrix.of (middleRaw x)).submatrix (lab R g) id := by
    ext i k
    exact eval_X (lab R g i,k)
  rw [h]
  funext i
  change ∑ l, twoTicketRows194 (g:=g) pure C₁ C₂ order x j l *
    literalHeadQuotient (F g) ((Matrix.of (middleRaw x)).submatrix (lab R g) id) l i =
      (twoTicketSeat (Matrix.of (middleRaw x)) (lab R g) (F g).symm pure
        (C₁.eval (Matrix.of (middleRaw x))) (C₂.eval (Matrix.of (middleRaw x))) order) j i
  rfl

theorem twoTicketSymbol_rank194 {p : ℕ}
    (Y : Matrix (Fin r) (Fin b) ℤ)
    (hd : (twoTicketSeat (Y.map (Int.castRingHom (ZMod p))) (lab R g) (F g).symm pure
      (C₁.eval (Y.map (Int.castRingHom (ZMod p))))
      (C₂.eval (Y.map (Int.castRingHom (ZMod p)))) order).det ≠ 0) :
    ∃ x : RawVar r b → ℂ,
      Function.Surjective (((twoTicketSymbol194 (g:=g) R F pure C₁ C₂ order).map (eval x)).mulVec) := by
  let x : RawVar r b → ℂ := fun ij => (Y ij.1 ij.2 : ℂ)
  have hY : Matrix.of (middleRaw x) = Y.map (Int.castRingHom ℂ) := rfl
  refine ⟨x,?_⟩
  rw [twoTicketSymbol_eval194,hY,Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_transpose]
  exact Matrix.mulVec_surjective_iff_isUnit.mp
    (twoTicketShared_ZMod_surj (F:=ℂ) Y (lab R g) (F g).symm pure C₁ C₂ order hd)

def twoTicketPhysical194 (next : Equiv.Perm (Fin a)) (D : SplitAddress a r)
    (mark : Fin (b-M g) → Fin r) {p : ℕ} (Y : Matrix (Fin r) (Fin b) ℤ)
    (hd : (twoTicketSeat (Y.map (Int.castRingHom (ZMod p))) (lab R g) (F g).symm pure
      (C₁.eval (Y.map (Int.castRingHom (ZMod p))))
      (C₂.eval (Y.map (Int.castRingHom (ZMod p)))) order).det ≠ 0)
    (Q : MvPolynomial (RawVar r b) ℂ) (hQ : Q ≠ 0)
    (origin : ∀ (x : RawVar r b → ℂ) (z : ListOf r c), ChartsAt R next F x →
      eval x Q ≠ 0 →
      ∀ j, box (axis g) (twoTicketRows194 (g:=g) pure C₁ C₂ order x j) (z (mark j)) ∈
        sameRaw R next D (middleRaw x) z) :
    PhysicalMiddleSeat (c:=c) R next D F g mark :=
  physicalSeat_clear_guard194 R next D F mark (twoTicketSymbol194 (g:=g) R F pure C₁ C₂ order)
    (twoTicketRows194 (g:=g) pure C₁ C₂ order) Q hQ (twoTicketSymbol_rank194 (g:=g) R F pure C₁ C₂ order Y hd)
    (fun x _ => twoTicketSymbol_project194 (g:=g) R F pure C₁ C₂ order x) origin

#print axioms twoTicketPhysical194
end
end RectangularH3.SmallWide.Paired186
