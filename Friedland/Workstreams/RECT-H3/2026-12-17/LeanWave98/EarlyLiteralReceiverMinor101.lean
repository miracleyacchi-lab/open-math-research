import EarlySecondGapRawRank100

/-! A nonzero polynomial minor on the actual two arrays underlying the
one-receiver specialization. Middle flags are retained through the affine
fibre and the receiver's original pivot third labels stay fixed. -/
namespace RectangularH3.EarlyTransport46
open Matrix MvPolynomial
noncomputable section

variable {r b s k e c : ℕ}

abbrev ReceiverVar101 (r s c : ℕ) :=
  Packet.SlotsVar r s ⊕ (Fin r × Fin c)

def receiverThird101 (Z₀ : Matrix (Fin r) (Fin c) ℂ)
    (fixed : Finset (Fin r)) (w : ReceiverVar101 r s c → ℂ) :
    Matrix (Fin r) (Fin c) ℂ :=
  fun i j => if i ∈ fixed then Z₀ i j else w (.inr (i,j))

def receiverMiddle101 (Y₀ : Matrix (Fin r) (Fin b) ℂ)
    (U : Matrix (Fin s) (Fin b) ℂ) (w : ReceiverVar101 r s c → ℂ) :
    Matrix (Fin r) (Fin b) ℂ := Packet.atFibre Y₀ U (w ∘ Sum.inl)

def rawReceiverProducts101 (Y : Matrix (Fin r) (Fin k) ℂ)
    (Z : Matrix (Fin r) (Fin e) ℂ) (list : Fin e → Fin k ↪ Fin r)
    (ev : Fin e × Fin k → Fin r) : Matrix (Fin e × Fin k) (Fin e × Fin k) ℂ :=
  fun a p => Y (list a.1 a.2) p.2 * Z (ev a) p.1

abbrev RP (r s c : ℕ) := MvPolynomial (ReceiverVar101 r s c) ℂ

def receiverMinorMatrix101 (Y₀ : Matrix (Fin r) (Fin b) ℂ)
    (U : Matrix (Fin s) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (Z₀ : Matrix (Fin r) (Fin c) ℂ) (Qz : Matrix (Fin c) (Fin e) ℂ)
    (fixed : Finset (Fin r)) (list : Fin e → Fin k ↪ Fin r)
    (ev : Fin e × Fin k → Fin r) :
    Matrix (Fin e × Fin k) (Fin e × Fin k) (RP r s c) :=
  let My : Matrix (Fin r) (Fin s) (RP r s c) := fun i j => X (.inl (i,j))
  let Mz : Matrix (Fin r) (Fin c) (RP r s c) := fun i j =>
    if i ∈ fixed then C (Z₀ i j) else X (.inr (i,j))
  let Y := (Y₀.map C + My * U.map C) * Q.map C
  let Z := Mz * Qz.map C
  fun a p => Y (list a.1 a.2) p.2 * Z (ev a) p.1

set_option maxHeartbeats 400000 in
theorem eval_receiver_minor101 (Y₀ : Matrix (Fin r) (Fin b) ℂ)
    (U : Matrix (Fin s) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (Z₀ : Matrix (Fin r) (Fin c) ℂ) (Qz : Matrix (Fin c) (Fin e) ℂ)
    (fixed : Finset (Fin r)) (list : Fin e → Fin k ↪ Fin r)
    (ev : Fin e × Fin k → Fin r) (w : ReceiverVar101 r s c → ℂ) :
    (receiverMinorMatrix101 Y₀ U Q Z₀ Qz fixed list ev).map (eval w) =
      rawReceiverProducts101 (receiverMiddle101 Y₀ U w * Q)
        (receiverThird101 Z₀ fixed w * Qz) list ev := by
  have hc {I J : Type} (M : Matrix I J ℂ) :
      (M.map (C : ℂ →+* RP r s c)).map (eval w) = M := by ext; simp
  let My : Matrix (Fin r) (Fin s) (RP r s c) := fun i j => X (.inl (i,j))
  let Mz : Matrix (Fin r) (Fin c) (RP r s c) := fun i j =>
    if i ∈ fixed then C (Z₀ i j) else X (.inr (i,j))
  have hm : My.map (eval w) = Packet.middleMatrix (w ∘ Sum.inl) := by
    ext i j
    change eval w (X (.inl (i,j))) = w (.inl (i,j))
    exact eval_X _
  have hz : Mz.map (eval w) = receiverThird101 Z₀ fixed w := by
    ext i j
    change eval w (if i ∈ fixed then C (Z₀ i j) else X (.inr (i,j))) =
      (if i ∈ fixed then Z₀ i j else w (.inr (i,j)))
    split_ifs <;> simp only [eval_C,eval_X]
  let Yp : Matrix (Fin r) (Fin k) (RP r s c) :=
    (Y₀.map C + My * U.map C) * Q.map C
  let Zp : Matrix (Fin r) (Fin e) (RP r s c) := Mz * Qz.map C
  have hY : Yp.map (eval w) = receiverMiddle101 Y₀ U w * Q := by
    unfold Yp
    rw [Matrix.map_mul,Matrix.map_add,Matrix.map_mul,hc Y₀,hm,hc U,hc Q] <;>
      first |rfl| exact map_add (eval w)
  have hZ : Zp.map (eval w) = receiverThird101 Z₀ fixed w * Qz := by
    unfold Zp
    rw [Matrix.map_mul,hz,hc Qz]
  ext a p
  change eval w (Yp (list a.1 a.2) p.2 * Zp (ev a) p.1) = _
  rw [map_mul]
  change (Yp.map (eval w)) (list a.1 a.2) p.2 * (Zp.map (eval w)) (ev a) p.1 = _
  rw [hY,hZ]
  rfl

theorem receiver_minor_nonzero101 (Y₀ : Matrix (Fin r) (Fin b) ℂ)
    (U : Matrix (Fin s) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (Z₀ : Matrix (Fin r) (Fin c) ℂ) (Qz : Matrix (Fin c) (Fin e) ℂ)
    (fixed : Finset (Fin r)) (list : Fin e → Fin k ↪ Fin r)
    (ev : Fin e × Fin k → Fin r)
    (t : Packet.SlotsVar r s → ℂ) (Z : Matrix (Fin r) (Fin c) ℂ)
    (hZ : ∀ i ∈ fixed, Z i = Z₀ i)
    (hr : Function.Surjective (fun v => vecMul v
      (rawReceiverProducts101 (Packet.atFibre Y₀ U t * Q) (Z*Qz) list ev))) :
    let D := (receiverMinorMatrix101 Y₀ U Q Z₀ Qz fixed list ev).det
    D ≠ 0 ∧
      ∀ w, eval w D ≠ 0 →
        Function.Surjective (fun v => vecMul v
          (rawReceiverProducts101 (receiverMiddle101 Y₀ U w * Q)
            (receiverThird101 Z₀ fixed w * Qz) list ev)) := by
  let w₀ : ReceiverVar101 r s c → ℂ := Sum.elim t (fun ij => Z ij.1 ij.2)
  have hy₀ : receiverMiddle101 Y₀ U w₀ = Packet.atFibre Y₀ U t := rfl
  have hz₀ : receiverThird101 Z₀ fixed w₀ = Z := by
    ext i j
    by_cases hi : i ∈ fixed
    · exact (if_pos hi).trans (congrFun (hZ i hi).symm j)
    · exact if_neg hi
  have heval (w : ReceiverVar101 r s c → ℂ) :
    eval w (receiverMinorMatrix101 Y₀ U Q Z₀ Qz fixed list ev).det =
      (rawReceiverProducts101 (receiverMiddle101 Y₀ U w * Q)
        (receiverThird101 Z₀ fixed w * Qz) list ev).det :=
    ((eval w).map_det _).trans (congrArg Matrix.det
      (eval_receiver_minor101 Y₀ U Q Z₀ Qz fixed list ev w))
  refine ⟨?_,fun w hw => ?_⟩
  · have hh := heval w₀
    rw [hy₀,hz₀] at hh
    intro hn
    rw [hn,map_zero] at hh
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.vecMul_surjective_iff_isUnit.mp hr))) hh.symm
  · exact Matrix.vecMul_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (fun x => hw ((heval w).trans x))))

#print axioms eval_receiver_minor101
#print axioms receiver_minor_nonzero101
end
end RectangularH3.EarlyTransport46
