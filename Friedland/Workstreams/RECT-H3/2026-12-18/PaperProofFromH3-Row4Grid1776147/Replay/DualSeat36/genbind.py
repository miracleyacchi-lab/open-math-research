from pathlib import Path
import json
d=json.loads(Path('Seat36Normalized188.json').read_text())
write=lambda n,s: Path(n+'.lean').write_text(s)
fmt=lambda A:'#[\n'+',\n'.join('  #['+','.join(map(str,row))+']' for row in A)+'\n]'
for k,n,l,x,t,s in [(15,42,28,1,13,43),(16,43,29,3,11,42)]:
 for kind,num,orig,func,ex in [
 ('Donor',l,'Successor','donorNat','(Raw.sharedResidues.submatrix C.owner id * normalizedFrame C.es (matrixOf Successor%d.upper))ᵀ'%k),
 ('Tail',t,'Donor','tailNat','(normalizedFrame C.ed (matrixOf Donor%d.upper)).submatrix C.earlier id'%k)]:
  free=14 if kind=='Donor' else x
  e='ed' if kind=='Donor' else 'et'
  cast=func+'_cast'
  write(f'Seat36Bind{kind}{k}188',f'''import Seat36NatExpr188
import Seat36Chart{kind}{k}188
import Seat36Chart{orig}{k}188

namespace RectangularH3.SmallWide.Split188.Bind{kind}{k}
open Matrix RectangularH3.SmallWide.RepChart153 RectangularH3.SmallWide.Split186
noncomputable section

abbrev C := Seat36.ticket{k}
abbrev A := {ex}

set_option maxHeartbeats 5000000 in
private theorem checkLeft : ∀ i j : Fin {num},
    {func} C {orig}{k}.upper i (C.{e}.symm (.inl j)) = digit {kind}{k}.pivot i.val j.val := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem checkRight : ∀ i : Fin {num}, ∀ j : Fin {free},
    {func} C {orig}{k}.upper i (C.{e}.symm (.inr j)) = digit {kind}{k}.free i.val j.val := by
  decide +kernel

theorem pivot_read : pivotLeft A C.{e} = matrixOf {kind}{k}.pivot := by
  ext i j
  exact ({cast} _ _ _ _).symm.trans (congrArg (fun a : Nat => (a : Q)) (checkLeft i j))

theorem free_read : pivotRight A C.{e} = matrixOf {kind}{k}.free := by
  ext i j
  exact ({cast} _ _ _ _).symm.trans (congrArg (fun a : Nat => (a : Q)) (checkRight i j))

theorem normal_def : pivotLeft A C.{e} * matrixOf {kind}{k}.upper = -pivotRight A C.{e} := by
  rw [pivot_read, free_read]
  exact {kind}{k}.normal_equation

theorem nonzero_pivot : (pivotLeft A C.{e}).det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by norm_num⟩
  rw [pivot_read]
  exact det_ne_of_rightInverse {kind}{k}.pivot_has_right_inverse

#print axioms normal_def
#print axioms nonzero_pivot
end
end RectangularH3.SmallWide.Split188.Bind{kind}{k}
''')
 # serialized normalized ticket digits from archived reductions
 idx=1 if k==15 else 0
 write(f'Seat36BindTicket{k}188',f'''import Seat36NatExpr188
import Seat36ChartDonor{k}188
import Seat36ChartTail{k}188

namespace RectangularH3.SmallWide.Split188.BindTicket{k}
open Matrix

def digitsTicket : Digits := {fmt(d["normalizedTickets"][idx])}

set_option maxHeartbeats 5000000 in
private theorem checkTicket : ∀ i : Fin {x}, ∀ j : Fin 71,
    ticketNat Seat36.ticket{k} Donor{k}.upper Tail{k}.upper i j = digit digitsTicket i.val j.val := by
  decide +kernel

theorem ticket_read : ticketNorm Seat36.ticket{k} Donor{k}.upper Tail{k}.upper = matrixOf digitsTicket := by
  ext i j
  exact (ticketNat_cast _ _ _ _ _).symm.trans (congrArg (fun a : Nat => (a : Q)) (checkTicket i j))

#print axioms ticket_read
end RectangularH3.SmallWide.Split188.BindTicket{k}
''')
write("Seat36BindRows188",f'''import Seat36BindTicket15188
import Seat36BindTicket16188

namespace RectangularH3.SmallWide.Split188
open Matrix

def seatRowNat (i : Fin 29) (j : Fin 71) : Nat :=
  match Seat36.order i with
  | .inl v => marksNat (Seat36.pure v) j
  | .inr (.inl v) => digit BindTicket16.digitsTicket v.val j.val
  | .inr (.inr v) => digit BindTicket15.digitsTicket v.val j.val

def digitsRows : Digits := {fmt(d["normalizedRows"])}

set_option maxHeartbeats 5000000 in
private theorem checkRows : ∀ i : Fin 29, ∀ j : Fin 71,
    seatRowNat i j = digit digitsRows i.val j.val := by
  decide +kernel

theorem seat_rows_read : (Matrix.fromRows (Raw.sharedResidues.submatrix Seat36.pure id)
    (Matrix.fromRows (ticketNorm Seat36.ticket16 Donor16.upper Tail16.upper)
      (ticketNorm Seat36.ticket15 Donor15.upper Tail15.upper))).submatrix Seat36.order id =
    matrixOf digitsRows := by
  rw [BindTicket16.ticket_read, BindTicket15.ticket_read]
  ext i j
  have h := congrArg (fun a : Nat => (a : Q)) (checkRows i j)
  simp only [Matrix.submatrix_apply, id_eq]
  rcases ho : Seat36.order i with v | (v | v)
  · rw [Matrix.fromRows_apply_inl]
    change Raw.sharedResidues (Seat36.pure v) j = (digit digitsRows i.val j.val : Q)
    simpa only [seatRowNat, ho, marksNat_cast] using h
  · rw [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl]
    change (digit BindTicket16.digitsTicket v.val j.val : Q) = (digit digitsRows i.val j.val : Q)
    simpa only [seatRowNat, ho] using h
  · rw [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inr]
    change (digit BindTicket15.digitsTicket v.val j.val : Q) = (digit digitsRows i.val j.val : Q)
    simpa only [seatRowNat, ho] using h

#print axioms seat_rows_read
end RectangularH3.SmallWide.Split188
''')
write("Seat36BindSeat188",'''import Seat36BindRows188
import Seat36RawReceiver188
import Seat36Scaling188

namespace RectangularH3.SmallWide.Split188
open Matrix RectangularH3.SmallWide.Split186

set_option maxHeartbeats 5000000 in
private theorem checkSeat : ∀ i j : Fin 29,
    matNat (fun (x : Fin 29) (y : Fin 71) => digit digitsRows x.val y.val)
      (normNat Seat36.er Receiver.upper) i j = digit Scaling.norm i.val j.val := by
  decide +kernel

theorem seat_read : normalizedSeat Raw.sharedResidues Seat36.er Seat36.pure
    (ticketNorm Seat36.ticket16 Donor16.upper Tail16.upper)
    (ticketNorm Seat36.ticket15 Donor15.upper Tail15.upper)
    Seat36.order (matrixOf Receiver.upper) = matrixOf Scaling.norm := by
  unfold normalizedSeat
  rw [seat_rows_read]
  ext i j
  have h := congrArg (fun a : Nat => (a : Q)) (checkSeat i j)
  simpa only [matNat_cast, Matrix.mul_apply, matrixOf, normNat_cast] using h

#print axioms seat_read
end RectangularH3.SmallWide.Split188
''')
write("Seat36BindClose188",'''import Seat36BindSeat188
import Mathlib.Tactic.NormNum.Prime
import Seat36BindDonor15188
import Seat36BindDonor16188
import Seat36BindTail15188
import Seat36BindTail16188
import Seat36RawSuccessor15188
import Seat36RawSuccessor16188

namespace RectangularH3.SmallWide.Split188
open Matrix RectangularH3.SmallWide.Split186
noncomputable section
local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem seat36_residue_det_ne_zero :
    (twoTicketSeat Raw.sharedResidues Seat36.receiver Seat36.er Seat36.pure
      (Seat36.ticket16.eval Raw.sharedResidues) (Seat36.ticket15.eval Raw.sharedResidues)
      Seat36.order).det ≠ 0 := by
  let Y := Raw.sharedResidues
  let C := Seat36.ticket16
  let D := Seat36.ticket15
  obtain ⟨α, hα, ha⟩ := ticketRows_normalized Y C.owner C.succ C.es C.ed C.et C.earlier C.core
    (matrixOf Successor16.upper) (matrixOf Donor16.upper) (matrixOf Tail16.upper)
    RawSuccessor16.normal_def RawSuccessor16.nonzero_pivot BindDonor16.normal_def
    BindDonor16.nonzero_pivot BindTail16.normal_def BindTail16.nonzero_pivot
  obtain ⟨β, hβ, hb⟩ := ticketRows_normalized Y D.owner D.succ D.es D.ed D.et D.earlier D.core
    (matrixOf Successor15.upper) (matrixOf Donor15.upper) (matrixOf Tail15.upper)
    RawSuccessor15.normal_def RawSuccessor15.nonzero_pivot BindDonor15.normal_def
    BindDonor15.nonzero_pivot BindTail15.normal_def BindTail15.nonzero_pivot
  apply twoTicketSeat_det_ne_of_normalized Y Seat36.receiver Seat36.er Seat36.pure
    (C.eval Y) (ticketNorm C Donor16.upper Tail16.upper)
    (D.eval Y) (ticketNorm D Donor15.upper Tail15.upper) Seat36.order
    (matrixOf Receiver.upper) RawReceiver.normal_def RawReceiver.nonzero_pivot
    α β hα hβ ha hb (matrixOf Scaling.norm) Scaling.normalized_det_ne_zero (fun _ => 1)
  intro i j
  rw [one_mul, seat_read]

theorem seat36_shared_surjective {F : Type*} [Field F] [CharZero F] :
    Function.Surjective
      (twoTicketSeat (Raw.sharedY.map (Int.castRingHom F)) Seat36.receiver Seat36.er Seat36.pure
        (Seat36.ticket16.eval (Raw.sharedY.map (Int.castRingHom F)))
        (Seat36.ticket15.eval (Raw.sharedY.map (Int.castRingHom F))) Seat36.order).mulVec := by
  apply twoTicketShared_ZMod_surj (p := 65521)
  rw [Raw.shared_reduction]
  exact seat36_residue_det_ne_zero

#print axioms seat36_residue_det_ne_zero
#print axioms seat36_shared_surjective
end
end RectangularH3.SmallWide.Split188
''')
