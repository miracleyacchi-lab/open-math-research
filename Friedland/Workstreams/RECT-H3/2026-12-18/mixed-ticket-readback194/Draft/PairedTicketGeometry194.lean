import TwoTicketPhysicalOrigin188
import SplitTicket159
import PairedCatalogAdapters189
import PairedMiddleGate186

/-! Canonical typed ticket for any actual band: the numerical chart's
earlier rows are exactly the original earlier positions and its core
is exactly the original leading block. -/
namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.RepChart153
noncomputable section

variable {a b c r : ℕ} {M W T : Fin a → ℕ}
variable (R : (Σ i, Fin (M i)) ≃ Fin r) (next : Equiv.Perm (Fin a))

/-- The orders are fixed before choosing the raw witness. The same
constructor is used on the two donors independently. -/
def catalogTicketChart194 (i : Fin a) (h : Fin (T i)) (k : ℕ)
    (hs : M (next i) ≤ b) (hw : W i + T i ≤ M i)
    (hd : (b - M (next i)) + (h.val+k) = M i) : TicketChart r b k where
  n := M i
  s := M (next i)
  l := b - M (next i)
  d := h.val+k
  e := h.val
  t := W i
  owner := lab R i
  succ := lab R (next i)
  es := (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))).symm
  ed := (finSumFinEquiv.trans (finCongr hd)).symm
  et := finSumFinEquiv.symm
  earlier v := ⟨W i+v.val, by have := v.isLt; have := h.isLt; omega⟩
  core v := ⟨v.val, by have := v.isLt; omega⟩

variable (P : ∀ i, Fin (M i) → Fin a)

theorem catalogTicket_origin194 (i g : Fin a) (h : Fin (T i)) (k : ℕ)
    (hs : M (next i) ≤ b) (hw : W i + T i ≤ M i)
    (hd : (b - M (next i)) + (h.val+k) = M i)
    (paint : P i (tailTicketEvaluation hw h)=g)
    (y : ListOf r b) (z : ListOf r c) (u : Fin k)
    (hp : let C := catalogTicketChart194 R next i h k hs hw hd
      (pivotLeft (labels y C.succ) C.es).det ≠ 0) :
    let C := catalogTicketChart194 R next i h k hs hw hd
    box (axis g) (C.eval (Matrix.of y) u) (z (lab R i (tailTicketEvaluation hw h))) ∈
      sameRaw R next (withSplitAddress R W T P) y z := by
  let C := catalogTicketChart194 R next i h k hs hw hd
  let v := tailTicketEvaluation hw h
  let D := withSplitAddress R W T P
  let E := C.es.symm
  have hQ : QuotientSplit (labels y C.succ) (rawKernelFrame (labels y C.succ) C.es) := by
    have hh : (pivotBlock E (labels y C.succ)).det ≠ 0 := hp
    exact literalHeadQuotient_split E (labels y C.succ) hh
  obtain ⟨ho,hf,hu⟩ := cyclic_pair_alignment R next i v
  have hi : D.tail (lab R i v) = some (h.val+1) :=
    literal_tail_ticket_eval R W T P i hw h
  have cover l n V
      (hl : D.atTail (lab R i v) (C.owner l) = .tail n V) (hn : n < h.val+1) :
      ∃ p, C.earlier p = l := by
    obtain ⟨p,hp⟩ := literal_tail_ticket_earlier R W T P i hw h l n V hl hn
    exact ⟨p,Fin.ext hp.symm⟩
  have test (l : Fin C.n) :
      isCore (D.atTail (lab R i v) (C.owner l)) = true ↔ l.val < W i := by
    have hh := literal_tail_ticket_core_mask R W T P i hw h l
    change isCore (D.atTail (lab R i v) (C.owner l)) = decide (l.val<W i) at hh
    rw [hh,decide_eq_true_eq]
  let Ecore : Fin C.t ≃ {l : Fin C.n // isCore (D.atTail (lab R i v) (C.owner l)) = true} :=
    { toFun := fun l => ⟨C.core l,(test _).2 l.isLt⟩
      invFun := fun l => ⟨l.val.val,(test _).1 l.property⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
  have hiPaint : D.ink (lab R i v) = axis g := by
    change (withSplitAddress R W T P).ink (R ⟨i,v⟩) = axis g
    rw [split_paint_at,paint]
  change box (axis g) (C.eval (Matrix.of y) u) (z (lab R i v)) ∈ sameRaw R next D y z
  rw [←hiPaint]
  exact C.literal_core_row R next D y z i v (h.val+1) ho hf hu rfl hQ hi cover Ecore (fun _ => rfl) u

def ticketSuccessorGate194 {k : ℕ} (C : TicketChart r b k) :
    MvPolynomial (RawVar r b) ℂ :=
  (pivotLeft (Matrix.of (fun (i : Fin C.s) (j : Fin b) => X (C.succ i,j))) C.es).det

theorem ticketSuccessorGate_eval194 {k : ℕ} (C : TicketChart r b k)
    (x : RawVar r b → ℂ) :
    eval x (ticketSuccessorGate194 C) = (pivotLeft (labels (middleRaw x) C.succ) C.es).det := by
  rw [ticketSuccessorGate194,RingHom.map_det]
  congr 1
  ext i j
  exact eval_X (C.succ i,C.es.symm (.inl j))

theorem ticketSuccessorGate_ne194 {k : ℕ} (C : TicketChart r b k)
    (hinj : Function.Injective C.succ) : ticketSuccessorGate194 C ≠ 0 := by
  exact markedPivot_nonzero (⟨C.succ,hinj⟩ : Fin C.s ↪ Fin r)
    (inPart C.es.symm)

#print axioms catalogTicket_origin194
#print axioms ticketSuccessorGate_ne194
end
end RectangularH3.SmallWide.Paired186
