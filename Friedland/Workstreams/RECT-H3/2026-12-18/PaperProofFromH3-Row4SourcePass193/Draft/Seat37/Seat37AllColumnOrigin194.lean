import Seat37Polynomial194
import Seat37Physical194
import PairedUnitOrigin186
import PairedMiddleGate186

namespace RectangularH3.SmallWide.Split188.Seat37
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153
open RectangularH3.SmallWide.Paired186
noncomputable section

def tailBand16 : TailBand 71 mass next coreWidth tailWidth :=
  ⟨16,14,by decide +kernel,by decide +kernel,by decide +kernel⟩
def tailBand15 : TailBand 71 mass next coreWidth tailWidth :=
  ⟨15,14,by decide +kernel,by decide +kernel,by decide +kernel⟩

def tailInd16 : Fin (tailWidth tailBand16.owner) := ⟨13,by decide +kernel⟩
def tailInd15 : Fin (tailWidth tailBand15.owner) := ⟨12,by decide +kernel⟩

theorem orderedRoster (g : Fin 17) :
    StrictMono (fun j : Fin (mass g) => (roster ⟨g,j⟩).val) := by
  intro i j hij
  change start g + i.val < start g + j.val
  exact Nat.add_lt_add_left hij _

/-- Exact chart origin of the 26 archive pure columns. These are not
synthetic free columns: repeated labels occur only for the earlier
tail directions with the verified original tail paint. -/
theorem pureOrigins (i : Fin 26) :
    UnitOrigin (b := 71) (next := next) (W := coreWidth) (T := tailWidth)
      roster ink 1 (pure i) (pureThird i) := by
  fin_cases i
  · exact .ordinary 1 721
  · exact .earlierRow 1 tailBand16 tailInd16 ⟨0,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand16 tailInd16 ⟨1,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand16 tailInd16 ⟨2,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand16 tailInd16 ⟨3,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand16 tailInd16 ⟨4,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand16 tailInd16 ⟨5,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand16 tailInd16 ⟨6,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand16 tailInd16 ⟨11,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .ordinary 1 677
  · exact .earlierRow 1 tailBand15 tailInd15 ⟨6,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand15 tailInd15 ⟨7,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand15 tailInd15 ⟨8,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand15 tailInd15 ⟨9,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand15 tailInd15 ⟨10,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .earlierRow 1 tailBand15 tailInd15 ⟨11,by decide +kernel⟩
      (by decide +kernel) (by decide +kernel)
  · exact .ordinary 1 548
  · exact .ordinary 1 549
  · exact .ordinary 1 550
  · exact .ordinary 1 551
  · exact .ordinary 1 552
  · exact .ordinary 1 553
  · exact .ordinary 1 554
  · exact .ordinary 1 555
  · exact .ordinary 1 556
  · exact .ordinary 1 557

def originalMiddle (y : ListOf 722 71) (i : Fin 29) : Coords 71 :=
  match order i with
  | .inl v => y (pure v)
  | .inr (.inl u) => ticket16.eval (Matrix.of y) u
  | .inr (.inr u) => ticket15.eval (Matrix.of y) u

def originalThird (i : Fin 29) : Fin 722 :=
  match order i with
  | .inl v => pureThird v
  | .inr (.inl _) => lab roster 16 v16
  | .inr (.inr _) => lab roster 15 v15

theorem original_middle_readback (p : V → ℂ) (i : Fin 29) :
    vecMul (originalMiddle (middleVal p) i)
      (rawKernelFrame (labels (middleVal p) Seat36.receiver) Seat36.er) =
      ((polySeatᵀ).map (eval p)).col i := by
  rw [Matrix.transpose_map, eval_polySeat]
  unfold twoTicketSeat
  funext j
  change (∑ l, originalMiddle (middleVal p) i l *
    rawKernelFrame (labels (middleVal p) Seat36.receiver) Seat36.er l j) =
      ∑ l, ((Matrix.fromRows ((Matrix.of (middleVal p)).submatrix pure id)
        (Matrix.fromRows (ticket16.eval (Matrix.of (middleVal p)))
                         (ticket15.eval (Matrix.of (middleVal p))))).submatrix order id) i l *
        rawKernelFrame (labels (middleVal p) Seat36.receiver) Seat36.er l j
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  simp only [originalMiddle, Matrix.submatrix_apply, id_eq]
  rcases order i with u | (u | u) <;> rfl

/-- All 29 columns of the literal seat, including both masked blocks,
have the physical origin used by the paired receipt connector. The
middle chart hypotheses are the same generic open guards used for
ordinary receipts. -/
theorem all_original_columns (y : ListOf 722 71) (z : ListOf 722 128)
    (H : ∀ g, Matrix (Fin 71) (Fin (71 - mass g)) ℂ)
    (hH : ∀ g, QuotientSplit (labels y (lab roster g)) (H g))
    (hP : ∀ g (j : Fin (71 - mass (next g)) ↪ Fin (mass g)),
      ((labels y (lab roster g) * H (next g)).submatrix j id).det ≠ 0)
    (h16 : (pivotLeft (labels y ticket16.succ) ticket16.es).det ≠ 0)
    (h15 : (pivotLeft (labels y ticket15.succ) ticket15.es).det ≠ 0)
    (i : Fin 29) :
    box (axis (1 : Fin 17)) (originalMiddle y i) (z (originalThird i)) ∈
      sameRaw roster next addr y z := by
  unfold originalMiddle originalThird
  rcases order i with u | (u | u)
  · exact unit_origin_of_chart roster ink orderedRoster y z H hH hP _ _ _ (pureOrigins u)
  · exact physical16 y z h16 u
  · exact physical15 y z h15 u

#print axioms pureOrigins
#print axioms original_middle_readback
#print axioms all_original_columns
end
end RectangularH3.SmallWide.Split188.Seat37
