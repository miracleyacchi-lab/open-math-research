from pathlib import Path
for r,n,e,k in [(16,43,13,1),(15,42,12,2)]:
    Path(f'Seat37Tail{r}Bind194.lean').write_text(f'''import Seat37ExtendedRaw194
import Seat37Tail{r}Data194
import Seat36ChartDonor{r}188

namespace RectangularH3.SmallWide.Split188.Seat37Tail{r}
open Matrix RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153
noncomputable section
abbrev C := Seat37.ticket{r}
abbrev A := (normalizedFrame C.ed (matrixOf Donor{r}.upper)).submatrix C.earlier id

set_option maxHeartbeats 5000000 in
private theorem left : ∀ i j : Fin {e},
    tailNat C Donor{r}.upper i (C.et.symm (.inl j)) = digit pivot i.val j.val := by decide +kernel
private theorem right : ∀ i : Fin {e}, ∀ j : Fin {k},
    tailNat C Donor{r}.upper i (C.et.symm (.inr j)) = digit free i.val j.val := by decide +kernel
theorem actual_pivot : pivotLeft A C.et = matrixOf pivot := by
  ext i j
  exact (tailNat_cast C Donor{r}.upper i (C.et.symm (.inl j))).symm.trans
    (congrArg (fun n : Nat => (n : Q)) (left i j))
theorem actual_free : pivotRight A C.et = matrixOf free := by
  ext i j
  exact (tailNat_cast C Donor{r}.upper i (C.et.symm (.inr j))).symm.trans
    (congrArg (fun n : Nat => (n : Q)) (right i j))
theorem actual_norm :
    pivotLeft A C.et * matrixOf upper = -pivotRight A C.et := by
  rw [actual_pivot,actual_free]
  exact normal
theorem actual_det : (pivotLeft A C.et).det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by decide⟩
  rw [actual_pivot]
  exact det_ne_of_rightInverse rightInverse

set_option maxHeartbeats 5000000 in
private theorem rowCheck : ∀ i : Fin {k}, ∀ j : Fin 71,
    ticketNat C Donor{r}.upper upper i j = digit Seat37.normalTicket{r} i.val j.val := by
  decide +kernel

theorem norm_rows : ticketNorm C Donor{r}.upper upper = matrixOf Seat37.normalTicket{r} := by
  ext i j
  exact (ticketNat_cast C Donor{r}.upper upper i j).symm.trans
    (congrArg (fun n : Nat => (n : Q)) (rowCheck i j))

#print axioms actual_norm
#print axioms actual_det
#print axioms norm_rows
end
end RectangularH3.SmallWide.Split188.Seat37Tail{r}
''')
