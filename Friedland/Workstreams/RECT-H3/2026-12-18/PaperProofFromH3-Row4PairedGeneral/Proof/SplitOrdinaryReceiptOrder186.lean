import SplitOrdinaryFrozenBank186

namespace RectangularH3.SmallWide.Split186
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
noncomputable section

private def boundedReceiptOrder (q : List ℕ) (n : ℕ)
    (hNodup : q.Nodup) (hRange : q.all (fun j => j<n)=true) :
    Fin q.length ↪ Fin n where
  toFun j := ⟨q[j.val], by
    have hm : q[j.val] ∈ q := List.getElem_mem j.isLt
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hRange _ hm⟩
  inj' := fun i j he => Fin.ext ((List.getElem_inj hNodup).mp (congrArg Fin.val he))

/-- Checked order of the bank columns read in the original receipt's
numbering. Domain order is the canonical bank order, target is receipt order. -/
def receiptOrderEquiv (q : List ℕ) {n : ℕ}
    (hSize : q.length=n) (hNodup : q.Nodup) (hRange : q.all (fun j => j<n)=true) :
    Fin n ≃ Fin n := by
  let F := boundedReceiptOrder q n hNodup hRange
  have hBij : Function.Bijective F :=
    (Fintype.bijective_iff_injective_and_card F).2 ⟨F.injective, by simpa using hSize⟩
  exact (finCongr hSize.symm).trans (Equiv.ofBijective F hBij)

theorem receiptOrder_val (q : List ℕ) {n : ℕ}
    (hSize : q.length=n) (hNodup : q.Nodup) (hRange : q.all (fun j => j<n)=true)
    (j : Fin n) :
    (receiptOrderEquiv q hSize hNodup hRange j).val =
      q[j.val]'(by rw [hSize]; exact j.isLt) := rfl

/-- Exact ordinary receipt (16,71,131;689), receiver 1, seat 36.
Unlike the first format this has free donor count 16 and a width-44
successor. Eight rows use marks in this successor's head. -/
def ordinarySampleBank : BankSpec :=
  ⟨602,645,43,27,[41, 34, 35, 36, 37, 38, 39, 40],[14, 15],[498, 499, 500, 501, 502, 503, 504, 505, 506, 507],[41, 28, 29, 30, 31, 32, 33, 40]⟩

def ordinarySampleReceipt : List ℕ := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

theorem ordinary_sample_bank_ok : BankOK 689 71 43 44 43 16 ordinarySampleBank := by
  constructor <;> decide +kernel

def ordinarySampleOrder : BankIndex ordinarySampleBank ≃ Fin 28 :=
  (bankEquiv ordinary_sample_bank_ok).trans
    (receiptOrderEquiv ordinarySampleReceipt (by decide +kernel) (by decide +kernel)
      (by decide +kernel))

theorem ordinary_sample_local
    (S : Fin 44 ⊕ Fin 27 ≃ Fin 71) (D : Fin 43 ⊕ Fin 28 ≃ Fin 71)
    (E : Fin 27 ⊕ Fin 16 ≃ Fin 43)
    (hSD : ∀ j k, outPart S j ≠ outPart D k) :
    ∃ p : RawVar 689 71→ℂ,
      (bankMatrix ordinary_sample_bank_ok S D E ordinarySampleOrder).map (eval p)=1 :=
  bank_matrix_local ordinary_sample_bank_ok S D E ordinarySampleOrder hSD

#print axioms receiptOrder_val
#print axioms ordinary_sample_local
end
end RectangularH3.SmallWide.Split186
