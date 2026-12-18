import SplitR2Reindex172

namespace RectangularH3.SmallWide.Split169

def r2DonorUnitBank (s : Fin 12) : Array (Fin 27) :=
  (#[#[13],#[14,13],#[14,15,13],#[14,15,16,13],#[14,15,16,17,13],#[14,15,16,17,18,13],#[19],#[20,19],#[20,21,19],#[21,22,23,20],#[21,22,23,24,20],#[11,12,13,14,15,16,10]] : Array (Array (Fin 27)))[s.val]!

def r2DonorSurvivorBank (s : Fin 12) : Array (Fin 27) :=
  (#[#[14,15,16,17,18,19,20,21,22,23,24,25,26],#[15,16,17,18,19,20,21,22,23,24,25,26],#[16,17,18,19,20,21,22,23,24,25,26],#[17,18,19,20,21,22,23,24,25,26],#[18,19,20,21,22,23,24,25,26],#[19,20,21,22,23,24,25,26],#[20,21,22,23,24,25,26],#[21,22,23,24,25,26],#[22,23,24,25,26],#[24,25,26],#[25,26],#[17,18]] : Array (Array (Fin 27)))[s.val]!

def r2ExternalBank (s : Fin 12) : Array (Fin 27) :=
  (#[#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[0,1,2,3,4,5],#[0,1,2,3,4,5],#[0,1,2,3,4,5],#[0,1,2,3,4,5,6],#[0,1,2,3,4,5,6],#[0,1,2,3,4,5,6,7,8,9,19,20,21,22,23,24,25,26]] : Array (Array (Fin 27)))[s.val]!

def r2ReservedBank (s : Fin 12) : Array (Fin 27) :=
  (#[#[],#[],#[],#[],#[],#[],#[6,7,8,9,10,11,12,13,14,15,16,17,18],#[6,7,8,9,10,11,12,13,14,15,16,17,18],#[6,7,8,9,10,11,12,13,14,15,16,17,18],#[7,8,9,10,11,12,13,14,15,16,17,18,19],#[7,8,9,10,11,12,13,14,15,16,17,18,19],#[]] : Array (Array (Fin 27)))[s.val]!


abbrev R2NestedBank (s : Fin 12) :=
  (Fin (r2DonorUnitBank s).size ⊕ Fin (r2DonorSurvivorBank s).size) ⊕
    (Fin (r2ExternalBank s).size ⊕ Fin (r2ReservedBank s).size)

def r2BankToReceipt (s : Fin 12) : R2NestedBank s → Fin 27 :=
  Sum.elim (Sum.elim (fun i => (r2DonorUnitBank s)[i.val])
                    (fun i => (r2DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r2ExternalBank s)[i.val])
                    (fun i => (r2ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r2BankBijective (s : Fin 12) : Function.Bijective (r2BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r2NestedBankEquiv (s : Fin 12) : R2NestedBank s ≃ Fin 27 :=
  Equiv.ofBijective (r2BankToReceipt s) (r2BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r2BankThird (s : Fin 12) (j : R2NestedBank s) : Fin 593 :=
  r2NestedThird s (r2BankToReceipt s j)

def r2BankMiddle (s : Fin 12) (j : R2NestedBank s) : Option ℕ :=
  r2ReceiptMiddleLiteral s (r2BankToReceipt s j)

#print axioms r2BankBijective
#print axioms r2NestedBankEquiv
end RectangularH3.SmallWide.Split169
