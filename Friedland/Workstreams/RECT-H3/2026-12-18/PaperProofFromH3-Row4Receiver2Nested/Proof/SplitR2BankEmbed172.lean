import SplitR2EmbedData172
import SplitR2Banks172

namespace RectangularH3.SmallWide.Split169

theorem r2_bank_sizes (j : Fin 12) :
    let X := r2EmbeddingData j
    X.units.length = (r2DonorUnitBank j).size ∧
    X.survivors.length = (r2DonorSurvivorBank j).size ∧
    X.outside.length = (r2ExternalBank j).size ∧
    X.reserved.length = (r2ReservedBank j).size := by
  fin_cases j <;> decide +kernel

abbrev R2ActualBank (j : Fin 12) :=
  let X := r2EmbeddingData j
  (Fin X.units.length ⊕ Fin X.survivors.length) ⊕
    (Fin X.outside.length ⊕ Fin X.reserved.length)

def r2ActualBankTransport (j : Fin 12) : R2ActualBank j ≃ R2NestedBank j :=
  let h := r2_bank_sizes j
  Equiv.sumCongr (Equiv.sumCongr (finCongr h.1) (finCongr h.2.1))
    (Equiv.sumCongr (finCongr h.2.2.1) (finCongr h.2.2.2))

noncomputable def r2ActualBankEquiv (j : Fin 12) : R2ActualBank j ≃ Fin 27 :=
  (r2ActualBankTransport j).trans (r2NestedBankEquiv j)

#print axioms r2ActualBankEquiv
end RectangularH3.SmallWide.Split169
