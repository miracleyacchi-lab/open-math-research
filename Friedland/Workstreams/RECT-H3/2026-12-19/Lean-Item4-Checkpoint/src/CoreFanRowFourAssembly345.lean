import CoreFanOfficialSelectedRow313

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module
noncomputable section
private def certifiedRowFourKeys345 : List FanKey230 :=
  [fanReceiptKeys232.get ⟨48,by decide⟩,
   fanReceiptKeys232.get ⟨49,by decide⟩,
   fanReceiptKeys232.get ⟨50,by decide⟩,
   fanReceiptKeys232.get ⟨51,by decide⟩,
   fanReceiptKeys232.get ⟨52,by decide⟩,
   fanReceiptKeys232.get ⟨53,by decide⟩,
   fanReceiptKeys232.get ⟨54,by decide⟩,
   fanReceiptKeys232.get ⟨55,by decide⟩,
   fanReceiptKeys232.get ⟨56,by decide⟩,
   fanReceiptKeys232.get ⟨57,by decide⟩,
   fanReceiptKeys232.get ⟨58,by decide⟩,
   fanReceiptKeys232.get ⟨59,by decide⟩,
   fanReceiptKeys232.get ⟨60,by decide⟩,
   fanReceiptKeys232.get ⟨61,by decide⟩]

theorem fan_row_four_cert345
    (h48 : fanRankGate234 (fanReceiptKeys232.get ⟨48,by decide⟩))
    (h49 : fanRankGate234 (fanReceiptKeys232.get ⟨49,by decide⟩))
    (h50 : fanRankGate234 (fanReceiptKeys232.get ⟨50,by decide⟩))
    (h51 : fanRankGate234 (fanReceiptKeys232.get ⟨51,by decide⟩))
    (h52 : fanRankGate234 (fanReceiptKeys232.get ⟨52,by decide⟩))
    (h53 : fanRankGate234 (fanReceiptKeys232.get ⟨53,by decide⟩))
    (h54 : fanRankGate234 (fanReceiptKeys232.get ⟨54,by decide⟩))
    (h55 : fanRankGate234 (fanReceiptKeys232.get ⟨55,by decide⟩))
    (h56 : fanRankGate234 (fanReceiptKeys232.get ⟨56,by decide⟩))
    (h57 : fanRankGate234 (fanReceiptKeys232.get ⟨57,by decide⟩))
    (h58 : fanRankGate234 (fanReceiptKeys232.get ⟨58,by decide⟩))
    (h59 : fanRankGate234 (fanReceiptKeys232.get ⟨59,by decide⟩))
    (h60 : fanRankGate234 (fanReceiptKeys232.get ⟨60,by decide⟩))
    (h61 : fanRankGate234 (fanReceiptKeys232.get ⟨61,by decide⟩))
    (k : FanKey230) (h : k ∈ fanRowKeys230 4) :
    fanRankGate234 k := by
  have hv : (fanRowKeys230 4).all (fun u => decide (u ∈ certifiedRowFourKeys345)) = true :=
    by decide +kernel
  have hk := of_decide_eq_true (List.all_eq_true.mp hv k h)
  simp only [certifiedRowFourKeys345, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h48
  · exact h49
  · exact h50
  · exact h51
  · exact h52
  · exact h53
  · exact h54
  · exact h55
  · exact h56
  · exact h57
  · exact h58
  · exact h59
  · exact h60
  · exact h61

theorem fan_official_ready_four_inputs345
    (h48 : fanRankGate234 (fanReceiptKeys232.get ⟨48,by decide⟩))
    (h49 : fanRankGate234 (fanReceiptKeys232.get ⟨49,by decide⟩))
    (h50 : fanRankGate234 (fanReceiptKeys232.get ⟨50,by decide⟩))
    (h51 : fanRankGate234 (fanReceiptKeys232.get ⟨51,by decide⟩))
    (h52 : fanRankGate234 (fanReceiptKeys232.get ⟨52,by decide⟩))
    (h53 : fanRankGate234 (fanReceiptKeys232.get ⟨53,by decide⟩))
    (h54 : fanRankGate234 (fanReceiptKeys232.get ⟨54,by decide⟩))
    (h55 : fanRankGate234 (fanReceiptKeys232.get ⟨55,by decide⟩))
    (h56 : fanRankGate234 (fanReceiptKeys232.get ⟨56,by decide⟩))
    (h57 : fanRankGate234 (fanReceiptKeys232.get ⟨57,by decide⟩))
    (h58 : fanRankGate234 (fanReceiptKeys232.get ⟨58,by decide⟩))
    (h59 : fanRankGate234 (fanReceiptKeys232.get ⟨59,by decide⟩))
    (h60 : fanRankGate234 (fanReceiptKeys232.get ⟨60,by decide⟩))
    (h61 : fanRankGate234 (fanReceiptKeys232.get ⟨61,by decide⟩))
    (hValid : ∀ u ∈ fanVertices230 4, ∀ h : fanDim230 4 u ≤ fanFirst230 4*u.1,
       Contact.Generic (fanValid234 (fanFirst230 4) (fanHeight230 4+2) u.1 (fanDim230 4 u) h))
    (hSeed : ∀ u ∈ fanVertices230 4, ∀ hu : fanDim230 4 u ≤ fanFirst230 4*u.1,
      Contact.Generic (fun z : CoreMarkIndex226 (fanFirst230 4*u.1-fanDim230 4 u)
          (fanFirst230 4) u.1 → ℂ =>
        Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
          (fanCanonicalPivot234 _ _ _ hu)).map (eval z)) (fanHead257 4)).mulVec))
    {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q)
    (hrow : fanChooseRow235 q b = 4) :
    Nonempty (FanReadyRecord282 (fanChooseRow235 q b) (b-(q+2)) (deficit a b c) a) :=
  fan_official_ready_selected313 4 (fan_row_four_cert345 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61)
    hValid hSeed s ha ha' hb hc he hq hh hrow

#print axioms fan_official_ready_four_inputs345
end
end RectangularH3.FortyEight.SmallWide
