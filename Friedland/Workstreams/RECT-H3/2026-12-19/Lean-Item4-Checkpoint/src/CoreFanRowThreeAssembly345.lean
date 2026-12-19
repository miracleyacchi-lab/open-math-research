import CoreFanOfficialSelectedRow313

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module
noncomputable section
private def certifiedRowThreeKeys345 : List FanKey230 :=
  [fanReceiptKeys232.get ⟨34,by decide⟩,
   fanReceiptKeys232.get ⟨35,by decide⟩,
   fanReceiptKeys232.get ⟨36,by decide⟩,
   fanReceiptKeys232.get ⟨37,by decide⟩,
   fanReceiptKeys232.get ⟨38,by decide⟩,
   fanReceiptKeys232.get ⟨39,by decide⟩,
   fanReceiptKeys232.get ⟨40,by decide⟩,
   fanReceiptKeys232.get ⟨41,by decide⟩,
   fanReceiptKeys232.get ⟨42,by decide⟩,
   fanReceiptKeys232.get ⟨43,by decide⟩,
   fanReceiptKeys232.get ⟨44,by decide⟩,
   fanReceiptKeys232.get ⟨45,by decide⟩,
   fanReceiptKeys232.get ⟨46,by decide⟩,
   fanReceiptKeys232.get ⟨47,by decide⟩]

theorem fan_row_three_cert345
    (h34 : fanRankGate234 (fanReceiptKeys232.get ⟨34,by decide⟩))
    (h35 : fanRankGate234 (fanReceiptKeys232.get ⟨35,by decide⟩))
    (h36 : fanRankGate234 (fanReceiptKeys232.get ⟨36,by decide⟩))
    (h37 : fanRankGate234 (fanReceiptKeys232.get ⟨37,by decide⟩))
    (h38 : fanRankGate234 (fanReceiptKeys232.get ⟨38,by decide⟩))
    (h39 : fanRankGate234 (fanReceiptKeys232.get ⟨39,by decide⟩))
    (h40 : fanRankGate234 (fanReceiptKeys232.get ⟨40,by decide⟩))
    (h41 : fanRankGate234 (fanReceiptKeys232.get ⟨41,by decide⟩))
    (h42 : fanRankGate234 (fanReceiptKeys232.get ⟨42,by decide⟩))
    (h43 : fanRankGate234 (fanReceiptKeys232.get ⟨43,by decide⟩))
    (h44 : fanRankGate234 (fanReceiptKeys232.get ⟨44,by decide⟩))
    (h45 : fanRankGate234 (fanReceiptKeys232.get ⟨45,by decide⟩))
    (h46 : fanRankGate234 (fanReceiptKeys232.get ⟨46,by decide⟩))
    (h47 : fanRankGate234 (fanReceiptKeys232.get ⟨47,by decide⟩))
    (k : FanKey230) (h : k ∈ fanRowKeys230 3) :
    fanRankGate234 k := by
  have hv : (fanRowKeys230 3).all (fun u => decide (u ∈ certifiedRowThreeKeys345)) = true :=
    by decide +kernel
  have hk := of_decide_eq_true (List.all_eq_true.mp hv k h)
  simp only [certifiedRowThreeKeys345, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47

theorem fan_official_ready_three_inputs345
    (h34 : fanRankGate234 (fanReceiptKeys232.get ⟨34,by decide⟩))
    (h35 : fanRankGate234 (fanReceiptKeys232.get ⟨35,by decide⟩))
    (h36 : fanRankGate234 (fanReceiptKeys232.get ⟨36,by decide⟩))
    (h37 : fanRankGate234 (fanReceiptKeys232.get ⟨37,by decide⟩))
    (h38 : fanRankGate234 (fanReceiptKeys232.get ⟨38,by decide⟩))
    (h39 : fanRankGate234 (fanReceiptKeys232.get ⟨39,by decide⟩))
    (h40 : fanRankGate234 (fanReceiptKeys232.get ⟨40,by decide⟩))
    (h41 : fanRankGate234 (fanReceiptKeys232.get ⟨41,by decide⟩))
    (h42 : fanRankGate234 (fanReceiptKeys232.get ⟨42,by decide⟩))
    (h43 : fanRankGate234 (fanReceiptKeys232.get ⟨43,by decide⟩))
    (h44 : fanRankGate234 (fanReceiptKeys232.get ⟨44,by decide⟩))
    (h45 : fanRankGate234 (fanReceiptKeys232.get ⟨45,by decide⟩))
    (h46 : fanRankGate234 (fanReceiptKeys232.get ⟨46,by decide⟩))
    (h47 : fanRankGate234 (fanReceiptKeys232.get ⟨47,by decide⟩))
    (hValid : ∀ u ∈ fanVertices230 3, ∀ h : fanDim230 3 u ≤ fanFirst230 3*u.1,
       Contact.Generic (fanValid234 (fanFirst230 3) (fanHeight230 3+2) u.1 (fanDim230 3 u) h))
    (hSeed : ∀ u ∈ fanVertices230 3, ∀ hu : fanDim230 3 u ≤ fanFirst230 3*u.1,
      Contact.Generic (fun z : CoreMarkIndex226 (fanFirst230 3*u.1-fanDim230 3 u)
          (fanFirst230 3) u.1 → ℂ =>
        Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
          (fanCanonicalPivot234 _ _ _ hu)).map (eval z)) (fanHead257 3)).mulVec))
    {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q)
    (hrow : fanChooseRow235 q b = 3) :
    Nonempty (FanReadyRecord282 (fanChooseRow235 q b) (b-(q+2)) (deficit a b c) a) :=
  fan_official_ready_selected313 3 (fan_row_three_cert345 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47)
    hValid hSeed s ha ha' hb hc he hq hh hrow

#print axioms fan_official_ready_three_inputs345
end
end RectangularH3.FortyEight.SmallWide
