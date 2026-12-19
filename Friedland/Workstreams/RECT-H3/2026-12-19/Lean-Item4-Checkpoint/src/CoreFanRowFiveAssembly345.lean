import CoreFanOfficialSelectedRow313

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module
noncomputable section
private def certifiedRowFiveKeys345 : List FanKey230 :=
  [fanReceiptKeys232.get ⟨62,by decide⟩,
   fanReceiptKeys232.get ⟨63,by decide⟩,
   fanReceiptKeys232.get ⟨64,by decide⟩,
   fanReceiptKeys232.get ⟨65,by decide⟩,
   fanReceiptKeys232.get ⟨66,by decide⟩,
   fanReceiptKeys232.get ⟨67,by decide⟩,
   fanReceiptKeys232.get ⟨68,by decide⟩,
   fanReceiptKeys232.get ⟨69,by decide⟩,
   fanReceiptKeys232.get ⟨70,by decide⟩,
   fanReceiptKeys232.get ⟨71,by decide⟩,
   fanReceiptKeys232.get ⟨72,by decide⟩,
   fanReceiptKeys232.get ⟨73,by decide⟩,
   fanReceiptKeys232.get ⟨74,by decide⟩,
   fanReceiptKeys232.get ⟨75,by decide⟩]

theorem fan_row_five_cert345
    (h62 : fanRankGate234 (fanReceiptKeys232.get ⟨62,by decide⟩))
    (h63 : fanRankGate234 (fanReceiptKeys232.get ⟨63,by decide⟩))
    (h64 : fanRankGate234 (fanReceiptKeys232.get ⟨64,by decide⟩))
    (h65 : fanRankGate234 (fanReceiptKeys232.get ⟨65,by decide⟩))
    (h66 : fanRankGate234 (fanReceiptKeys232.get ⟨66,by decide⟩))
    (h67 : fanRankGate234 (fanReceiptKeys232.get ⟨67,by decide⟩))
    (h68 : fanRankGate234 (fanReceiptKeys232.get ⟨68,by decide⟩))
    (h69 : fanRankGate234 (fanReceiptKeys232.get ⟨69,by decide⟩))
    (h70 : fanRankGate234 (fanReceiptKeys232.get ⟨70,by decide⟩))
    (h71 : fanRankGate234 (fanReceiptKeys232.get ⟨71,by decide⟩))
    (h72 : fanRankGate234 (fanReceiptKeys232.get ⟨72,by decide⟩))
    (h73 : fanRankGate234 (fanReceiptKeys232.get ⟨73,by decide⟩))
    (h74 : fanRankGate234 (fanReceiptKeys232.get ⟨74,by decide⟩))
    (h75 : fanRankGate234 (fanReceiptKeys232.get ⟨75,by decide⟩))
    (k : FanKey230) (h : k ∈ fanRowKeys230 5) :
    fanRankGate234 k := by
  have hv : (fanRowKeys230 5).all (fun u => decide (u ∈ certifiedRowFiveKeys345)) = true :=
    by decide +kernel
  have hk := of_decide_eq_true (List.all_eq_true.mp hv k h)
  simp only [certifiedRowFiveKeys345, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h62
  · exact h63
  · exact h64
  · exact h65
  · exact h66
  · exact h67
  · exact h68
  · exact h69
  · exact h70
  · exact h71
  · exact h72
  · exact h73
  · exact h74
  · exact h75

theorem fan_official_ready_five_inputs345
    (h62 : fanRankGate234 (fanReceiptKeys232.get ⟨62,by decide⟩))
    (h63 : fanRankGate234 (fanReceiptKeys232.get ⟨63,by decide⟩))
    (h64 : fanRankGate234 (fanReceiptKeys232.get ⟨64,by decide⟩))
    (h65 : fanRankGate234 (fanReceiptKeys232.get ⟨65,by decide⟩))
    (h66 : fanRankGate234 (fanReceiptKeys232.get ⟨66,by decide⟩))
    (h67 : fanRankGate234 (fanReceiptKeys232.get ⟨67,by decide⟩))
    (h68 : fanRankGate234 (fanReceiptKeys232.get ⟨68,by decide⟩))
    (h69 : fanRankGate234 (fanReceiptKeys232.get ⟨69,by decide⟩))
    (h70 : fanRankGate234 (fanReceiptKeys232.get ⟨70,by decide⟩))
    (h71 : fanRankGate234 (fanReceiptKeys232.get ⟨71,by decide⟩))
    (h72 : fanRankGate234 (fanReceiptKeys232.get ⟨72,by decide⟩))
    (h73 : fanRankGate234 (fanReceiptKeys232.get ⟨73,by decide⟩))
    (h74 : fanRankGate234 (fanReceiptKeys232.get ⟨74,by decide⟩))
    (h75 : fanRankGate234 (fanReceiptKeys232.get ⟨75,by decide⟩))
    (hValid : ∀ u ∈ fanVertices230 5, ∀ h : fanDim230 5 u ≤ fanFirst230 5*u.1,
       Contact.Generic (fanValid234 (fanFirst230 5) (fanHeight230 5+2) u.1 (fanDim230 5 u) h))
    (hSeed : ∀ u ∈ fanVertices230 5, ∀ hu : fanDim230 5 u ≤ fanFirst230 5*u.1,
      Contact.Generic (fun z : CoreMarkIndex226 (fanFirst230 5*u.1-fanDim230 5 u)
          (fanFirst230 5) u.1 → ℂ =>
        Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
          (fanCanonicalPivot234 _ _ _ hu)).map (eval z)) (fanHead257 5)).mulVec))
    {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q)
    (hrow : fanChooseRow235 q b = 5) :
    Nonempty (FanReadyRecord282 (fanChooseRow235 q b) (b-(q+2)) (deficit a b c) a) :=
  fan_official_ready_selected313 5 (fan_row_five_cert345 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75)
    hValid hSeed s ha ha' hb hc he hq hh hrow

#print axioms fan_official_ready_five_inputs345
end
end RectangularH3.FortyEight.SmallWide
