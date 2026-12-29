import Map871
import CircularBridge
namespace RectangularH3.Upper.Ridge.Fine

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 160000
set_option exponentiation.threshold 32000000
theorem line8_94 : ∀x∈Mini.Pool.left 8 94,x∈Mini.Pool.keep 8 94 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,48,186)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact .inl (by decide +kernel)
theorem line8_95 : ∀x∈Mini.Pool.left 8 95,x∈Mini.Pool.keep 8 95 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,49,191)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact .inl (by decide +kernel)
theorem line8_96 : ∀x∈Mini.Pool.left 8 96,x∈Mini.Pool.keep 8 96 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,50,199),(48,50,196)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
theorem line8_99 : ∀x∈Mini.Pool.left 8 99,x∈Mini.Pool.keep 8 99 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,53,210)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact .inl (by decide +kernel)
theorem pack8 (l:ℕ) (lp:94≤l) (lt:l<107) : ∀x∈Mini.Pool.left 8 l,x∈Mini.Pool.keep 8 l ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  by_cases e94:l=94
  · rw [e94]
    exact line8_94
  by_cases e95:l=95
  · rw [e95]
    exact line8_95
  by_cases e96:l=96
  · rw [e96]
    exact line8_96
  by_cases e97:l=97
  · rw [e97]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e98:l=98
  · rw [e98]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e99:l=99
  · rw [e99]
    exact line8_99
  by_cases e100:l=100
  · rw [e100]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e101:l=101
  · rw [e101]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e102:l=102
  · rw [e102]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e103:l=103
  · rw [e103]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e104:l=104
  · rw [e104]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e105:l=105
  · rw [e105]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e106:l=106
  · rw [e106]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  omega
#print axioms pack8
end RectangularH3.Upper.Ridge.Fine
