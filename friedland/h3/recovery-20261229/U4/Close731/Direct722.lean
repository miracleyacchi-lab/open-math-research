import Eight721
namespace RectangularH3.Upper.Ridge.Eight
open Move Link Backwards107 Backwards107.YearEnd CrossRange Outside
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 140000

def lastSeven : List (ℕ×ℕ×ℕ) :=
  [(48,49,226),(48,49,225),(48,50,228),(48,51,236),(48,51,235),(49,49,230),(51,51,251)]

theorem audit722 : pending.filter (fun x=> !decide (Batch.test x.1 x.2.1 x.2.2))=lastSeven ∧
    lastSeven.length=7 ∧ lastSeven.Nodup := by decide +kernel

theorem direct722 {a b c : ℕ} (ha:48≤a) (ab:a≤b) (u:(a,b,c)∈pending) :
    GridSpan a b c (expected a b c) ∨ (a,b,c)∈lastSeven := by
  by_cases h:Batch.test a b c
  · exact .inl (Batch.hits (by omega) ab h)
  right;rw [←audit722.1]
  exact List.mem_filter.mpr ⟨u,by simp [h]⟩

#print axioms direct722
end RectangularH3.Upper.Ridge.Eight
