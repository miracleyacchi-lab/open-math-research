import Grid274
namespace RectangularH3.Upper.Ridge.Fine
open Outside.Batch
set_option Elab.async false
set_option maxHeartbeats 14500000
set_option maxRecDepth 140000
theorem flex49_53_186 : GridSpan 49 53 186 (expected 49 53 186) := by
  have h : Flexible 49 53 186 1689 9 15 156 100 8 30 40 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex49_53_186
theorem flex48_55_191 : GridSpan 48 55 191 (expected 48 55 191) := by
  have h : Flexible 48 55 191 1727 9 8 175 101 4 26 38 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex48_55_191
theorem flex51_52_193 : GridSpan 51 52 193 (expected 51 52 193) := by
  have h : Flexible 51 52 193 1741 9 4 185 101 2 24 37 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex51_52_193
theorem flex48_56_196 : GridSpan 48 56 196 (expected 48 56 196) := by
  have h : Flexible 48 56 196 1768 9 4 188 102 2 23 37 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex48_56_196
theorem flex50_54_196 : GridSpan 50 54 196 (expected 50 54 196) := by
  have h : Flexible 50 54 196 1776 9 12 172 102 6 27 39 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex50_54_196
theorem flex51_53_197 : GridSpan 51 53 197 (expected 51 53 197) := by
  have h : Flexible 51 53 197 1781 9 8 181 102 4 25 38 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex51_53_197
theorem flex48_58_202 : GridSpan 48 58 202 (expected 48 58 202) := by
  have h : Flexible 48 58 202 1838 9 20 162 104 10 30 41 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex48_58_202
theorem flex49_57_203 : GridSpan 49 57 203 (expected 49 57 203) := by
  have h : Flexible 49 57 203 1847 9 20 163 104 10 30 41 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex49_57_203
theorem flex51_55_205 : GridSpan 51 55 205 (expected 51 55 205) := by
  have h : Flexible 51 55 205 1861 9 16 173 104 8 28 40 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex51_55_205
theorem flex48_59_207 : GridSpan 48 59 207 (expected 48 59 207) := by
  have h : Flexible 48 59 207 1879 9 16 175 105 8 28 40 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex48_59_207
theorem flex56_61_226 : GridSpan 56 61 226 (expected 56 61 226) := by
  have h : Flexible 56 61 226 2264 10 4 218 115 2 35 46 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex56_61_226
theorem flex56_62_230 : GridSpan 56 62 230 (expected 56 62 230) := by
  have h : Flexible 56 62 230 2308 10 8 214 116 4 36 47 := by
    constructor <;> decide +kernel
  exact gridFlex h
#print axioms flex56_62_230
def hits901 : List (ℕ×ℕ×ℕ) := [(49,53,186),(48,55,191),(51,52,193),(48,56,196),(50,54,196),(51,53,197),(48,58,202),(49,57,203),(51,55,205),(48,59,207),(56,61,226),(56,62,230)]
theorem all901 : ∀ x∈hits901,GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  simp only [hits901,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact flex49_53_186
  · exact flex48_55_191
  · exact flex51_52_193
  · exact flex48_56_196
  · exact flex50_54_196
  · exact flex51_53_197
  · exact flex48_58_202
  · exact flex49_57_203
  · exact flex51_55_205
  · exact flex48_59_207
  · exact flex56_61_226
  · exact flex56_62_230
#print axioms all901
end RectangularH3.Upper.Ridge.Fine
