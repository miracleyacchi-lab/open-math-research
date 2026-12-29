import Gate873
namespace RectangularH3.Upper.Ridge.Fine
open Outside.Batch
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 129000
theorem settled48_48_186 : GridSpan 48 48 186 (expected 48 48 186) := by
  have ok:Needs 48 48 186 1531 8 43 100 94 21 30 39:=by
    constructor <;> decide +kernel
  exact grid ok
#print axioms settled48_48_186
theorem settled52_54_206 : GridSpan 52 54 206 (expected 52 54 206) := by
  have ok:Needs 52 54 206 1866 9 12 182 104 6 26 39:=by
    constructor <;> decide +kernel
  exact grid ok
#print axioms settled52_54_206
theorem settled52_54_204 : GridSpan 52 54 204 (expected 52 54 204) := by
  have ok:Needs 52 54 204 1860 9 24 156 104 12 32 42:=by
    constructor <;> decide +kernel
  exact grid ok
#print axioms settled52_54_204
theorem settled53_53_204 : GridSpan 53 53 204 (expected 53 53 204) := by
  have ok:Needs 53 53 204 1861 9 25 154 104 12 32 42:=by
    constructor <;> decide +kernel
  exact grid ok
#print axioms settled53_53_204
theorem settled50_57_207 : GridSpan 50 57 207 (expected 50 57 207) := by
  have ok:Needs 50 57 207 1891 9 28 151 105 14 34 43:=by
    constructor <;> decide +kernel
  exact grid ok
#print axioms settled50_57_207
theorem settled52_55_208 : GridSpan 52 55 208 (expected 52 55 208) := by
  have ok:Needs 52 55 208 1901 9 29 150 105 14 34 43:=by
    constructor <;> decide +kernel
  exact grid ok
#print axioms settled52_55_208
theorem settled48_60_210 : GridSpan 48 60 210 (expected 48 60 210) := by
  have ok:Needs 48 60 210 1914 9 24 162 106 12 31 42:=by
    constructor <;> decide +kernel
  exact grid ok
#print axioms settled48_60_210
def seven874 : List (ℕ×ℕ×ℕ) := [(48,48,186),(52,54,206),(52,54,204),(53,53,204),(50,57,207),(52,55,208),(48,60,210)]
theorem done874 : ∀ x∈seven874,GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  simp only [seven874,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact settled48_48_186
  · exact settled52_54_206
  · exact settled52_54_204
  · exact settled53_53_204
  · exact settled50_57_207
  · exact settled52_55_208
  · exact settled48_60_210
#print axioms done874
end RectangularH3.Upper.Ridge.Fine
