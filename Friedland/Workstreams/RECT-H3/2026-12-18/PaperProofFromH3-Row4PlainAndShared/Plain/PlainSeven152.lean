import PlainPilot151
import Plain21x71x95Module152
import Plain21x73x97Module152
import Plain21x75x99Module152
import Plain24x74x101Module152
import Plain24x75x102Module152
import Plain24x76x103Module152

/-! Complete strict-and-kernel endpoint for the seven archived plain residuals. -/
namespace RectangularH3.SmallWide
open RectangularH3.EarlyTransport46
def plainResiduals152 : List (ℕ × ℕ × ℕ) := [(19,65,87), (21,71,95), (21,73,97), (21,75,99), (24,74,101), (24,75,102), (24,76,103)]

theorem grid_of_plain_residual152 {a b c : ℕ} (h : (a,b,c) ∈ plainResiduals152) :
    GridSpan a b c (expected a b c) := by
  simp only [plainResiduals152,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h
  · cases h
    exact PlainPilot151.grid_plain_19_65_87
  · cases h
    exact Case21_71_95.grid
  · cases h
    exact Case21_73_97.grid
  · cases h
    exact Case21_75_99.grid
  · cases h
    exact Case24_74_101.grid
  · cases h
    exact Case24_75_102.grid
  · cases h
    exact Case24_76_103.grid

#print axioms grid_of_plain_residual152
end RectangularH3.SmallWide
