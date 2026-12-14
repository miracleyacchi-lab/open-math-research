import ChainCore
/-! The projection on a path block before any change of basis. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Finset
noncomputable section
def pathImage (X : ℕ → ℕ → ℂ) (i j : ℕ) :=
  X i j + if j=0 then 0 else X (i+1) (j-1)
def projectAt (d : ℕ) (Y : ℕ → ℕ → ℂ) :=
  ∑ i ∈ range (d+1), (-1:ℂ)^i * Y i (d-i)

theorem project_at_congr {d : ℕ} {Y Z : ℕ → ℕ → ℂ}
    (h : ∀ i j, i+j=d → Y i j=Z i j) :
    projectAt d Y=projectAt d Z := by
  apply sum_congr rfl
  intro i hi
  rw [h i (d-i) (by have := mem_range.mp hi; omega)]

theorem project_at_path (d : ℕ) (X : ℕ → ℕ → ℂ) :
    projectAt d (pathImage X)=X 0 d := by
  let f (i : ℕ) := if i≤d then (-1:ℂ)^i * X i (d-i) else 0
  calc
    projectAt d (pathImage X) = ∑ i ∈ range (d+1), (f i - f (i+1)) := by
      apply sum_congr rfl
      intro i hi
      have hi' : i≤d := by have := mem_range.mp hi; omega
      simp only [pathImage, f, if_pos hi']
      by_cases he : i=d
      · subst i; simp
      rw [if_neg (show d-i≠0 by omega), if_pos (show i+1≤d by omega),
          show d-i-1=d-(i+1) by omega, pow_succ]
      ring
    _ = X 0 d := by
      rw [sum_range_sub']
      simp [f]

def endpointRepair (t : ℕ) (C V : ℕ → ℂ) (v : ℂ) (i j : ℕ) :=
  ((-1:ℂ)^(i+t)*C i) * v * V j

theorem project_endpoint (t d : ℕ) (C V : ℕ → ℂ) (x : ℂ) :
    projectAt d (endpointRepair t C V ((-1:ℂ)^t*x))=anti d C V * x := by
  unfold projectAt anti
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  have h (j : ℕ) : (-1:ℂ)^j * (-1:ℂ)^j=1 := by
    rw [← mul_pow]; simp
  unfold endpointRepair
  rw [pow_add]
  calc
    _ = ((-1:ℂ)^i*(-1:ℂ)^i)*((-1:ℂ)^t*(-1:ℂ)^t)*(C i * V (d-i) * x) := by ring
    _ = _ := by rw [h,h];ring

theorem anti_swap (d : ℕ) (C V : ℕ → ℂ) : anti d C V=anti d V C := by
  unfold anti
  rw [← sum_range_reflect (fun i => C i * V (d-i)) (d+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show d+1-1-i=d-i by omega,show d-(d-i)=i by omega,mul_comm]
#print axioms project_at_path
#print axioms project_endpoint
#print axioms anti_swap
end
end ResearchVerification.Friedland.RectH2.Chain
