import CommonLift

/-! The actual pole matrix has a geometric progression along every
cross-group input path. The same calculation includes a label residue,
whose product with the denominator is identically zero. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments ActualSupportRank RationalPoleProjection
  PolynomialRightChart RegularRightChart ProjectedOwners OrderedPathWitness
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 6800
variable {d a g e : ℕ}
local notation "S" => OrderedPathWitness.balanced d a g

theorem power_step {N : Type} (x : N → ℂ) (α : N → (Fin a ⊕ Fin g) → ℂ)
    (n : N) (i : Fin a) (j : Fin d) :
    columns S e x α n (longIn d i j.succ) =
    x n ^ 3 * columns S e x α n (longIn d i j.castSucc) := by
  change α n (.inl i) * (x n)⁻¹ * (x n)^(3*(j.val+1)+1) =
    x n^3 * (α n (.inl i) * (x n)⁻¹ * (x n)^(3*j.val+1))
  rw [show 3*(j.val+1)+1 = 3*j.val+1+3 by omega,pow_add]
  ring

theorem pole_step {N : Type} [Fintype N] [DecidableEq N]
    (x : N → ℂ) (α : N → (Fin a ⊕ Fin g) → ℂ)
    (P : Matrix (Output S) N ℂ) (w₀ v : ℂ) (k : N → ℂ)
    (hk : ∀ n,k n*(x n-w₀)=v)
    (h₀:P * columns S e x α=0)
    (h₁:P * diagonal x * columns S e x α=0)
    (h₂:∀ o : Fin g,∀ i : Fin a,∀ j : Fin (d+1),∀ b : Fin (d+1),
      (P * diagonal (fun n => (x n)^2) * columns S e x α) (shortOut d o b) (longIn d i j)=0)
    (o : Fin g) (i : Fin a) (b : Fin (d+1)) (j : Fin d) :
    (P * diagonal k * columns S e x α) (shortOut d o b) (longIn d i j.succ) =
    w₀^3 * (P * diagonal k * columns S e x α) (shortOut d o b)
      (longIn d i j.castSucc) := by
  let u:Output S := shortOut d o b
  let w:Input S := longIn d i j.castSucc
  let A:=columns S e x α
  have hh : (P * diagonal k * A) u (longIn d i j.succ) =
      w₀^3 * (P * diagonal k * A) u w +
      v * ((P * diagonal (fun n => (x n)^2) * A) u w +
      w₀ * (P * diagonal x * A) u w + w₀^2 * (P * A) u w) := by
    simp only [Matrix.mul_apply (N:=A),Matrix.mul_diagonal,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have ha:A n (longIn d i j.succ)=x n ^ 3*A n w:= power_step x α n i j
    rw [ha,← hk n]
    ring
  have h₂':(P * diagonal (fun n => (x n)^2) * A) u w=0:=h₂ o i j.castSucc b
  rw [h₂',show P * A=0 from h₀,show P * diagonal x * A=0 from h₁] at hh
  simpa only [Matrix.zero_apply,mul_zero,add_zero] using hh

theorem moving (L:Matrix (Output S) (Input S) ℂ) (w₀:ℂ)
    (step:∀ o i b (j:Fin d), L (shortOut d o b) (longIn d i j.succ) =
     w₀^3 * L (shortOut d o b) (longIn d i j.castSucc))
    (o : Fin g) (i : Fin a) (b j : Fin (d+1)) :
    L (shortOut d o b) (longIn d i j) =
      w₀^(3*j.val) * L (shortOut d o b) (longIn d i 0) := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [step,ih,Fin.val_succ,Fin.val_castSucc,mul_add,mul_one,pow_add]
    ring
#print axioms pole_step
#print axioms moving
end
end ResearchVerification.Friedland.RectH2.CommonFloor
