import EarlyThirdRankWindow100

/-! Exact rounded rank surplus and its balanced per-receiver contribution.
All inequalities are integral, with the original critical-rank ceiling. -/
namespace RectangularH3.EarlyTransport46
open scoped Nat

def thirdRankSurplus100 (a b : ℕ) : ℕ :=
  expected a b (a+b+1) * (2*a+2*b-1) - a*b*(a+b+1)

theorem third_rank_surplus100 {a b : ℕ} (ha : 25≤a) (hb : 6*a≤b) :
    let R := expected a b (a+b+1)
    let D := 2*a+2*b-1
    let σ := thirdRankSurplus100 a b
    σ < D ∧ ((σ : ℕ) : ℤ) = (R:ℤ)*D-(a:ℤ)*b*(a+b+1) := by
  let R := expected a b (a+b+1)
  let D := 2*a+2*b-1
  let N := a*b*(a+b+1)
  have hD : 0 < D := by dsimp [D]; omega
  have hn : 0 < N := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hden : a+b+(a+b+1)-2=D := by dsimp [D]; omega
  have hR : R = N ⌈/⌉ D := by simp only [R,expected,hden,N]
  have hN : N ≤ D*R := by
    exact (ceilDiv_le_iff_le_mul hD).mp hR.ge
  have hpos : 0<R := by
    by_contra! h
    have hzero : R=0 := by omega
    simp [hzero, Nat.not_le_of_lt hn] at hN
  have ht : D*(R-1)<N := by
    by_contra! h
    have hh := (ceilDiv_le_iff_le_mul hD).mpr h
    omega
  have hdec : D*(R-1)+D=D*R := by
    rw [←Nat.mul_succ]
    congr 1
    omega
  have hm : N ≤ R*D := by rwa [mul_comm]
  change R*D-N < D ∧ (((R*D-N : ℕ) : ℤ)) = _
  constructor
  · rw [mul_comm R]
    omega
  · rw [Nat.cast_sub hm,Nat.cast_mul]
    dsimp [N]

/-- Difference of two successive floor-prefix allocations, allowing any
prefix numerator x. This supersedes an independent bound per class. -/
theorem third_balanced_slack_le100 {a σ x : ℕ} (ha : 0<a) :
    a*((x+σ)/a-x/a) ≤ σ+a := by
  have h0 := Nat.mod_add_div x a
  have h1 := Nat.mod_add_div (x+σ) a
  have hrem := Nat.mod_lt x ha
  rw [Nat.mul_sub]
  omega

theorem third_slack_pointwise100 {a m σ δ : ℕ} {X : ℤ}
    (ha : 25≤a) (hm : 3*a≤m) (hσ : σ < 2*a+4*m+1)
    (hδ : a*δ≤σ+a) (hlo : (m:ℤ)≤4*X) (hhi : X≤2*(m:ℤ)+3) :
    (m:ℤ) ≤ 4*(X+δ) ∧ 2*(X+δ) ≤ 5*(m:ℤ) := by
  have hp : 25*m ≤ a*m := Nat.mul_le_mul_right m ha
  have hq : 12*a+8*m ≤ a*m := by omega
  have hr : 2*(a*δ) ≤ 6*a+8*m := by omega
  have hs : a*(2*δ+6) ≤ a*m := by nlinarith only [hq,hr]
  have ht := Nat.le_of_mul_le_mul_left hs (show 0<a by omega)
  omega

theorem third_slack_actual100 {a b m x : ℕ} {X : ℤ}
    (ha : 25≤a) (hb : 6*a≤b) (hm : 3*a≤m) (hwidth : b≤2*m+1)
    (hlo : (m:ℤ)≤4*X) (hhi : X≤2*(m:ℤ)+3) :
    let σ := thirdRankSurplus100 a b
    let δ := (x+σ)/a-x/a
    (m:ℤ) ≤ 4*(X+δ) ∧ 2*(X+δ) ≤ 5*(m:ℤ) := by
  let σ := thirdRankSurplus100 a b
  have hσ : σ<2*a+4*m+1 := by
    have h := (third_rank_surplus100 ha hb).1
    change σ<2*a+2*b-1 at h
    omega
  exact third_slack_pointwise100 ha hm hσ
    (third_balanced_slack_le100 (by omega : 0<a)) hlo hhi

#print axioms third_rank_surplus100
#print axioms third_balanced_slack_le100
#print axioms third_slack_pointwise100
#print axioms third_slack_actual100
end RectangularH3.EarlyTransport46
