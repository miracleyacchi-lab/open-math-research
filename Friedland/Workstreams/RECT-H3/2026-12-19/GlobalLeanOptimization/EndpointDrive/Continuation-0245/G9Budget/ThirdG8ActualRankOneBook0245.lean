import ThirdG8ActualGuardedCost0245
import Mathlib.Tactic.Linarith

namespace RectangularH3.ThirdG9
open scoped BigOperators

private theorem g8_actual_zero_rank_paid0245 (S : List Bool) :
    g8RankDP0027 S 0 = 0 := by
  induction S with
  | nil => rfl
  | cons b S ih => cases b <;> simp [g8RankDP0027,ih]

/-- At rank one the chronological ordinary book pays exactly one per
literal original label, for any selector. No availability of a
second live direction is assumed. -/
theorem g8_actual_rank_one_paid0245 (S : List Bool) :
    g8RankDP0027 S 1 = S.length := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    cases b
    · simp [g8RankDP0027,ih]
    · simp only [g8RankDP0027,ih,g8_actual_zero_rank_paid0245,List.length_cons,zero_add]
      omega

/-- Gap bookkeeping ensures that even after removing the three
original labels of the normalized bridge, the remaining radial
count strictly pays the rank-one projective dimension. The statement
leaves the actual label identities and bridge geometry unchanged. -/
theorem g8_actual_rank_one_radial_margin0245 (A B t q N D s : ℕ)
    (ht : 6≤t) (hq : q≤t-1)
    (ha : t+q+1≤A) (hb : A≤B)
    (hArea : N+D=A*B)
    (hDemand : (D:ℤ)=q*((A:ℤ)+B-q-1))
    (hKeep : N-3≤s) :
    A+B-2 < s := by
  have hA : (t:ℤ)≤(A:ℤ)-q-1 := by omega
  have hB : (t:ℤ)≤(B:ℤ)-q-1 := by omega
  have hx : (t:ℤ)*(t:ℤ) ≤ ((A:ℤ)-q-1)*((B:ℤ)-q-1) :=
    mul_le_mul hA hB (by omega) (by omega)
  have htSq : (t:ℤ)+2≤(t:ℤ)*(t:ℤ) := by
    have hh := mul_nonneg (show 0≤(t:ℤ)-2 by omega) (show 0≤(t:ℤ) by omega)
    have ht' : (6:ℤ)≤t := by omega
    nlinarith only [hh,ht']
  have hN := congrArg (fun n : ℕ => (n:ℤ)) hArea
  push_cast at hN
  rw [hDemand] at hN
  have hGap : (A:ℤ)+(B:ℤ)+2 ≤ N := by
    have hq' : (q:ℤ)≤t-1 := by omega
    nlinarith only [hN,hx,htSq,hq']
  omega

theorem g8_actual_rank_one_projector_budget0245 {C : Type*} [Fintype C]
    (A B t q N D s : ℕ) (part : ℕ → C) (sel : ℕ → Prop)
    (ht : 6≤t) (hq : q≤t-1)
    (ha : t+q+1≤A) (hb : A≤B)
    (hArea : N+D=A*B)
    (hDemand : (D:ℤ)=q*((A:ℤ)+B-q-1))
    (hKeep : N-3≤s) :
    1*(A+B-1)-1 <
      ∑ b, g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b) 1 := by
  simp_rw [g8_actual_rank_one_paid0245]
  rw [g8_actual_fibre_lengths_sum0245 part sel]
  have h := g8_actual_rank_one_radial_margin0245 A B t q N D s ht hq ha hb
    hArea hDemand hKeep
  omega

#print axioms g8_actual_rank_one_paid0245
#print axioms g8_actual_rank_one_projector_budget0245
end RectangularH3.ThirdG9
