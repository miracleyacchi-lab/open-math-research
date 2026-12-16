import FirstAxis10Filtered
import FirstAxis11Filtered
import FirstAxis12Filtered

/-! A gap/parity entry cannot depend on an exceptional step of the other
parity or at a strictly larger width. The floor statements below are
proven about the actual finite lists; the list-free conclusions are genuine
integer-grid witnesses. -/
namespace RectangularH3.SubmissionWave18.ShortBands
open SubmissionWave15

def Early10 (b u : ℕ) : Prop :=
  (b%2=1 ∧ ((u=5 ∧ b<27) ∨ (u=7 ∧ b<31))) ∨
  (b%2=0 ∧ ((u=2 ∧ b<14) ∨ (u=5 ∧ b<14) ∨ (u=6 ∧ b<12)))

def Early11 (b u : ℕ) : Prop :=
  b%2=0 ∧ ((u=3 ∧ b<24) ∨ (u=5 ∧ b<20))

def Early12 (b u : ℕ) : Prop :=
  (b%2=1 ∧ ((u=1 ∧ b<15) ∨ (u=3 ∧ b<17))) ∨
  (b%2=0 ∧ u=2 ∧ b<16)

private theorem floor10 : residual10.all (fun j => decide (
    (j.1%2=1 → (j.2=5 → 27≤j.1) ∧ (j.2=7 → 31≤j.1)) ∧
    (j.1%2=0 → (j.2=2 → 14≤j.1) ∧ (j.2=5 → 14≤j.1) ∧ (j.2=6 → 12≤j.1))))=true := by decide +kernel

private theorem floor11 : residual11.all (fun j => decide (
    (j.1%2=0 → (j.2=3 → 24≤j.1) ∧ (j.2=5 → 20≤j.1))))=true := by decide +kernel

private theorem floor12 : residual12.all (fun j => decide (
    (j.1%2=1 → (j.2=1 → 15≤j.1) ∧ (j.2=3 → 17≤j.1)) ∧
    (j.1%2=0 → (j.2=2 → 16≤j.1))))=true := by decide +kernel

theorem short10_floor {b c : ℕ} (hs : Strict 10 b c) (h : Early10 b (c-b)) :
    GridSpan 10 b c (expected 10 b c) := by
  unfold Early10 at h
  apply short10_filtered hs (by unfold L;omega)
  intro v hv hp hm
  have ht := of_decide_eq_true (List.all_eq_true.mp floor10 _ hm)
  dsimp only at ht
  omega

theorem short11_floor {b c : ℕ} (hs : Strict 11 b c) (h : Early11 b (c-b)) :
    GridSpan 11 b c (expected 11 b c) := by
  unfold Early11 at h
  apply short11_filtered hs (by unfold L;omega)
  intro v hv hp hm
  have ht := of_decide_eq_true (List.all_eq_true.mp floor11 _ hm)
  dsimp only at ht
  omega

theorem short12_floor {b c : ℕ} (hs : Strict 12 b c) (h : Early12 b (c-b)) :
    GridSpan 12 b c (expected 12 b c) := by
  unfold Early12 at h
  apply short12_filtered hs (by unfold L;omega)
  intro v hv hp hm
  have ht := of_decide_eq_true (List.all_eq_true.mp floor12 _ hm)
  dsimp only at ht
  omega

#print axioms short10_floor
#print axioms short11_floor
#print axioms short12_floor
end RectangularH3.SubmissionWave18.ShortBands
