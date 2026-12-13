import Compression
import RectBand
namespace ResearchVerification.Friedland.RectH2.GapBound
open OrderedPathWitness BinaryDetector DirectCapacity SelectedPole

def Test (b c : ℕ) : Prop :=
  let r:=expected b c
  let u:=2*b-r
  let k:=2*r-3*b
  let R:=r-c
  let J:=3*c-2*r
  u/k≠R/J ∨ (u%k)*(J-R%J) ≤ r ∨ (u<k ∧ R<J) ∧ cost b c r r ≤ r

instance (b c : ℕ) : Decidable (Test b c) := by unfold Test;dsimp only;infer_instance

theorem by_test (b c : ℕ) (hb : 5 ≤ b) (hs : b+2 ≤ c) (hc : c<2*(b-1))
    (h : Test b c) : BoundedWitness b c (expected b c) := by
  unfold Test at h
  dsimp only at h
  rcases h with h₁|h₂|⟨h₃,h₄⟩
  · exact all_unequal b c hb hs hc h₁
  · exact capacity b c hb hs hc h₂
  · exact direct b c hb hs hc h₃ h₄

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked :
    ∀ b : Fin 13, ∀ c : Fin 22, 5 ≤ b.val → b.val+2 ≤ c.val →
      c.val<2*(b.val-1) → (b.val,c.val)≠(12,20) → Test b.val c.val := by decide +kernel

theorem small (b c : ℕ) (hb : 5 ≤ b) (hs : b<c) (hc : c<2*(b-1))
    (hb' : b ≤ 12) (he : (b,c)≠(12,20)) : BoundedWitness b c (expected b c) := by
  by_cases ha : c=b+1
  · subst c
    exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  · exact by_test b c hb (by omega) hc
      (checked ⟨b,by omega⟩ ⟨c,by omega⟩ hb (by change b+2 ≤ c;omega) hc he)

theorem exact_of_uncovered
    (H : ∀ b c : ℕ,5 ≤ b → b+1<c → c<2*b-3 →
      (12<b ∨ (b,c)=(12,20)) → 2*b < 3*(c-b)*(c-b-1) → ¬Test b c →
      ComplexWitness b c (expected b c)) : H2Exact := by
  intro b c hb hs hc
  by_cases hn : 3*(c-b)*(c-b-1) ≤ 2*b
  · exact near b c hb hs hc hn
  by_cases he : c=2*b-3
  · subst c
    exact last b hb
  have hd : b+2 ≤ c := by
    by_contra! h
    have he' : c-b-1=0 := by omega
    simp [he'] at hn
  by_cases ht : Test b c
  · exact by_test b c hb hd hc ht
  by_cases h : 12<b ∨ (b,c)=(12,20)
  · exact bounded_of_complex (H b c hb (by omega) (by omega) h (by omega) ht)
  · exact small b c hb hs hc (le_of_not_gt (fun h' => h (.inl h'))) (fun e => h (.inr e))

end ResearchVerification.Friedland.RectH2.GapBound
