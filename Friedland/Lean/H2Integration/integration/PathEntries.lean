import CorePath
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching CanonicalMatrix PathPencil LinearMap Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Physical order is always left endpoint, right terminal column. -/
def sample (l s t d : ℕ) (C V : ℕ → ℂ) (x : ℂ) :=
  readDiag l s d (deltaBlock l s t C V (gapOne t x).val)

theorem sample_sum {ι : Type} [Fintype ι] {l s d : ℕ}
    (hl : d< l) (t : ℕ) (C V : ι → ℕ → ℂ) (hV : ∀ a j, s< j → V a j=0)
    (x : ι → ℂ) :
    readDiag l s d (∑ a, deltaBlock l s t (C a) (V a) (gapOne t (x a)).val)=
      ∑ a, anti d (C a) (V a)*x a := by
  rw [map_sum]
  exact sum_congr rfl fun a _ => projected_delta hl t _ _ (hV a) _

def longSample (low : Bool) (t : ℕ) (a b c z x : ℂ) :=
  if low then sample t (t-1) t (t-1) (lowC t z) (lowV a b c) x
  else sample (t+2) (t+1) t (t+1) (highC a b c) (highV t z) x

def shortSample (low second : Bool) (t : ℕ) (a b c ε x y z u : ℂ) :=
  if low then sample (t+1) (t-1) t (if second then t else t-1)
    (tailV t a b c ε) (lowV x y z) u
  else sample (t+2) t t (if second then t+1 else t) (highC x y z) (tailV t a b c ε) u

def middleSample (low : Bool) (t : ℕ) (a b c ε z u : ℂ) :=
  if low then sample (t+1) t t t (tailV t a b c ε) (pulse t z) u
  else sample (t+1) t t t (pulse t z) (tailV t a b c ε) u

theorem low_support (t : ℕ) (ht : 3≤ t) (x y z : ℂ) (j : ℕ) (hj : t-1< j) :
    lowV x y z j=0 := by
  simp [lowV,pulse,show j≠2 by omega,show j≠1 by omega,show j≠0 by omega]
theorem tail_support (t : ℕ) (a b c ε : ℂ) (j : ℕ) (hj : t< j) :
    tailV t a b c ε j=0 := by
  simp [tailV,pulse,show j≠t-1 by omega,show j≠t by omega,show j≠0 by omega]

theorem long_sample (low : Bool) (t : ℕ) (ht : 3≤ t) (a b c z x : ℂ) :
    longSample low t a b c z x=longEntry low t a b c z*x := by
  cases low <;> simp only [longSample, Bool.false_eq_true,if_false,if_true,sample,longEntry]
  · apply projected_delta (by omega)
    intro j hj
    simp [highV,pulse,show j≠t-2 by omega,show j≠t-3 by omega,show j≠t by omega]
  · rw [anti_swap]
    exact projected_delta (by omega) t _ _ (low_support t ht a b c) x

theorem short_sample (low second : Bool) (t : ℕ) (ht : 3≤ t) (a b c ε x y z u : ℂ) :
    shortSample low second t a b c ε x y z u=shortEntry low second t a b c ε x y z*u := by
  cases low <;> simp only [shortSample, Bool.false_eq_true,if_false,if_true,sample,shortEntry]
  · exact projected_delta (by split <;> omega) t _ _ (tail_support t a b c ε) u
  · rw [anti_swap]
    exact projected_delta (by split <;> omega) t _ _ (low_support t ht x y z) u

theorem middle_sample (low : Bool) (t : ℕ) (a b c ε z u : ℂ) :
    middleSample low t a b c ε z u=anti t (pulse t z) (tailV t a b c ε)*u := by
  cases low <;> simp only [middleSample, Bool.false_eq_true,if_false,if_true,sample]
  · exact projected_delta (by omega) t _ _ (tail_support t a b c ε) u
  · rw [anti_swap]
    apply projected_delta (by omega)
    intro j hj
    simp [pulse,show j≠t by omega]

#print axioms sample_sum
#print axioms long_sample
#print axioms short_sample
#print axioms middle_sample
end
end ResearchVerification.Friedland.RectH2.Chain
