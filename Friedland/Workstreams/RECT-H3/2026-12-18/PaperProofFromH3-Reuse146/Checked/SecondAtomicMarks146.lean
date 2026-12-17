import SecondEndpoint181Marks143
import SecondPackedReplay143
import SecondFlatEndpoint144

namespace RectangularH3.Second
open Matrix

private def nextState146 (x : ℕ) : ℕ := (1664525*x+1013904223)%4294967296

/-- Compute all LCG states once by push, not a second recursive generator
for each access to a coefficient of an actual matrix. -/
def statePrefix146 : ℕ → Array ℕ
  | 0 => #[1]
  | n+1 => let prev := statePrefix146 n; prev.push (nextState146 prev.back!)

@[simp] theorem statePrefix_size146 (n : ℕ) : (statePrefix146 n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [statePrefix146, ih, Nat.add_assoc]

@[simp] theorem statePrefix_back146 (n : ℕ) : (statePrefix146 n).back! = state181 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [statePrefix146, ih, state181, nextState146]

theorem statePrefix_get146 (n i : ℕ) (h : i ≤ n) : (statePrefix146 n)[i]? = some (state181 i) := by
  induction n with
  | zero =>
    have hz : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    rw [statePrefix146, Array.getElem?_push, statePrefix_size146]
    by_cases hs : i = n+1
    · subst i
      simp [state181, nextState146]
    · rw [if_neg hs]
      exact ih (by omega)

def endpointPrefix146 := statePrefix146 8470

theorem endpointPrefix_getD146 (i : ℕ) (h : i ≤ 8470) :
    (endpointPrefix146[i]?).getD 0 = state181 i := by
  rw [endpointPrefix146, statePrefix_get146 _ _ h]
  rfl

def marksX146 (tab : Array ℕ) (t : Fin 242) (i : Fin 13) : ZMod 1009 :=
  ((((tab[13*t.val+i.val+1]?).getD 0) % 1009 : ℕ) : ZMod 1009)

def marksY146 (tab : Array ℕ) (t : Fin 242) (j : Fin 22) : ZMod 1009 :=
  ((((tab[13*242+22*t.val+j.val+1]?).getD 0) % 1009 : ℕ) : ZMod 1009)

theorem marksX_eq146 : marksX146 endpointPrefix146 = x181 := by
  funext t i
  unfold marksX146 x181 coeff181
  rw [endpointPrefix_getD146]
  have ht := t.isLt
  have hi := i.isLt
  omega

theorem marksY_eq146 : marksY146 endpointPrefix146 = y181 := by
  funext t j
  unfold marksY146 y181 coeff181
  rw [endpointPrefix_getD146]
  have ht := t.isLt
  have hj := j.isLt
  omega

/-- The compact actual radial matrix carries the official row/column
enumeration, not a synthetic matrix of the same dimensions. -/
def packedRadial146 : PackedMat 242 286 (ZMod 1009) :=
  let tab := endpointPrefix146
  packMat ((radialMatrix (marksX146 tab) (marksY146 tab)).submatrix id pairRow181)

theorem packedRadial_actual146 : packedView packedRadial146 = radialFlat181 := by
  unfold packedRadial146 radialFlat181
  simp only [packedView_packMat, marksX_eq146, marksY_eq146]

#print axioms packedRadial_actual146
end RectangularH3.Second
