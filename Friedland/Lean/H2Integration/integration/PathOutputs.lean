import PathMaps
namespace ResearchVerification.Friedland.RectH2.Chain
open CanonicalMatrix FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n N F H k w d : ℕ}

def rawLong (low : Bool) (t : ℕ) (a b c z : ℂ) :=
  deltaBlock (longS low t + 1) (longS low t) t
    (if low then lowC t z else highC a b c) (if low then lowV a b c else highV t z)
    (gapOne t 1).val

def rawShort (low : Bool) (t : ℕ) (a b c ε x y z : ℂ) :=
  deltaBlock (shortS low t + 2) (shortS low t) t
    (if low then tailV t a b c ε else highC x y z)
    (if low then lowV x y z else tailV t a b c ε) (gapOne t 1).val

def rawMiddle (low : Bool) (t : ℕ) (a b c ε z : ℂ) :=
  deltaBlock (t+1) t t (if low then tailV t a b c ε else pulse t z)
    (if low then pulse t z else tailV t a b c ε) (gapOne t 1).val

theorem long_read (low : Bool) (t : ℕ) (ht : 3≤t) (a b c z : ℂ) :
    readDiag _ _ (longS low t) (rawLong low t a b c z) = longSample low t a b c z 1 := by
  cases low
  · rfl
  · cases t with
    | zero => omega
    | succ m => rfl

theorem short_read (low second : Bool) (t : ℕ) (ht : 3≤t) (a b c ε x y z : ℂ) :
    readDiag _ _ (shortD (shortS low t) second) (rawShort low t a b c ε x y z) =
      shortSample low second t a b c ε x y z 1 := by
  cases low
  · rfl
  · cases t with
    | zero => omega
    | succ m => rfl

theorem middle_read (low : Bool) (t : ℕ) (a b c ε z : ℂ) :
    readDiag _ _ t (rawMiddle low t a b c ε z) = middleSample low t a b c ε z 1 := by
  cases low <;> rfl

def leftId {w : ℕ} (r : Fin w) : Fin (2*w) := ⟨r.val,by omega⟩
def rightId {w : ℕ} (r : Fin w) : Fin (2*w) := ⟨r.val+w,by omega⟩
theorem left_short (r : Fin (2*w)) : leftId (shortId r)=firstId r := rfl
theorem right_short (r : Fin (2*w)) : rightId (shortId r)=secondId r := rfl

def rawOutputs (low : Bool) (t : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) :
    codOf (receivers n (H+1) w d (shortS low t) (longS low t) t) :=
  ((fun rj => ∑ i, rawShort low t (M (leftId rj.1) i) (M (rightId rj.1) i)
      (if h : rj.1.val < d then D ⟨rj.1.val,h⟩ i else 0) ε
      (coeff₀ p E x i rj.2) (coeff₁ p E (atRow x.1 i) rj.2) (x.1 (i,rj.2)),
    fun ij => rawLong low t (coeff₀ p E x ij.1 ij.2)
      (coeff₁ p E (atRow x.1 ij.1) ij.2) (x.1 ij) (p.l ij.1)),
    fun r => ∑ i, rawMiddle low t
      (if h : r.val < w then M ⟨r.val,by omega⟩ i else 0)
      (if h : r.val < w then M ⟨r.val+w,by omega⟩ i else 0)
      (D r i) ε (x.1 (i,Fin.last H)))

theorem raw_read (low : Bool) (t : ℕ) (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ)
    (ε : ℂ) (x : Source n (H+1) k) :
    collect n (H+1) w d (shortS low t) (longS low t) t (rawOutputs low t p E M D ε x)=
      physical low t p E M D ε x := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext rj
    change readDiag _ _ (shortD (shortS low t) (isSecond rj.1))
      ((rawOutputs low t p E M D ε x).1.1 (shortId rj.1,rj.2)) = _
    simp only [rawOutputs,map_sum,short_read low _ t ht,physical,left_short,right_short]
    rfl
  · funext ij
    exact long_read low t ht _ _ _ _
  · funext r
    change readDiag _ _ t ((rawOutputs low t p E M D ε x).2 r) = _
    simp only [rawOutputs,map_sum,middle_read,physical]
#print axioms raw_read
end
end ResearchVerification.Friedland.RectH2.Chain
