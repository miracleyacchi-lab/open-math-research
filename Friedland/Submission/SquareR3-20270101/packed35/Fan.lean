import Init
namespace LaneLift
def low (x i : Nat) := (x >>> i) % (2^10)

def stripe (k : Nat) : Nat :=
  let d := 2^(11-k)
  ((1 <<< (10*d))-1) * (((1 <<< (39*2048))-1)/((1 <<< (78*d))-1))

def liftRows (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let m := stripe (k+1)
    let d := 2^(10-k)
    let z := liftRows x k
    (z &&& m) ||| ((z <<< (29*d)) &&& (m <<< (39*d)))

def route (base i : Nat) : Nat → Bool
  | 0 => i == base
  | k+1 =>
    let m := stripe (k+1)
    let d := 2^(10-k)
    let a := low m i
    let b := low (m <<< (39*d)) i
    if a == 1023 then b == 0 && route base i k
    else a == 0 && b == 1023 && decide (29*d ≤ i) && route base (i-29*d) k

theorem right (x s i : Nat) (h : s ≤ i) : low (x <<< s) i = low x (i-s) := by
  unfold low
  have e : ((x <<< s) >>> i) = x >>> (i-s) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
        decide_eq_true (show i+j ≥ s by omega),Bool.true_and,
        show i+j-s = i-s+j by omega]
  rw [e]

theorem keep (x i : Nat) : low x i &&& 1023 = low x i :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (n:=10) (Nat.mod_lt _ (by decide))

theorem valid (x base i k : Nat) (h : route base i k = true) :
    low (liftRows x k) i = low x base := by
  induction k generalizing i with
  | zero =>
    simp [route] at h
    subst i
    rfl
  | succ k ih =>
    rw [route] at h
    rw [liftRows]
    simp only [low,Nat.shiftRight_or_distrib,Nat.shiftRight_and_distrib,
      Nat.or_mod_two_pow,Nat.and_mod_two_pow]
    change (low (liftRows x k) i &&& low (stripe (k+1)) i) |||
      (low (liftRows x k <<< (29*2^(10-k))) i &&& low (stripe (k+1) <<< (39*2^(10-k))) i) = low x base
    split at h
    · rename_i e
      simp only [Bool.and_eq_true,beq_iff_eq] at h e
      rw [e,h.1,keep,Nat.and_zero,Nat.or_zero,ih i h.2]
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      rw [h.1.1.1,h.1.1.2,Nat.and_zero,Nat.zero_or,keep,right _ _ _ h.1.2,ih _ h.2]
end LaneLift
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem laneRoute : ∀ j : Fin 1250, LaneLift.route (10*j.val) (39*j.val) 11 = true := by decide +kernel
def adjusted (x _k w : Nat) := (LaneLift.liftRows x 11) &&& lanes w 1023
theorem lane_value (w x : Nat) (hw : w ≤ 1250) (j : Fin w) :
    digit (adjusted x 0 w) j.val = (x >>> (10*j.val)) % 1024 := by
  rw [adjusted,digit_and,repeated,digit_pack _ _ (by intro;decide) j]
  change ((LaneLift.liftRows x 11 >>> (39*j.val)) % 2^39) &&& (2^10-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (by decide : 2^10 ∣ 2^39)]
  exact LaneLift.valid x (10*j.val) (39*j.val) 11 (laneRoute ⟨j.val,lt_of_lt_of_le j.isLt hw⟩)
theorem adjusted_small (w x : Nat) : Small w (adjusted x 0 w) :=
  lane_small w (LaneLift.liftRows x 11)
