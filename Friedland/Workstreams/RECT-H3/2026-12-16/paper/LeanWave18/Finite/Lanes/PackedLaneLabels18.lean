import PackedLaneFold18
import PackedLabelsGrid

namespace RectangularH3.QuotientBinary.Lanes
open Binary (accum checkRange checked)
open FastBinary (Tree)

theorem pad (f g : ℕ → ℕ) (n m : ℕ) (hn : n ≤ m)
    (hit : ∀ j < n, f j = g j) (hz : ∀ j, n ≤ j → j < m → f j = 0) :
    accum f m = accum g n := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    simp [this,accum]
  | succ m ih =>
    by_cases hk : n=m+1
    · subst n
      exact accum_eq hit
    · rw [accum, hz m (by omega) (by omega), Nat.xor_zero]
      exact ih (by omega) (fun j hj hj' => hz j hj (by omega))

/-- A word in the packed inverse holds one W-bit lane per coordinate;
a selector includes one coefficient bit per lane. -/
structure Arm where
  depth : ℕ
  inverse : Tree
  selectors : Tree

def invCheck (F : Arm) (u : Tree) (W n t : ℕ) :=
  checkRange (fun i => digit (F.inverse.at t) W i == u.at (t*n+i)) n

def selCheck (F : Arm) (uc : Tree) (n r q t : ℕ) :=
  checkRange (fun i => (F.selectors.at (q*r+t)).testBit i ==
    if i<n then (uc.at (q*n+i)).testBit t else false) (2^F.depth)

def value (F : Arm) (W r q t : ℕ) :=
  select W F.depth (F.inverse.at t) (F.selectors.at (q*r+t))

theorem value_eq {F : Arm} {u uc : Tree} {W n r q t : ℕ} (hw : n≤2^F.depth)
    (ha : invCheck F u W n t=true) (hz : selCheck F uc n r q t=true) :
    value F W r q t =
      accum (fun i => if (uc.at (q*n+i)).testBit t then u.at (t*n+i) else 0) n := by
  unfold invCheck at ha
  unfold selCheck at hz
  rw [value, select_eq]
  apply pad _ _ _ _ hw
  · intro i hi
    rw [eq_of_beq (checked hz i (by omega)), if_pos hi,eq_of_beq (checked ha i hi)]
  · intro i hi hlt
    simp only [eq_of_beq (checked hz i hlt),if_neg (Nat.not_lt.mpr hi),Bool.false_eq_true,↓reduceIte]

def productCheck (D : Reduced) (U V : Arm) (W c r q : ℕ) :=
  (accum (fun t => spread W D.d.z c (t*c) * (value U W r q t ^^^ value V W r q t)) r ==
    packedTarget W c q) &&
  checkRange (fun k => digit (packedTarget W c q) W k == 2^(q*c+k)) c

theorem lane_grid {D : Reduced} {U V : Arm} {X Y : Tree} {a b c e r : ℕ}
    (hpos : 0 < a*b*c) (ho : checkOld D.d a b e r=true)
    (hx : labelsCheck D.d.x X a r=true) (hy : labelsCheck D.d.y Y b r=true)
    (hp : ∀ q < e, labelsRow D X Y a b q=true)
    (hc : checksBounds D.d (e*c) a b r=true)
    (hu : a≤2^U.depth) (hv : b≤2^V.depth)
    (hU : ∀ t < r, invCheck U D.d.u (e*c) a t=true)
    (hV : ∀ t < r, invCheck V D.d.v (e*c) b t=true)
    (hsU : ∀ q < e, ∀ t < r, selCheck U D.uc a r q t=true)
    (hsV : ∀ q < e, ∀ t < r, selCheck V D.vc b r q t=true)
    (hf : ∀ q < e, productCheck D U V (e*c) c r q=true) :
    GridSpan a b c r := by
  apply labels_grid hpos ho hx hy hp hc
  intro q hq
  have he : labelsProduct D (e*c) a b c r q = accum (fun t =>
      spread (e*c) D.d.z c (t*c) * (value U (e*c) r q t ^^^ value V (e*c) r q t)) r := by
    unfold labelsProduct
    apply accum_eq
    intro t ht
    rw [value_eq hu (hU t ht) (hsU q hq t ht),value_eq hv (hV t ht) (hsV q hq t ht)]
    rfl
  rw [labelsProductCheck,he]
  exact hf q hq

#print axioms value_eq
#print axioms lane_grid
end RectangularH3.QuotientBinary.Lanes
