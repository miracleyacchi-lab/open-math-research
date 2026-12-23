import ShortPaperPackedDigit1520
import SparseTangentPacked2033

namespace RectangularH3.ShortPaper1520
open Packed5
open SparseTangentPacked2033 (rowId colId)
open scoped BigOperators

def factor127 (X : Tree) (t i : ℕ) : ℕ := (X.at t >>> (7*i)) % 127

def arm127 {a b c r : ℕ} (X Y Z : Tree) (w : ℕ → ℕ)
    (i : Fin a) (j : Fin b) (k : Fin c) (t : Fin r) : ℕ :=
  (factor127 Y t j * factor127 Z t k)%127 * w (colId a b c r (t,.inl i)) +
  (factor127 X t i * factor127 Z t k)%127 * w (colId a b c r (t,.inr (.inl j))) +
  (factor127 X t i * factor127 Y t j)%127 * w (colId a b c r (t,.inr (.inr k)))

def wide127 (a b c r : ℕ) (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin c) : ℕ :=
  ∑ t : Fin r, arm127 X Y Z W.at i j k t

def digit127 (a b c r : ℕ) (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin c) (l : ℕ) : ℕ :=
  ∑ t : Fin r, arm127 X Y Z (fun p => wordDigit (W.at p) l) i j k t

private theorem pack_sum {ι : Type} (s : Finset ι) (g : ι → ℕ → ℕ) (n : ℕ) :
    pack radix n (fun j => ∑ t ∈ s, g t j) = ∑ t ∈ s, pack radix n (g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pack_const_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, pack_add, ih]

private theorem wide_eq {a b c r : ℕ} (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin c)
    (hW : ∀ p : Fin (r*(a+(b+c))), goodWord (a*(b*c)) 127 (W.at p)) :
    wide127 a b c r X Y Z W i j k = pack radix (a*(b*c)) (digit127 a b c r X Y Z W i j k) := by
  unfold wide127 digit127
  rw [pack_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [arm127, pack_add, pack_mul,
    pack_decode (hW (colId a b c r (t,.inl i))).2,
    pack_decode (hW (colId a b c r (t,.inr (.inl j)))).2,
    pack_decode (hW (colId a b c r (t,.inr (.inr k)))).2]

private theorem digit_bound {a b c r : ℕ} (hr : r ≤ 21)
    (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin c) (l : ℕ)
    (hl:l<a*(b*c))
    (hW : ∀ p : Fin (r*(a+(b+c))),goodWord (a*(b*c)) 127 (W.at p)) :
    digit127 a b c r X Y Z W i j k l < radix := by
  have he (p : Fin (r*(a+(b+c)))) : wordDigit (W.at p) l ≤ 127 :=
    good_digit_le (by decide) (hW p) hl
  suffices digit127 a b c r X Y Z W i j k l ≤ ∑ _ : Fin r, (48006 : ℕ) by
    simp at this
    unfold radix
    omega
  apply Finset.sum_le_sum
  intro t _
  have h1 := Nat.mul_le_mul (show (factor127 Y t j * factor127 Z t k)%127≤126 by omega)
    (he (colId a b c r (t,.inl i)))
  have h2 := Nat.mul_le_mul (show (factor127 X t i * factor127 Z t k)%127≤126 by omega)
    (he (colId a b c r (t,.inr (.inl j))))
  have h3 := Nat.mul_le_mul (show (factor127 X t i * factor127 Y t j)%127≤126 by omega)
    (he (colId a b c r (t,.inr (.inr k))))
  dsimp only [arm127]
  omega

def delta127 (row l : ℕ) : ℕ := if row=l then 1 else 0

private theorem pack_delta (n s : ℕ) (hs : s<n) :
    pack radix n (delta127 s)=radix^s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    cases s with
    | zero => simp [pack,delta127,pack_const_zero]
    | succ s =>
      have he : (fun j=>delta127 (s+1) (j+1))=delta127 s := by
        funext j
        simp [delta127]
      rw [pack,he,ih s (by omega),pow_succ]
      simp [delta127,Nat.mul_comm]

def checkRow127 (a b c r : ℕ) (X Y Z W Q : Tree) (u : Fin (a*(b*c))) : Bool :=
  let q := (rowId a b c).symm u
  wide127 a b c r X Y Z W q.1 q.2.1 q.2.2 ==
    (radix^u.val + 127*Q.at u)

private theorem digit_mod {a b c r : ℕ} (hr : r ≤ 21)
    (X Y Z W Q : Tree) (i : Fin a) (j : Fin b) (k : Fin c) (l : Fin (a*(b*c)))
    (hW : ∀ p : Fin (r*(a+(b+c))), goodWord (a*(b*c)) 127 (W.at p))
    (hQ : ∀ u : Fin (a*(b*c)),goodWord (a*(b*c)) 8191 (Q.at u))
    (h : checkRow127 a b c r X Y Z W Q (rowId a b c (i,j,k)) = true) :
    digit127 a b c r X Y Z W i j k l % 127 = if (rowId a b c (i,j,k)).val=l.val then 1 else 0 := by
  let u:=rowId a b c (i,j,k)
  have hp := eq_of_beq h
  change (let q := (rowId a b c).symm (rowId a b c (i,j,k))
    wide127 a b c r X Y Z W q.1 q.2.1 q.2.2 =
      radix^u.val+127*Q.at u) at hp
  simp only [Equiv.symm_apply_apply] at hp
  rw [wide_eq X Y Z W i j k hW] at hp
  rw [←pack_delta (a*(b*c)) u u.isLt, ←pack_decode (hQ u).2, ←pack_mul, ←pack_add] at hp
  have hh := pack_inj_bounded (by decide : 0 < radix)
    (fun z hz => digit_bound hr X Y Z W i j k z hz hW)
    (fun z hz => show delta127 u z + 127*wordDigit (Q.at u) z < radix by
      have hd := good_digit_le (by decide) (hQ u) hz
      unfold delta127 radix
      split <;> omega)
    hp l l.isLt
  rw [hh]
  unfold delta127
  split <;> omega

def response127 {a b c r : ℕ} (W : Tree) : Matrix (ArmIndex a b c r) (TensorIndex a b c) (ZMod 127) :=
  fun p l => (wordDigit (W.at (colId a b c r p)) (rowId a b c l) : ZMod 127)

theorem grid_of_sparse127 {a b c r : ℕ} (hr : r ≤ 21) (hsize : 127 ≤ 2*(a*b*c)+1)
    (X Y Z W Q : Tree)
    (hW : ∀ p : Fin (r*(a+(b+c))),goodWord (a*(b*c)) 127 (W.at p))
    (hQ : ∀ u : Fin (a*(b*c)),goodWord (a*(b*c)) 8191 (Q.at u))
    (hrows : ∀ l : Fin (a*(b*c)), checkRow127 a b c r X Y Z W Q l = true) :
    GridSpan a b c r := by
  let _ : Fact (1 < (127 : ℕ)) := ⟨by decide⟩
  refine grid_of_mod_tangent_of_modulus_le (p:=127) hsize
    (fun t i => (factor127 X t i : ZMod 127)) (fun t j => (factor127 Y t j : ZMod 127))
    (fun t k => (factor127 Z t k : ZMod 127)) ?_
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨response127 W, ?_⟩
  ext ⟨i,j,k⟩ l
  change (tangentMatrix _ _ _).mulVec (fun s => response127 W s l) (i,j,k) =
    (1 : Matrix (TensorIndex a b c) (TensorIndex a b c) (ZMod 127)) (i,j,k) l
  rw [tangentMatrix_action, Matrix.one_apply]
  have h := digit_mod hr X Y Z W Q i j k (rowId a b c l) hW hQ (hrows (rowId a b c (i,j,k)))
  calc
    _ = (digit127 a b c r X Y Z W i j k (rowId a b c l) : ZMod 127) := by
      simp only [digit127, Nat.cast_sum, arm127, Nat.cast_add, Nat.cast_mul, response127, ZMod.natCast_mod]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [← ZMod.natCast_mod _ 127, h]
      simp only [Fin.val_inj, (rowId a b c).injective.eq_iff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

#print axioms grid_of_sparse127
end RectangularH3.ShortPaper1520
