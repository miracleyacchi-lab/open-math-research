import ShortPaperSparse1520
namespace RectangularH3.ShortPaper1520
open Packed5
open SparseTangentPacked2033 (rowId colId)
open scoped BigOperators

/-- Carry-safe actual row bound in the same 20-bit packing. Unlike the
earlier uniform r≤21 bound, this uses the genuine sum of coefficients. -/
def coeffSum127 {a b c r : ℕ} (X Y Z : Tree) (i : Fin a) (j : Fin b) (k : Fin c) : ℕ :=
  ∑ t : Fin r, ((factor127 Y t j * factor127 Z t k)%127+
      (factor127 X t i * factor127 Z t k)%127+
      (factor127 X t i * factor127 Y t j)%127)

def checkCoeff127 (a b c r : ℕ) (X Y Z : Tree) (u : Fin (a*(b*c))) : Bool :=
  let q := (rowId a b c).symm u
  decide (coeffSum127 (r:=r) X Y Z q.1 q.2.1 q.2.2 < 8257)

private theorem digit_bound_actual {a b c r : ℕ}
    (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin c) (l : ℕ)
    (hl:l<a*(b*c))
    (hW : ∀ p : Fin (r*(a+(b+c))),goodWord (a*(b*c)) 127 (W.at p))
    (hCoeff : coeffSum127 (r:=r) X Y Z i j k < 8257) :
    digit127 a b c r X Y Z W i j k l < radix := by
  have he (p : Fin (r*(a+(b+c)))) : wordDigit (W.at p) l ≤ 127 :=
    good_digit_le (by decide) (hW p) hl
  have hle : digit127 a b c r X Y Z W i j k l ≤ 127*coeffSum127 (r:=r) X Y Z i j k := by
    unfold digit127 coeffSum127
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have h1 := Nat.mul_le_mul_left ((factor127 Y t j * factor127 Z t k)%127)
      (he (colId a b c r (t,.inl i)))
    have h2 := Nat.mul_le_mul_left ((factor127 X t i * factor127 Z t k)%127)
      (he (colId a b c r (t,.inr (.inl j))))
    have h3 := Nat.mul_le_mul_left ((factor127 X t i * factor127 Y t j)%127)
      (he (colId a b c r (t,.inr (.inr k))))
    dsimp only [arm127]
    simp only [Nat.mul_comm 127]
    omega
  unfold radix
  omega

private theorem pack_sum_actual {ι : Type} (s : Finset ι) (g : ι → ℕ → ℕ) (n : ℕ) :
    pack radix n (fun j => ∑ t ∈ s, g t j) = ∑ t ∈ s, pack radix n (g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pack_const_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, pack_add, ih]

private theorem wide_eq_actual {a b c r : ℕ} (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin c)
    (hW : ∀ p : Fin (r*(a+(b+c))), goodWord (a*(b*c)) 127 (W.at p)) :
    wide127 a b c r X Y Z W i j k = pack radix (a*(b*c)) (digit127 a b c r X Y Z W i j k) := by
  unfold wide127 digit127
  rw [pack_sum_actual]
  apply Finset.sum_congr rfl
  intro t _
  simp only [arm127, pack_add, pack_mul,
    pack_decode (hW (colId a b c r (t,.inl i))).2,
    pack_decode (hW (colId a b c r (t,.inr (.inl j)))).2,
    pack_decode (hW (colId a b c r (t,.inr (.inr k)))).2]

private theorem pack_delta_actual (n s : ℕ) (hs : s<n) :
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


private theorem digit_mod_actual {a b c r : ℕ}
    (X Y Z W Q : Tree) (i : Fin a) (j : Fin b) (k : Fin c) (l : Fin (a*(b*c)))
    (hW : ∀ p : Fin (r*(a+(b+c))), goodWord (a*(b*c)) 127 (W.at p))
    (hQ : ∀ u : Fin (a*(b*c)),goodWord (a*(b*c)) 8191 (Q.at u))
    (hCoeff : coeffSum127 (r:=r) X Y Z i j k < 8257)
    (h : checkRow127 a b c r X Y Z W Q (rowId a b c (i,j,k)) = true) :
    digit127 a b c r X Y Z W i j k l % 127 = if (rowId a b c (i,j,k)).val=l.val then 1 else 0 := by
  let u:=rowId a b c (i,j,k)
  have hp := eq_of_beq h
  change (let q := (rowId a b c).symm (rowId a b c (i,j,k))
    wide127 a b c r X Y Z W q.1 q.2.1 q.2.2 =
      radix^u.val+127*Q.at u) at hp
  simp only [Equiv.symm_apply_apply] at hp
  rw [wide_eq_actual X Y Z W i j k hW] at hp
  rw [←pack_delta_actual (a*(b*c)) u u.isLt, ←pack_decode (hQ u).2, ←pack_mul, ←pack_add] at hp
  have hh := pack_inj_bounded (by decide : 0 < radix)
    (fun z hz => digit_bound_actual X Y Z W i j k z hz hW hCoeff)
    (fun z hz => show delta127 u z + 127*wordDigit (Q.at u) z < radix by
      have hd := good_digit_le (by decide) (hQ u) hz
      unfold delta127 radix
      split <;> omega)
    hp l l.isLt
  rw [hh]
  unfold delta127
  split <;> omega

theorem grid_of_sparse127_actual {a b c r : ℕ} (hsize : 127 ≤ 2*(a*b*c)+1)
    (X Y Z W Q : Tree)
    (hW : ∀ p : Fin (r*(a+(b+c))),goodWord (a*(b*c)) 127 (W.at p))
    (hQ : ∀ u : Fin (a*(b*c)),goodWord (a*(b*c)) 8191 (Q.at u))
    (hCoeff : ∀ l : Fin (a*(b*c)), checkCoeff127 a b c r X Y Z l = true)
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
  have hc := of_decide_eq_true (hCoeff (rowId a b c (i,j,k)))
  change coeffSum127 (r:=r) X Y Z ((rowId a b c).symm (rowId a b c (i,j,k))).1
    ((rowId a b c).symm (rowId a b c (i,j,k))).2.1
    ((rowId a b c).symm (rowId a b c (i,j,k))).2.2 < 8257 at hc
  simp only [Equiv.symm_apply_apply] at hc
  have h := digit_mod_actual X Y Z W Q i j k (rowId a b c l) hW hQ hc (hrows (rowId a b c (i,j,k)))
  calc
    _ = (digit127 a b c r X Y Z W i j k (rowId a b c l) : ZMod 127) := by
      simp only [digit127, Nat.cast_sum, arm127, Nat.cast_add, Nat.cast_mul, response127, ZMod.natCast_mod]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [← ZMod.natCast_mod _ 127, h]
      simp only [Fin.val_inj, (rowId a b c).injective.eq_iff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]


#print axioms grid_of_sparse127_actual
end RectangularH3.ShortPaper1520
