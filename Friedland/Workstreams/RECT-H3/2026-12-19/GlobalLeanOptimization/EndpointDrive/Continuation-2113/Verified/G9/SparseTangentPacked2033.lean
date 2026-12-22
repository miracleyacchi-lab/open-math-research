import Packed5WideSound
import SmallModGrid
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.SparseTangentPacked2033
open Packed5
open scoped BigOperators

def rowId (a b c : ℕ) : TensorIndex a b c ≃ Fin (a*(b*c)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def colId (a b c r : ℕ) : ArmIndex a b c r ≃ Fin (r*(a+(b+c))) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finProdFinEquiv

def fx (X : Tree) (t i : ℕ) : ℕ := entry X t i % 5

def arm {a b c r : ℕ} (X Y Z : Tree) (w : ℕ → ℕ)
    (i : Fin a) (j : Fin b) (k : Fin c) (t : Fin r) : ℕ :=
  fx Y t j * fx Z t k * w (colId a b c r (t,.inl i)) +
  fx X t i * fx Z t k * w (colId a b c r (t,.inr (.inl j))) +
  fx X t i * fx Y t j * w (colId a b c r (t,.inr (.inr k)))

def wide (a b c r : ℕ) (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin c) : ℕ :=
  ∑ t : Fin r, arm X Y Z W.at i j k t

def digit (a b c r : ℕ) (X Y Z B : Tree) (i : Fin a) (j : Fin b) (k : Fin c) (l : ℕ) : ℕ :=
  ∑ t : Fin r, arm X Y Z (fun p => entry B p l) i j k t

private theorem pack_sum {ι : Type} (s : Finset ι) (g : ι → ℕ → ℕ) (n : ℕ) :
    pack 8192 n (fun j => ∑ t ∈ s, g t j) = ∑ t ∈ s, pack 8192 n (g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pack_const_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, pack_add, ih]

private theorem wide_eq {a b c r : ℕ} (X Y Z B W : Tree) (i : Fin a) (j : Fin b) (k : Fin c)
    (hW : ∀ p : Fin (r*(a+(b+c))), W.at p = pack 8192 (a*(b*c)) (entry B p)) :
    wide a b c r X Y Z W i j k = pack 8192 (a*(b*c)) (digit a b c r X Y Z B i j k) := by
  unfold wide digit
  rw [pack_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [arm, pack_add, pack_mul, hW]

private theorem digit_bound {a b c r : ℕ} (hr : r ≤ 24)
    (X Y Z B : Tree) (i : Fin a) (j : Fin b) (k : Fin c) (l : ℕ) :
    digit a b c r X Y Z B i j k l < 8192 := by
  have hf (D : Tree) (t u : ℕ) : fx D t u ≤ 4 := by unfold fx; omega
  have he (p : ℕ) : entry B p l ≤ 7 := by unfold entry; omega
  suffices digit a b c r X Y Z B i j k l ≤ ∑ _ : Fin r, (336 : ℕ) by
    simp at this
    omega
  apply Finset.sum_le_sum
  intro t _
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul (hf Y t j) (hf Z t k))
    (he (colId a b c r (t,.inl i)))
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul (hf X t i) (hf Z t k))
    (he (colId a b c r (t,.inr (.inl j))))
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul (hf X t i) (hf Y t j))
    (he (colId a b c r (t,.inr (.inr k))))
  dsimp only [arm]
  omega

def rhs (Q : Tree) (row l : ℕ) : ℕ :=
  (if row=l then 1 else 0) + 5*((Q.at row >>> (10*l)) % 1024)

def checkRow (a b c r : ℕ) (X Y Z W Q : Tree) (u : Fin (a*(b*c))) : Bool :=
  let q := (rowId a b c).symm u
  wide a b c r X Y Z W q.1 q.2.1 q.2.2 == pack 8192 (a*(b*c)) (rhs Q u)

private theorem digit_mod {a b c r : ℕ} (hr : r ≤ 24)
    (X Y Z B W Q : Tree) (i : Fin a) (j : Fin b) (k : Fin c) (l : Fin (a*(b*c)))
    (hW : ∀ p : Fin (r*(a+(b+c))), W.at p = pack 8192 (a*(b*c)) (entry B p))
    (h : checkRow a b c r X Y Z W Q (rowId a b c (i,j,k)) = true) :
    digit a b c r X Y Z B i j k l % 5 = if (rowId a b c (i,j,k)).val=l.val then 1 else 0 := by
  have hp := eq_of_beq h
  change (let q := (rowId a b c).symm (rowId a b c (i,j,k))
    wide a b c r X Y Z W q.1 q.2.1 q.2.2 = pack 8192 (a*(b*c)) (rhs Q (rowId a b c (i,j,k)))) at hp
  simp only [Equiv.symm_apply_apply] at hp
  rw [wide_eq X Y Z B W i j k hW] at hp
  have hh := pack_inj_bounded (by decide : 0 < 8192)
    (fun z _ => digit_bound hr X Y Z B i j k z)
    (fun z _ => show rhs Q (rowId a b c (i,j,k)) z < 8192 by unfold rhs; split <;> omega)
    hp l l.isLt
  rw [hh]
  unfold rhs
  split <;> omega

def response {a b c r : ℕ} (B : Tree) : Matrix (ArmIndex a b c r) (TensorIndex a b c) F :=
  fun p l => (entry B (colId a b c r p) (rowId a b c l) : F)

theorem grid_of_sparse {a b c r : ℕ} (hr : r ≤ 24) (hsize : 5 ≤ 2*(a*b*c)+1)
    (X Y Z B W Q : Tree)
    (hW : ∀ p : Fin (r*(a+(b+c))), W.at p = pack 8192 (a*(b*c)) (entry B p))
    (hrows : ∀ l : Fin (a*(b*c)), checkRow a b c r X Y Z W Q l = true) :
    GridSpan a b c r := by
  let _ : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
  refine grid_of_mod_tangent_of_modulus_le (p:=5) hsize
    (fun t i => (fx X t i : F)) (fun t j => (fx Y t j : F)) (fun t k => (fx Z t k : F)) ?_
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨response B, ?_⟩
  ext ⟨i,j,k⟩ l
  change (tangentMatrix _ _ _).mulVec (fun s => response B s l) (i,j,k) =
    (1 : Matrix (TensorIndex a b c) (TensorIndex a b c) F) (i,j,k) l
  rw [tangentMatrix_action, Matrix.one_apply]
  have h := digit_mod hr X Y Z B W Q i j k (rowId a b c l) hW (hrows (rowId a b c (i,j,k)))
  calc
    _ = (digit a b c r X Y Z B i j k (rowId a b c l) : F) := by
      simp only [digit, Nat.cast_sum, arm, Nat.cast_add, Nat.cast_mul, response]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [← ZMod.natCast_mod _ 5, h]
      simp only [Fin.val_inj, (rowId a b c).injective.eq_iff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

#print axioms grid_of_sparse
end RectangularH3.SparseTangentPacked2033
