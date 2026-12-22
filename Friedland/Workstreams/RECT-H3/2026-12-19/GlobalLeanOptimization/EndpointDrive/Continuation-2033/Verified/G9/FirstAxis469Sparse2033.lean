import Packed5WideSound
import SmallModGrid
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.FirstAxis469
open Packed5
open scoped BigOperators

def fx (X : Tree) (t i : ℕ) : ℕ := entry X t i % 5
def ix (t i : ℕ) := 19*t+i
def iy (t j : ℕ) := 19*t+(4+j)
def iz (t k : ℕ) := 19*t+(10+k)
def rid (i j k : ℕ) := k+9*j+54*i

def arm (X Y Z : Tree) (w : ℕ → ℕ) (i j k : ℕ) (t : Fin 13) : ℕ :=
  fx Y t j * fx Z t k * w (ix t i) +
  fx X t i * fx Z t k * w (iy t j) +
  fx X t i * fx Y t j * w (iz t k)

def wide (X Y Z W : Tree) (i j k : ℕ) : ℕ := ∑ t : Fin 13, arm X Y Z W.at i j k t

def digit (X Y Z B : Tree) (i j k l : ℕ) : ℕ :=
  ∑ t : Fin 13, arm X Y Z (fun p => entry B p l) i j k t

private theorem pack_sum {ι : Type} (s : Finset ι) (g : ι → ℕ → ℕ) (n : ℕ) :
    pack 8192 n (fun j => ∑ t ∈ s, g t j) = ∑ t ∈ s, pack 8192 n (g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pack_const_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, pack_add, ih]

private theorem wide_eq (X Y Z B W : Tree) (i : Fin 4) (j : Fin 6) (k : Fin 9)
    (hW : ∀ p : Fin 247, W.at p = pack 8192 216 (entry B p)) :
    wide X Y Z W i j k = pack 8192 216 (digit X Y Z B i j k) := by
  unfold wide digit
  rw [pack_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hx : ix t i < 247 := by unfold ix; omega
  have hy : iy t j < 247 := by unfold iy; omega
  have hz : iz t k < 247 := by unfold iz; omega
  simp only [arm, pack_add, pack_mul,
    hW ⟨ix t i,hx⟩, hW ⟨iy t j,hy⟩, hW ⟨iz t k,hz⟩]

private theorem digit_bound (X Y Z B : Tree) (i j k l : ℕ) :
    digit X Y Z B i j k l < 8192 := by
  have hf (D : Tree) (t u : ℕ) : fx D t u ≤ 4 := by unfold fx; omega
  have he (p : ℕ) : entry B p l ≤ 7 := by unfold entry; omega
  suffices digit X Y Z B i j k l ≤ ∑ _ : Fin 13, (336 : ℕ) by
    simp at this
    omega
  apply Finset.sum_le_sum
  intro t _
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul (hf Y t j) (hf Z t k)) (he (ix t i))
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul (hf X t i) (hf Z t k)) (he (iy t j))
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul (hf X t i) (hf Y t j)) (he (iz t k))
  dsimp only [arm]
  omega

def rhs (Q : Tree) (row l : ℕ) : ℕ :=
  (if row=l then 1 else 0) + 5*((Q.at row >>> (10*l)) % 1024)

def checkRow (X Y Z W Q : Tree) (u : ℕ) : Bool :=
  wide X Y Z W (u/54) ((u/9)%6) (u%9) == pack 8192 216 (rhs Q u)

def checkRows (X Y Z W Q : Tree) (start count : ℕ) : Bool :=
  verifyRange (fun v => checkRow X Y Z W Q (start+v)) count

theorem rowAt {X Y Z W Q : Tree} {start count u : ℕ}
    (h : checkRows X Y Z W Q start count = true) (hs : start ≤ u)
    (he : u < start+count) : checkRow X Y Z W Q u = true := by
  have hv := verifyRange_at (P := fun v => checkRow X Y Z W Q (start+v)) h
    (i:=u-start) (by omega)
  rwa [Nat.add_sub_of_le hs] at hv

private theorem digit_mod (X Y Z B W Q : Tree) (i : Fin 4) (j : Fin 6) (k : Fin 9)
    (l : Fin 216)
    (hW : ∀ p : Fin 247, W.at p = pack 8192 216 (entry B p))
    (h : checkRow X Y Z W Q (rid i j k) = true) :
    digit X Y Z B i j k l % 5 = if rid i j k=l.val then 1 else 0 := by
  have hi : rid i j k / 54=i.val := by unfold rid; omega
  have hj : (rid i j k / 9) % 6=j.val := by unfold rid; omega
  have hk : rid i j k % 9=k.val := by unfold rid; omega
  have hp := eq_of_beq h
  change wide X Y Z W (rid i j k/54) ((rid i j k/9)%6) (rid i j k%9) =
    pack 8192 216 (rhs Q (rid i j k)) at hp
  rw [hi,hj,hk,wide_eq X Y Z B W i j k hW] at hp
  have hh := pack_inj_bounded (by decide : 0 < 8192)
    (fun z _ => digit_bound X Y Z B i j k z)
    (fun z _ => show rhs Q (rid i j k) z < 8192 by unfold rhs; split <;> omega)
    hp l l.isLt
  rw [hh]
  unfold rhs
  split <;> omega

def rowId : TensorIndex 4 6 9 ≃ Fin 216 :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def response (B : Tree) : Matrix (ArmIndex 4 6 9 13) (TensorIndex 4 6 9) F :=
  fun (t,s) l =>
    (entry B (match s with
      | .inl i => ix t i
      | .inr (.inl j) => iy t j
      | .inr (.inr k) => iz t k) (rowId l) : F)

theorem grid_of_sparse (X Y Z B W Q : Tree)
    (hW : ∀ p : Fin 247, W.at p = pack 8192 216 (entry B p))
    (hrows : ∀ l : Fin 216, checkRow X Y Z W Q l = true) :
    GridSpan 4 6 9 13 := by
  let _ : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
  refine grid_of_mod_tangent_of_modulus_le (p:=5) (by decide)
    (fun t i => (fx X t i : F)) (fun t j => (fx Y t j : F)) (fun t k => (fx Z t k : F)) ?_
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨response B, ?_⟩
  ext ⟨i,j,k⟩ l
  change (tangentMatrix _ _ _).mulVec (fun s => response B s l) (i,j,k) = (1 : Matrix (TensorIndex 4 6 9) (TensorIndex 4 6 9) F) (i,j,k) l
  rw [tangentMatrix_action, Matrix.one_apply]
  have hread : ((rowId (i,j,k)).val) = rid i j k := rfl
  have h := digit_mod X Y Z B W Q i j k (rowId l) hW
    (by simpa only [hread] using hrows (rowId (i,j,k)))
  calc
    _ = (digit X Y Z B i j k (rowId l) : F) := by
      simp only [digit, Nat.cast_sum, arm, Nat.cast_add, Nat.cast_mul, response]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [← ZMod.natCast_mod _ 5, h, ← hread]
      simp only [Fin.val_inj, rowId.injective.eq_iff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

#print axioms grid_of_sparse
end RectangularH3.FirstAxis469
