import SparseTangentPacked2033

namespace RectangularH3.SparseTangentXor0258
open Packed5 SparseTangentPacked2033
open scoped BigOperators

def bf (n k : ℕ) : ZMod 2 := if n.testBit k then 1 else 0

private theorem bf_zero (k : ℕ) : bf 0 k=0 := by simp [bf]

private theorem bf_xor (u v k : ℕ) : bf (Nat.xor u v) k=bf u k+bf v k := by
  change (if (u ^^^ v).testBit k then (1:ZMod 2) else 0) =
    (if u.testBit k then 1 else 0) + (if v.testBit k then 1 else 0)
  rw [Nat.testBit_xor]
  generalize u.testBit k = x
  generalize v.testBit k = y
  cases x <;> cases y <;> decide

private theorem bf_fold {r : ℕ} (f : Fin r → ℕ) (k : ℕ) :
    bf ((List.ofFn f).foldr Nat.xor 0) k=∑ t, bf (f t) k := by
  induction r with
  | zero => simp [bf]
  | succ r ih =>
    rw [List.ofFn_succ,List.foldr_cons,bf_xor,Fin.sum_univ_succ,ih]

def arm {a b c r : ℕ} (X Y Z B : Tree) (i : Fin a) (j : Fin b) (k : Fin c)
    (t : Fin r) : ℕ :=
  Nat.xor
    (Nat.xor
      (if (Y.at t).testBit j && (Z.at t).testBit k then B.at (colId a b c r (t,.inl i)) else 0)
      (if (X.at t).testBit i && (Z.at t).testBit k then B.at (colId a b c r (t,.inr (.inl j))) else 0))
    (if (X.at t).testBit i && (Y.at t).testBit j then B.at (colId a b c r (t,.inr (.inr k))) else 0)

def wide (a b c r : ℕ) (X Y Z B : Tree) (i : Fin a) (j : Fin b) (k : Fin c) : ℕ :=
  (List.ofFn (fun t : Fin r => arm X Y Z B i j k t)).foldr Nat.xor 0

def checkRow (a b c r : ℕ) (X Y Z B : Tree) (u : Fin (a*(b*c))) : Bool :=
  let q := (rowId a b c).symm u
  wide a b c r X Y Z B q.1 q.2.1 q.2.2 == 2^u.val

def response {a b c r : ℕ} (B : Tree) : Matrix (ArmIndex a b c r) (TensorIndex a b c) (ZMod 2) :=
  fun p l => bf (B.at (colId a b c r p)) (rowId a b c l)

private theorem arm_bf {a b c r : ℕ} (X Y Z B : Tree) (i : Fin a) (j : Fin b) (k : Fin c)
    (t : Fin r) (l : TensorIndex a b c) :
    bf (arm X Y Z B i j k t) (rowId a b c l) =
      bf (Y.at t) j * bf (Z.at t) k * response B (t,.inl i) l +
      bf (X.at t) i * bf (Z.at t) k * response B (t,.inr (.inl j)) l +
      bf (X.at t) i * bf (Y.at t) j * response B (t,.inr (.inr k)) l := by
  simp only [arm,bf_xor,response]
  rcases hx : (X.at t).testBit i with _|_ <;>
  rcases hy : (Y.at t).testBit j with _|_ <;>
  rcases hz : (Z.at t).testBit k with _|_ <;>
  simp [bf,hx,hy,hz]

theorem grid_of_xor {a b c r : ℕ} (hsize : 2≤2*(a*b*c)+1) (X Y Z B : Tree)
    (hrows : ∀ q : Fin (a*(b*c)), checkRow a b c r X Y Z B q = true) :
    GridSpan a b c r := by
  let _ : Fact (1 < (2 : ℕ)) := ⟨by decide⟩
  refine grid_of_mod_tangent_of_modulus_le (p:=2) hsize
    (fun t i => bf (X.at t) i) (fun t j => bf (Y.at t) j) (fun t k => bf (Z.at t) k) ?_
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨response B, ?_⟩
  ext ⟨i,j,k⟩ l
  change (tangentMatrix _ _ _).mulVec (fun s => response B s l) (i,j,k) =
    (1 : Matrix (TensorIndex a b c) (TensorIndex a b c) (ZMod 2)) (i,j,k) l
  rw [tangentMatrix_action,Matrix.one_apply]
  have hv := eq_of_beq (hrows (rowId a b c (i,j,k)))
  change (let q := (rowId a b c).symm (rowId a b c (i,j,k))
    wide a b c r X Y Z B q.1 q.2.1 q.2.2 = 2^(rowId a b c (i,j,k)).val) at hv
  simp only [Equiv.symm_apply_apply] at hv
  calc
    _ = bf (wide a b c r X Y Z B i j k) (rowId a b c l) := by
      rw [wide,bf_fold]
      apply Finset.sum_congr rfl
      intro t _
      rw [arm_bf X Y Z B i j k t l]
      ring
    _ = _ := by
      rw [hv,bf,Nat.testBit_two_pow]
      simp only [Fin.val_inj,(rowId a b c).injective.eq_iff,decide_eq_true_eq]

#print axioms grid_of_xor
end RectangularH3.SparseTangentXor0258
