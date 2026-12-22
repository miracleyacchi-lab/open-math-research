import StarProjectedPacked0338

namespace RectangularH3.StarBlocks0338
open Packed5 SparseTangentPacked2033

/-- Equivalent radix conversion, reading the already shortened word.
This implements exactly the existing packed certificate, with no change
to the actual matrix or to the soundness hypotheses. -/
def widenWord (step base : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,w => w % base +8192*widenWord step base n (w >>> step)

theorem widenWord_eq_pack (step base n w : ℕ) :
    widenWord step base n w = pack 8192 n (fun j => (w >>> (step*j)) % base) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [widenWord,pack,ih]
    have he : (fun j : ℕ => ((w >>> step) >>> (step*j)) % base) =
        (fun j : ℕ => (w >>> (step*(j+1))) % base) := by
      funext j
      rw [←Nat.shiftRight_add,Nat.mul_add,Nat.mul_one,Nat.add_comm step]
    rw [he]
    simp

theorem wide_input_fast (B W : Tree) (n p : ℕ)
    (h : W.at p=widenWord 3 8 n (B.at p)) :
    W.at p=pack 8192 n (entry B p) := by
  rw [h,widenWord_eq_pack]
  rfl

theorem pack_diag (n u : ℕ) (hu : u<n) :
    pack 8192 n (fun j=>if u=j then 1 else 0)=8192^u := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    cases u with
    | zero =>
      rw [pack]
      have he : (fun j : ℕ => if (0 : ℕ)=j+1 then 1 else 0)=(fun _ => 0) := by
        funext j
        simp
      rw [he,pack_const_zero]
      simp
    | succ u =>
      have h : u<n := by omega
      rw [pack]
      have he : (fun j : ℕ => if u+1=j+1 then 1 else 0)=(fun j=>if u=j then 1 else 0) := by
        funext j
        simp
      change (if u+1=0 then 1 else 0)+8192*pack 8192 n (fun j : ℕ=>if u+1=j+1 then 1 else 0)=8192^(u+1)
      rw [he,ih u h,Nat.pow_succ]
      simp [Nat.mul_comm]

/-- Sum in index order without constructing a Finset. -/
def sumFinNat : (r : ℕ) → (Fin r → ℕ) → ℕ
  | 0,_ => 0
  | r+1,f => f 0 + sumFinNat r (fun t => f t.succ)

theorem sumFinNat_eq_sum (r : ℕ) (f : Fin r → ℕ) :
    sumFinNat r f = ∑ t : Fin r, f t := by
  induction r with
  | zero => simp [sumFinNat]
  | succ r ih => rw [sumFinNat,Fin.sum_univ_succ,ih]

def wideFast (a b c r : ℕ) (X Y Z W : Tree)
    (i : Fin a) (j : Fin b) (k : Fin c) : ℕ :=
  sumFinNat r (arm X Y Z W.at i j k)

theorem wideFast_eq (a b c r : ℕ) (X Y Z W : Tree)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    wideFast a b c r X Y Z W i j k=wide a b c r X Y Z W i j k := by
  rw [wideFast,wide,sumFinNat_eq_sum]

def projCheckFast {a b c r n : ℕ} (row : Fin n → TensorIndex a b c)
    (X Y Z W Q : Tree) (u : Fin n) : Bool :=
  let q := row u
  wideFast a b c r X Y Z W q.1 q.2.1 q.2.2 ==
    8192^u.val + 5*widenWord 10 1024 n (Q.at u)

theorem projCheckFast_sound {a b c r n : ℕ} (row : Fin n → TensorIndex a b c)
    (X Y Z W Q : Tree) (u : Fin n)
    (h : projCheckFast (r:=r) row X Y Z W Q u=true) :
    projCheck (r:=r) row X Y Z W Q u=true := by
  unfold projCheckFast at h
  unfold projCheck
  unfold rhs
  rw [pack_add,pack_mul,pack_diag n u u.isLt,←widenWord_eq_pack]
  dsimp only at h ⊢
  rw [←wideFast_eq]
  exact h

#print axioms wide_input_fast
#print axioms projCheckFast_sound
end RectangularH3.StarBlocks0338
