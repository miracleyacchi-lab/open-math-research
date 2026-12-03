import Std

/-! Exact excess of supply on all ancestors of a terminal. The input is
an arbitrary matrix of multiplicities, not an exploration order. -/
namespace Erdos1052.SupplierCount

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem total_congr (f g : Nat → Nat) (n : Nat)
    (same : ∀ i, i < n → f i=g i) : total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => same i (by omega)),same n (by omega)]

private theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; ac_rfl

private theorem total_zero (n : Nat) : total (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

private theorem total_ones (n : Nat) : total (fun _ => 1) n=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

theorem total_swap (e : Nat → Nat → Nat) (m n : Nat) :
    total (fun j => total (fun i => e i j) m) n =
    total (fun i => total (e i) n) m := by
  induction m with
  | zero => exact total_zero n
  | succ m ih =>
    change total (fun j => total (fun i => e i j) m+e m j) n =
      total (fun i => total (e i) n) m + total (e m) n
    rw [total_add,ih]

private theorem indicator_sum (n z : Nat) :
    total (fun i => if i=z then 1 else 0) n = if z<n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,ih]
    split <;> split <;> split <;> omega

private theorem complement_sum (n z : Nat) (hz : z<n) :
    total (fun i => if i=z then 0 else 1) n + 1 = n := by
  have pair : total (fun i => (if i=z then 0 else 1)+(if i=z then 1 else 0)) n=n := by
    calc
      _ = total (fun _ => 1) n := total_congr _ _ n (fun i _ => by split <;> simp_all)
      _ = n := total_ones n
  rw [total_add, indicator_sum n z, if_pos hz] at pair
  exact pair

/-- Sources may repeat, and several parents or one parent with multiplicity
may supply a vertex. For each vertex, c is its incoming multiplicity including
the external sources, and d is its outgoing multiplicity within the cut.
Exactly one vertex z is a terminal; all other vertices have at least one
outgoing occurrence. The algebraic identity counts every surplus once. -/
theorem ancestorSupply (n z : Nat) (source c d : Nat → Nat) (edge : Nat → Nat → Nat)
    (hz : z<n) (inflow : ∀ j, j<n → c j=source j+total (fun i => edge i j) n)
    (outflow : ∀ i, i<n → d i=total (edge i) n)
    (supplied : ∀ j, j<n → 0<c j)
    (terminal : d z=0) (others : ∀ i, i<n → i≠z → 0<d i) :
    total (fun j => c j-1) n+1 = total source n + total (fun i => d i-1) n := by
  have ci : total c n = total source n + total d n := by
    calc
      _ = total (fun j => source j+total (fun i => edge i j) n) n :=
        total_congr _ _ n inflow
      _ = total source n + total (fun i => total (edge i) n) n := by
        rw [total_add,total_swap]
      _ = _ := congrArg (total source n+·) (total_congr _ _ n (fun i hi => (outflow i hi).symm))
  have cs : total c n = total (fun j => c j-1) n + n := by
    calc
      _ = total (fun j => (c j-1)+1) n :=
        total_congr _ _ n (fun j hj => by have h := supplied j hj; omega)
      _ = _ := by rw [total_add,total_ones]
  have ds : total d n = total (fun i => d i-1) n +
      total (fun i => if i=z then 0 else 1) n := by
    calc
      _ = total (fun i => (d i-1)+(if i=z then 0 else 1)) n := by
        apply total_congr
        intro i hi
        split
        next equal => simp [equal,terminal]
        next different => have h := others i hi different; omega
      _ = _ := total_add _ _ _
  have miss := complement_sum n z hz
  omega

/-- Lower bound for excess supplied multiplicity produced by converging
source occurrences. The number of roots is counted with multiplicity. -/
theorem rootBound (n z : Nat) (src c d : Nat → Nat) (edge : Nat → Nat → Nat)
    (hz : z<n) (inflow : ∀ j, j<n → c j=src j+total (fun i => edge i j) n)
    (outflow : ∀ i, i<n → d i=total (edge i) n)
    (supplied : ∀ j, j<n → 0<c j)
    (terminal : d z=0) (others : ∀ i, i<n → i≠z → 0<d i) :
    total src n ≤ total (fun j => c j-1) n+1 := by
  have id := ancestorSupply n z src c d edge hz inflow outflow supplied terminal others
  omega

#print axioms total_swap
#print axioms ancestorSupply
#print axioms rootBound
end Erdos1052.SupplierCount
