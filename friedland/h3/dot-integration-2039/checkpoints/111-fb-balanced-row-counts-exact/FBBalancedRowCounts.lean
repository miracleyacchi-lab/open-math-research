import FBPlanRowAttainment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/- Deterministic balanced row heights and payments for an integer Plan.
The distinguished row is zero; ordinary rows are sorted high-first. This is
pure exact Nat/Fin arithmetic, not a point scan or new original guard. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

def balancedSpread (n S:ℕ) (i:Fin n):ℕ := S/n+(if i.val<S%n then 1 else 0)

theorem balancedSpread_sum (n S:ℕ) (hn:0<n) : (∑i,balancedSpread n S i)=S := by
  have em:(∑ i:Fin n,if i.val<S%n then (1:ℕ) else 0)=S%n:=by
    let f:ℕ→ℕ:=fun i=>if i<S%n then 1 else 0
    have heq (g:ℕ→ℕ):(∑i:Fin n,g i.val)=∑i∈range n,g i:=by
      rw [Fin.sum_univ_eq_sum_range]
    change (∑i:Fin n,f i.val)=S%n
    rw [heq f]
    dsimp only [f]
    rw [←Finset.sum_filter]
    have eq:(range n).filter (fun i=>i<S%n)=range (S%n):=by
      ext i
      simp only [mem_filter,mem_range]
      have hr:=Nat.mod_lt S hn
      omega
    rw [eq];simp
  calc
    _=n*(S/n)+S%n:=by
      unfold balancedSpread
      rw [Finset.sum_add_distrib,em]
      simp
    _=S:=by have h:=Nat.mod_add_div S n;omega

theorem balancedSpread_le (n S cap:ℕ) (hn:0<n) (hS:S≤n*cap) (i:Fin n) :
    balancedSpread n S i≤cap := by
  have h:=Nat.mod_add_div S n
  have qle:S/n≤cap:=Nat.le_of_mul_le_mul_left (by omega : n*(S/n)≤n*cap) hn
  unfold balancedSpread
  by_cases hi:i.val<S%n
  · have qlt:S/n<cap:=by
      by_contra bad
      have mul:=Nat.mul_le_mul_left n (by omega : cap≤S/n)
      omega
    simpa [hi] using Nat.succ_le_of_lt qlt
  · simpa [hi] using qle

theorem balancedSpread_pos (n S:ℕ) (hn:0<n) (hS:n≤S) (i:Fin n) :
    0<balancedSpread n S i := by
  have lo:1≤S/n:=(Nat.le_div_iff_mul_le hn).mpr (by simpa using hS)
  unfold balancedSpread
  omega

/-- All balanced digits are at least the paid uniform lower bound. -/
theorem balancedSpread_ge (n S lo:ℕ) (hn:0<n) (hS:n*lo≤S) (i:Fin n) :
    lo≤balancedSpread n S i := by
  have h:lo≤S/n:=(Nat.le_div_iff_mul_le hn).mpr (by simpa [Nat.mul_comm] using hS)
  unfold balancedSpread
  omega

/-- Distinguished first row, then the balanced ordinary rows. -/
def balancedRest (n S head:ℕ):Fin (n+1)→ℕ := Fin.cases head (balancedSpread n S)

@[simp] theorem balancedRest_zero (n S head:ℕ) : balancedRest n S head 0=head := by
  simp [balancedRest]

@[simp] theorem balancedRest_succ (n S head:ℕ) (i:Fin n) :
    balancedRest n S head i.succ=balancedSpread n S i := by simp [balancedRest]

theorem balancedRest_sum (n S head:ℕ) (hn:0<n) :
    (∑i,balancedRest n S head i)=head+S := by
  rw [Fin.sum_univ_succ]
  simp only [balancedRest_zero,balancedRest_succ,balancedSpread_sum n S hn]

theorem balancedRest_le (n S head cap:ℕ) (hn:0<n) (hs:S≤n*cap) (hh:head≤cap) (i:Fin (n+1)) :
    balancedRest n S head i≤cap := by
  refine Fin.cases ?_ (fun k=>?_) i
  · simpa only [balancedRest_zero] using hh
  · simpa only [balancedRest_succ] using balancedSpread_le n S cap hn hs k

theorem balancedRest_pos (n S head:ℕ) (hn:0<n) (hs:n≤S) (hh:0<head) (i:Fin (n+1)) :
    0<balancedRest n S head i := by
  refine Fin.cases ?_ (fun k=>?_) i
  · simpa only [balancedRest_zero] using hh
  · simpa only [balancedRest_succ] using balancedSpread_pos n S hn hs k

theorem rowCeil_le_from_mul (T b k:ℕ) (hb:0<b) (h:T≤b*k) : rowCeil T b≤k := by
  apply Nat.le_of_lt_succ
  unfold rowCeil
  apply (Nat.div_lt_iff_lt_mul hb).mpr
  rw [Nat.succ_mul,Nat.mul_comm k b]
  omega

/-- The first height is the true ceiling of total mass/(n+1). The rest of
the mass is distributed in ordinary rows with exact floor/ceiling counts. -/
def balancedHeightRows (n T:ℕ):Fin (n+1)→ℕ :=
  balancedRest n (T-rowCeil T (n+1)) (rowCeil T (n+1))

theorem balancedHeightRows_spec (n T:ℕ) (hn:0<n) (hT:n+1≤T) :
    balancedHeightRows n T 0=rowCeil T (n+1) ∧
    (∑i,balancedHeightRows n T i)=T ∧
    ∀i,0<balancedHeightRows n T i ∧ balancedHeightRows n T i≤balancedHeightRows n T 0 := by
  let d:=rowCeil T (n+1)
  have pay:n≤n*(T-n):=by
    simpa using Nat.mul_le_mul_left n (by omega : 1≤T-n)
  have cover:T≤(n+1)*(T-n):=by rw [Nat.add_mul,Nat.one_mul];omega
  have dlo:d≤T-n:=rowCeil_le_from_mul T (n+1) (T-n) (by omega) cover
  have big:T≤(n+1)*d:=rowCeil_spec T (n+1) (by omega)
  have hd:0<d:=by
    by_contra bad
    have dz:d=0:=by omega
    rw [dz,Nat.mul_zero] at big
    omega
  have room:n≤T-d:=by omega
  have cap:T-d≤n*d:=by rw [Nat.succ_mul] at big;omega
  unfold balancedHeightRows
  refine ⟨balancedRest_zero _ _ _,?_,?_⟩
  · change (∑i,balancedRest n (T-d) d i)=T
    rw [balancedRest_sum n (T-d) d hn]
    omega
  · intro i
    change 0<balancedRest n (T-d) d i ∧ balancedRest n (T-d) d i≤balancedRest n (T-d) d 0
    rw [balancedRest_zero]
    exact ⟨balancedRest_pos n (T-d) d hn room hd i,balancedRest_le n (T-d) d d hn cap le_rfl i⟩

/-- Exact j² payment, no paid assignment on the distinguished row. -/
def balancedPaymentRows (n j:ℕ):Fin (n+1)→ℕ := balancedRest n (j*j) 0

theorem balancedPaymentRows_spec (n j:ℕ) (hn:0<n) (hj:j≤n) :
    balancedPaymentRows n j 0=0 ∧ (∑i,balancedPaymentRows n j i)=j*j ∧ ∀i,balancedPaymentRows n j i≤j := by
  have cap:j*j≤n*j:=Nat.mul_le_mul_right j hj
  unfold balancedPaymentRows
  refine ⟨balancedRest_zero _ _ _,?_,?_⟩
  · rw [balancedRest_sum n (j*j) 0 hn,Nat.zero_add]
  · intro i
    exact balancedRest_le n (j*j) 0 j hn cap (Nat.zero_le _) i
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.balancedSpread_sum
#print axioms RectangularH3.DotFBWeighted.balancedSpread_le
#print axioms RectangularH3.DotFBWeighted.balancedSpread_pos
#print axioms RectangularH3.DotFBWeighted.balancedSpread_ge
#print axioms RectangularH3.DotFBWeighted.balancedRest_sum
#print axioms RectangularH3.DotFBWeighted.rowCeil_le_from_mul
#print axioms RectangularH3.DotFBWeighted.balancedHeightRows_spec
#print axioms RectangularH3.DotFBWeighted.balancedPaymentRows_spec
