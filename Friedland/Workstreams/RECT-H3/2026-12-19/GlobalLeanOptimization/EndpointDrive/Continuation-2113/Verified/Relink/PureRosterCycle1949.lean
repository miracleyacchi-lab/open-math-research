import PureNumericRoster1858
import ThirdAllocationArithmeticBridgeNext
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
theorem pure_single_class_add_two1949 {a b c r : ℕ}
    (h : PureNumericRoster1858 a b c r) (hk : h.k=1) (i : Fin a) :
    h.M (finRotate a (finRotate a i)) = h.M i := by
  have hd : h.d (finRotate a i) = h.d i := by
    apply Fin.ext
    have h1 := (h.d (finRotate a i)).isLt
    have h2 := (h.d i).isLt
    omega
  have hh (j : Fin a) : h.M j+h.M (finRotate a j) = h.w (h.d j)+b := by
    have hw := h.weights j
    have hf : b≤h.M j+h.M (finRotate a j) := by
      simpa only [Equiv.symm_apply_apply,Nat.add_comm] using h.full (finRotate a j)
    omega
  have h0 := hh i
  have h1 := hh (finRotate a i)
  rw [hd] at h1
  omega

theorem pure_odd_single_class_constant1949 {a b c r : ℕ}
    (h : PureNumericRoster1858 a b c r) (hk : h.k=1) (haodd : a%2=1) :
    ∃ m : ℕ, ∀ i : Fin a, h.M i=m := by
  have ha := h.ha
  let pos (n : ℕ) : Fin a := ⟨n%a, Nat.mod_lt _ (by omega)⟩
  let f (n : ℕ) := h.M (pos n)
  have hpos (n : ℕ) : finRotate a (pos n) = pos (n+1) := by
    apply Fin.ext
    rw [allocRotateValue_next (by omega : 3≤a)]
    change ((n%a)+1)%a = (n+1)%a
    exact Nat.mod_add_mod n a 1
  have htwo (n : ℕ) : f (n+2)=f n := by
    have hh := pure_single_class_add_two1949 h hk (pos n)
    rw [hpos n,hpos (n+1)] at hh
    exact hh
  have hperiod (n : ℕ) : f (n+a)=f n := by
    have hp : pos (n+a)=pos n := Fin.ext (by
      change (n+a)%a=n%a
      rw [Nat.add_mod n a a,Nat.mod_self,Nat.add_zero,Nat.mod_mod])
    exact congrArg h.M hp
  have heven (n t : ℕ) : f (n+2*t)=f n := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show n+2*(t+1)=n+2*t+2 by omega,htwo,ih]
  have hnext (n : ℕ) : f (n+1)=f n := by
    have hh := heven n (a/2+1)
    rw [show n+2*(a/2+1)=n+1+a by omega,hperiod (n+1)] at hh
    exact hh
  have hall (n : ℕ) : f n = f 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hnext n).trans ih
  refine ⟨f 0,fun i => ?_⟩
  have hp : pos i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact (congrArg h.M hp).symm.trans (hall i.val)
#print axioms pure_single_class_add_two1949
#print axioms pure_odd_single_class_constant1949
end RectangularH3.EarlyTransport46
