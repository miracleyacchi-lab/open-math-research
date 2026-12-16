import WidePencil32
import WideDual32
import WidePureTail31

/-! A denominator-free pure tail when the residual count D is q+1.
Unlike the low-denominator tables this is an explicit linear construction. -/
namespace RectangularH3.Wide29
open Split26
variable {a q d c p y : ℕ}

/-- True pure tangent arms: d+1 copies of the B arm, and 2q−1
copies of the C arm. The projection at the shared last label is
essential. In particular the result applies to the square d=q. -/
theorem chain_chart (hq : 0<q) (hd : d≤q) :
    NatRealized 3 q d 0 0 (d+1) (q+(q-1)) := by
  have H := Chain.pure_from_dual Chain.rowX Chain.rowZ Chain.colX Chain.colY
    (Chain.pencil_zero hq hd)
  exact realized_relabel (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)
    finSumFinEquiv.symm finSumFinEquiv.symm H

private theorem full_row (q d : ℕ) : NatRealized 1 q d 0 0 0 q := by
  induction d with
  | zero => exact emptyC ..
  | succ d ih =>
    have h : NatRealized 1 q 1 0 0 0 q := pure_one (by simp)
    exact pure_join ih h

theorem chain_padded (hq : 0<q) (hd : d≤q) (ha : 3≤a)
    (hp : q+1+p=q*a) : NatRealized a q d 0 0 (d+1) p := by
  have h (i : ℕ) : NatRealized (3+i) q d 0 0 (d+1) ((q+(q-1))+q*i) := by
    induction i with
    | zero => simpa using chain_chart hq hd
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
      have H := pure_stack ih (full_row q d)
      exact H
  have H := h (a-3)
  have he : q*(a-3)+q*3=q*a := by
    rw [← Nat.mul_add,Nat.sub_add_cancel ha]
  rwa [show 3+(a-3)=a by omega,show q+(q-1)+q*(a-3)=p by omega] at H

/-- The sharp integer arm budget is sufficient for an arbitrary
number of coordinates. This does not assume q≤3 or primality of q. -/
theorem all_tail (hq : 0<q) (ha : 3≤a)
    (hp : q+1+p=q*a) (hc : (q+1)*c≤q*y) :
    NatRealized a q c 0 0 y p := by
  let k := c/q
  let i := c%q
  have hi : i<q := Nat.mod_lt _ hq
  have he : c=q*k+i := (Nat.div_add_mod _ _).symm
  have hx : q*((q+1)*k)+(q+1)*i ≤ q*y := by
    calc
      _ = (q+1)*(q*k+i) := by ring
      _ ≤ _ := by rw [←he]; exact hc
  have hk : (q+1)*k≤y := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_right _ ((q+1)*i)).trans hx) hq
  have hx' : (q+1)*i ≤ q*(y-(q+1)*k) := by rw [Nat.mul_sub]; omega
  have tail : NatRealized a q i 0 0 (y-(q+1)*k) p := by
    by_cases h0 : i=0
    · rw [h0]; exact emptyC ..
    have hY : i+1≤y-(q+1)*k := by
      by_contra! h
      have h' := Nat.mul_le_mul_left q (show y-(q+1)*k ≤ i by omega)
      rw [Nat.add_mul,Nat.one_mul] at hx'
      omega
    exact realized_ab (extraX (realized_ab (chain_padded hq hi.le ha hp)) hY)
  have H := pure_join (pure_blocks (chain_padded hq le_rfl ha hp) k) tail
  rwa [←he,Nat.add_sub_of_le hk] at H

#print axioms chain_chart
#print axioms chain_padded
#print axioms all_tail
end RectangularH3.Wide29
