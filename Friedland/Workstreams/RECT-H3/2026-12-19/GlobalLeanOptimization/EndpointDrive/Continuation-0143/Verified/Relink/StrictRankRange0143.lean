import DeficitRoute0013
namespace RectangularH3
open scoped Nat
theorem strict_rank_range0143 {a b c : Nat} (hs : Strict a b c) :
    0<expected a b c ∧ expected a b c<a*b := by
  have ha:=hs.first
  have hb:=hs.ordered₁
  have hc:=hs.ordered₂
  have hU:=hs.upper
  have hUa : Upper a b≤a*b := by unfold Upper; exact Nat.mul_le_mul (by omega) (by omega)
  have hcab : c≤a*b-1 := by omega
  have hAB : 0<a*b := Nat.mul_pos (by omega) (by omega)
  have hC : 0<c := by omega
  have hN : 0<a*b*c := Nat.mul_pos hAB hC
  have hL : 1≤L a b := by unfold L;omega
  have hden : a+b+c-2=L a b+c := by unfold L;omega
  have hd : 0<L a b+c := by omega
  have hcap : c≤L a b*(a*b-1) := hcab.trans (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (a*b-1) hL)
  have hfactor : a*b*c=(a*b-1)*c+c := by
    conv_lhs => rw [show a*b=(a*b-1)+1 by omega,Nat.add_mul,Nat.one_mul]
  have hsplit : (L a b+c)*(a*b-1)=L a b*(a*b-1)+(a*b-1)*c := by ring
  unfold expected
  rw [hden]
  constructor
  · by_contra! hz
    have hh := (_root_.ceilDiv_le_iff_le_mul hd).mp hz
    simp only [Nat.mul_zero] at hh
    omega
  · have hh : a*b*c≤(L a b+c)*(a*b-1) := by rw [hfactor,hsplit];omega
    have := (_root_.ceilDiv_le_iff_le_mul hd).mpr hh
    omega
#print axioms strict_rank_range0143
end RectangularH3
