import EvenDivisorMarkedMoment1302
namespace RectangularH3.EvenDivisor
/-- The actual residual parameters after §6.157, with the two-condition
budget in §6.160.  The full-partner case is removed using the original
l ≤ (s−1)m, not a fabricated strict margin. -/
theorem even_divisor_residual_budget1302 (s m k D ell : ℕ)
    (hs:2≤s) (hk:3≤k)
    (hell:ell≤(s-1)*m)
    (h23:k*ell≤m*(D+2*(s-1))) :
    let w0 := min (s-1) (D/(k-2))
    let f := w0*(k-2)
    f≤D ∧ (ell≤w0*m ∨
      (w0<s-1 ∧ 2≤D-f+2 ∧ D-f+2≤k ∧
       k*(ell-w0*m)≤m*(D-f+2)+2*((s-w0-2)*m))) := by
  dsimp only
  set w := min (s-1) (D/(k-2))
  let f := w*(k-2)
  have hw : w≤D/(k-2) := min_le_right _ _
  have hf : f≤D := le_trans (Nat.mul_le_mul_right _ hw) (Nat.div_mul_le_self _ _)
  refine ⟨hf,?_⟩
  by_cases he : ell≤w*m
  · exact Or.inl he
  · right
    have hws : w<s-1 := by
      have hh : w≤s-1 := min_le_left _ _
      by_contra! hn
      have h : w=s-1 := by omega
      exact he (h ▸ hell)
    have hdiv : w=D/(k-2) := by
      have h : D/(k-2)<s-1 := by
        by_contra! hn
        have heq : w=s-1 := min_eq_left hn
        omega
      exact min_eq_right (by omega)
    have hmod : D-f<k-2 := by
      have h : D%(k-2)+(k-2)*(D/(k-2))=D := Nat.mod_add_div _ _
      have hlt := Nat.mod_lt D (by omega : 0<k-2)
      dsimp [f]
      rw [hdiv,mul_comm]
      omega
    refine ⟨hws,by omega,by omega,?_⟩
    have hℓ : ell=(ell-w*m)+w*m := by omega
    have hD : D=(D-f)+w*(k-2) := by dsimp [f] at *; omega
    have hS : s-1=(s-w-2)+w+1 := by omega
    have hk' : k=(k-2)+2 := by omega
    have heq : m*(D+2*(s-1)) =
       k*(w*m)+m*(D-f+2)+2*((s-w-2)*m) := by
      calc
        _=m*((D-f)+w*(k-2)+2*((s-w-2)+w+1)) := by
          conv_lhs => rw [hD,hS]
        _=_ := by
          rw [show k*(w*m)=((k-2)+2)*(w*m) by conv_lhs => rw [hk']]
          ring
    have hL : k*ell=k*(ell-w*m)+k*(w*m) := by
      conv_lhs => rw [hℓ,Nat.mul_add]
    rw [heq,hL] at h23
    have hh : k*(w*m)+k*(ell-w*m)≤k*(w*m)+(m*(D-f+2)+2*((s-w-2)*m)) := by
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h23
    exact Nat.le_of_add_le_add_left hh
#print axioms even_divisor_residual_budget1302
end RectangularH3.EvenDivisor
