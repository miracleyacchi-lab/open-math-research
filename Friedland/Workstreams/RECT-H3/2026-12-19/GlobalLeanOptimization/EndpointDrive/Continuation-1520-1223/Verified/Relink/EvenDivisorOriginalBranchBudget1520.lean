import EvenDivisorBudgetActual1405
import EvenDivisorLineArithmetic1405
namespace RectangularH3.EvenDivisor

/-- Exact arithmetic of §§6.155, 6.158 and 6.160 for the k≥3 branch.
The original ceiling constraints imply the genuine residual tail
budget; all earlier fully killed partners are counted only once. -/
theorem original_marked_tail_budget1520 (s B c L m r:ℕ)
    (hs:3≤s) (hB:5≤B) (hL:L=2*s+B-2) (hc:L<c)
    (hstrict:c+L<2*s*B) (hr:r=s*m)
    (hceil:2*s*B*c≤r*(L+c)) (hprev:(r-1)*(L+c)<2*s*B*c)
    (hk:3≤2*B-m) :
    let D:=m-B
    let k:=2*B-m
    let ell:=c-m
    let w:=min (s-1) (D/(k-2))
    let f:=w*(k-2)
    k<B ∧ m=k+2*D ∧ f≤D ∧
    (ell≤w*m ∨
      (w<s-1 ∧ 0<ell-w*m ∧ 2≤D-f+2 ∧ D-f+2≤k ∧
       k*(ell-w*m)≤m*(D-f+2)+2*((s-w-2)*m) ∧
       ((s-w-2)*m=0 ∨ ell-w*m+(k-1)/2≤m+(s-w-2)*m))) := by
  dsimp only
  obtain ⟨hBm,h2Bm,hmc,hrc,hm,hL',hell0,hell,h23⟩:=
    even_divisor_original_budget1405 s B c L m r hs hB hL hc hstrict hr hceil hprev
  let D:=m-B
  let k:=2*B-m
  let ell:=c-m
  let w:=min (s-1) (D/(k-2))
  let f:=w*(k-2)
  change k<B ∧ m=k+2*D ∧ f≤D ∧
    (ell≤w*m ∨ (w<s-1 ∧ 0<ell-w*m ∧ 2≤D-f+2 ∧ D-f+2≤k ∧
      k*(ell-w*m)≤m*(D-f+2)+2*((s-w-2)*m) ∧
      ((s-w-2)*m=0 ∨ ell-w*m+(k-1)/2≤m+(s-w-2)*m))) 
  have hkB:k<B:=by dsimp [k];omega
  have hBudget:=even_divisor_residual_budget1302 s m k D ell (by omega) hk hell h23
  change f≤D ∧ (ell≤w*m ∨ (w<s-1 ∧ 2≤D-f+2 ∧ D-f+2≤k ∧
    k*(ell-w*m)≤m*(D-f+2)+2*((s-w-2)*m))) at hBudget
  refine ⟨hkB,hm,hBudget.1,?_⟩
  rcases hBudget.2 with h|⟨hw,hlo,hhi,hbudget⟩
  · exact Or.inl h
  · by_cases he:ell≤w*m
    · exact Or.inl he
    · right
      refine ⟨hw,Nat.sub_pos_of_lt (Nat.lt_of_not_ge he),hlo,hhi,hbudget,?_⟩
      by_cases hN:(s-w-2)*m=0
      · exact Or.inl hN
      · right
        have hw':w<s-2:=by
          by_contra! h
          have heq:s-w-2=0:=by omega
          simp [heq] at hN
        exact residual_line_budget1405 s m k D ell L (by omega) hk hm hL' hell h23 hw' (Nat.lt_of_not_ge he)
#print axioms original_marked_tail_budget1520
end RectangularH3.EvenDivisor
