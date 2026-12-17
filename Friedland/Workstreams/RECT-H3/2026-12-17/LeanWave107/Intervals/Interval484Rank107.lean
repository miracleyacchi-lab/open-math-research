import EarlyThirdRankSurplus100

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Exact ceiling remainder on a whole width interval. The quadratic terms
cancel symbolically; no table of ranks on the interval is used. -/
theorem interval484_surplus107 {m : Nat} (hu : m≤765) :
    (765-m)+23*(2*m)*(23+2*m+1)=(23*m+17)*(2*23+2*(2*m)-1) := by
  have hc : 23+2*m+1=2*m+24 := by omega
  have hd : 2*23+2*(2*m)-1=4*m+45 := by omega
  rw [hc,hd]
  have h : (23*m+17)*(4*m+45)+m=23*(2*m)*(2*m+24)+765 := by ring
  omega

theorem interval484_rank107 {m : Nat} (hl : 282≤m) (hu : m≤765) :
    expected 23 (2*m) (23+2*m+1) = 23*m+17 := by
  let D := 2*23+2*(2*m)-1
  let r := 23*m+17
  let N := 23*(2*m)*(23+2*m+1)
  have hD : 0<D := by dsimp [D]; omega
  have hs : (765-m)+N=r*D := interval484_surplus107 hu
  have hlt : D*(r-1)<N := by
    have hd : D*(r-1)+D=D*r := by
      rw [← Nat.mul_succ]
      have h : (r-1).succ=r := by dsimp [r]
      rw [h]
    have hd' : D*r=r*D := by ac_rfl
    have hs' : 765-m<D := by dsimp [D]; omega
    omega
  have hle : N≤D*r := by rw [Nat.mul_comm D r]; omega
  have hden : 23+2*m+(23+2*m+1)-2=D := by dsimp [D]; omega
  change N ⌈/⌉ (23+2*m+(23+2*m+1)-2)=r
  rw [hden]
  refine le_antisymm ((ceilDiv_le_iff_le_mul hD).2 hle) ?_
  by_contra! hb
  have hbad := (ceilDiv_le_iff_le_mul hD).1 (show N ⌈/⌉ D ≤ r-1 by omega)
  omega

#print axioms interval484_surplus107
#print axioms interval484_rank107
end RectangularH3.EarlyTransport46
