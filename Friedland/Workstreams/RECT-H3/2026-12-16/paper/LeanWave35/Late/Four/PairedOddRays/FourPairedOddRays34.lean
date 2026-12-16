import WideRays33
import OddParams29

namespace RectangularH3.Four.Bins.Shape.Opposite.Asym

/-- Every odd price width at least three has infinitely many strict
members in the Paired branch. Use the actual sparse prices, not paired
conormal detection, to obtain the witness. -/
theorem odd_paired_rays34 (s j : ℕ) (hj : 1≤j) :
    let t := 2*s+3
    let p := 6*s+7
    let k₀ := (t+2)*(2*j)+1
    let b := t*k₀
    let c := p*(t*(2*j)+1)
    Strict 4 b c ∧ Paired b c ∧ GridSpan 4 b c (expected 4 b c) := by
  intro t p k₀ b c
  have H := Wide29.perfect_rays (m:=2) (by omega) (2*s+1) (2*j-1)
  have ht : (2*s+1)+2=t := rfl
  have hp : (2+1)*((2*s+1)+1)+1=p := by dsimp [p]; omega
  have hj' : 2*j-1+1=2*j := by omega
  dsimp only at H
  rw [ht,hp,hj'] at H
  obtain ⟨hs,hr,_,hg⟩ := H
  let n := (t+2)*j
  let m := p*n+3*s+3
  let D := (2*s+1)*n+s
  let k := (t+2)*n+s+2
  let l := p*(2*s+1)*j+3*s+3
  have hB : b=k+D+1 := by dsimp [b,k,D,k₀,n,t];ring
  have hM : m=b+D := by dsimp [m,b,D,k₀,n,p,t];ring
  have hC : c=m+1+l := by dsimp [c,m,l,n,p,t];ring
  have hR : p*k₀=2*m+1 := by dsimp [k₀,m,n,p,t];ring
  have hK : D+2≤k := by
    have e : k=D+2+4*n := by dsimp [k,D,t];ring
    omega
  have hL : l≤m := by
    have e : m=l+4*p*j := by dsimp [m,l,n,p,t];ring
    omega
  have hgap : (D+2)*m<k*l := by
    have e : k*l=(D+2)*m+4*j*(2*s+1) := by dsimp [k,l,D,m,n,p,t];ring
    have hpos := Nat.mul_pos (show 0<4*j by omega) (show 0<2*s+1 by omega)
    omega
  exact ⟨hs,paired_of_gap hB hM hC (hr.trans hR) hK hL hgap,grid_of_complex hg⟩

#print axioms odd_paired_rays34
end RectangularH3.Four.Bins.Shape.Opposite.Asym
