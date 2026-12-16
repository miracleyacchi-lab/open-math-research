import OrbitRays38
import GroupEndpoint37

/-! A direct terminal for every even first axis, with variable distance
from 3b and both parities of the carrier size. There is no divisibility
assumption on the critical rank. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Orbit
open scoped Nat
variable {q b c p d m t V u : ℕ}

theorem half_cross (hq : 3≤q) (hp : 1≤p) (hc : c+4*p+t=3*b)
    (ht : t+2=2*q) (hv : V=p*(p+t)) (hw : q*V+p<b) :
    4*b*c+4*V=(c+3*p)*(b+c+t) ∧ 4*p+3*t<b ∧ p+t≤V ∧
    b+c+t=4*(b-p) := by
  have h₁ : p+t≤V := by
    rw [hv]
    exact Nat.le_mul_of_pos_left _ hp
  have h₂ := Nat.mul_le_mul hq h₁
  have h₃ : b+c+t=4*(b-p) := by omega
  refine ⟨?_,by omega,h₁,h₃⟩
  have e : 3*b=c+4*p+t := hc.symm
  have e' : (c+3*p)*(b+c+t)=(c+3*p)*(4*b-4*p) := by
    rw [show b+c+t=4*b-4*p by omega]
  rw [e',Nat.mul_sub,hv]
  have w : (c+3*p)*(4*b)=4*b*c+4*(p*(p+t))+(c+3*p)*(4*p) := by
    have h : p*(3*b)=p*(c+4*p+t) := by rw [e]
    nlinarith only [h]
  omega

theorem half_even (hq : 3≤q) (hd : d+2=b+c+2*q)
    (h₀ : 4*b*c+4*V=(2*m)*d) (hs : 4*(q*V)<d)
    (hb : 2*q≤b) (hc : b+2*q≤c) (hm : c≤2*m) :
    GridSpan (2*q) b c (expected (2*q) b c) := by
  have hz : 0<d := by omega
  have he : 2*q*b*c+2*(q*V)=(q*m)*d := by
    have h : q*(4*b*c+4*V)=q*(2*m*d) := by rw [h₀]
    nlinarith only [h]
  have hr : expected (2*q) b c=q*m := by
    unfold expected
    rw [show 2*q+b+c-2=d by omega]
    apply Nat.le_antisymm
    · apply (_root_.ceilDiv_le_iff_le_mul hz).mpr
      rw [Nat.mul_comm d]
      omega
    by_contra! h
    have hh := (_root_.ceilDiv_le_iff_le_mul hz).mp
      (show 2*q*b*c ⌈/⌉ d≤q*m-1 by omega)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm d] at hh
    have hb₀ : 0<b := by omega
    have hc₀ : 0<c := by omega
    have hq₀ : 0<q := by omega
    have hp : 0<2*q*b*c := by positivity
    omega
  let a := q-2
  have ha : q=a+2 := by unfold a;omega
  rw [ha] at hr ⊢
  exact Many.exact_balanced (by omega) (by omega) (by omega) hm hr

theorem half_odd (hq : 3≤q) (hp : 1≤p) (hd : d+2=b+c+2*q)
    (h₀ : 4*b*c+4*V=(2*m+1)*d) (hs : 4*(q*V)<d)
    (ht : t+2=2*q) (hv : p+t≤V) (hw : 4*p+3*t<b)
    (hc : c+4*p+t=3*b) (hm : c+3*p=2*m+1) :
    GridSpan (2*q) b c (expected (2*q) b c) := by
  have ha := Nat.mul_le_mul_right V hq
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 2*V≤2*(b-p) by omega)
  have hx : 2*u+4*V=d := by omega
  have he : 2*b*c=m*d+u := by
    nlinarith only [h₀,hx]
  let h := (q+1)/2
  have hh : 0<h ∧ h<q ∧ 2*(h-1)+1≤q ∧ q≤2*h := by unfold h;omega
  have hi := Nat.mul_le_mul_right d hh.2.2.1
  have hj := Nat.mul_le_mul_right d hh.2.2.2
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hi
  rw [Nat.mul_assoc] at hj
  have hf : 2*(q*u)+4*(q*V)=q*d := by rw [←hx];ring
  have hr := residue_rank hq hh.1 hd he (by omega) (by omega)
  exact remainder hq hh.1 hh.2.1 hd he hr (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem quarter_strip (hq : 3≤q) (hp : 1≤p)
    (hc : c+4*p+(2*q-2)=3*b) (hw : q*(p*(p+(2*q-2)))+p<b) :
    GridSpan (2*q) b c (expected (2*q) b c) := by
  let t := 2*q-2
  let V := p*(p+t)
  have ht : t+2=2*q := by unfold t;omega
  have hi : c+4*p+t=3*b := hc
  have hj : q*V+p<b := hw
  obtain ⟨h₀,h₁,h₂,h₃⟩ := half_cross hq hp hi ht (rfl : V=p*(p+t)) hj
  let m := (c+3*p)/2
  rcases show c+3*p=2*m ∨ c+3*p=2*m+1 by unfold m;omega with h|h
  · rw [h] at h₀
    exact half_even (m:=m) hq (by omega) h₀ (by omega) (by omega) (by omega) (by omega)
  rw [h] at h₀
  exact half_odd hq hp (by omega) h₀ (by omega) ht h₂ h₁ hi h

#print axioms half_cross
#print axioms half_even
#print axioms half_odd
#print axioms quarter_strip
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Orbit
