import Early36Balanced
import WideExactRates36

/-! Exact (zero slack) dimensions for the height-j ribbon. Both the
integer part of the density and its reduced denominator are unbounded. -/
namespace RectangularH3.Middle36.Example
open Wide29
variable {a b c q r j n x d p u R : ℕ}

theorem shortest (hc : 0<c) (hq : q=j*(2*n)+1)
    (he : q*R=j*(q+1)*c) (hr : 0<r) (hu : r<q) : ¬c∣r*R := by
  rintro ⟨s,hs⟩
  have h₁ : q*s=r*(j*(q+1)) := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc
      _ = q*(c*s) := by ring
      _ = r*(q*R) := by rw [←hs];ring
      _ = _ := by rw [he];ring
  have h₂ : q*(2*n*s)+r=q*(q*r) := by
    calc
      _ = 2*n*(q*s)+r := by ring
      _ = _ := by rw [h₁,hq];ring
  have hd : q∣r := by
    refine ⟨q*r-2*n*s,?_⟩
    rw [Nat.mul_sub,←h₂,Nat.add_sub_cancel_left]
  exact (not_le_of_gt hu) (Nat.le_of_dvd hr hd)

theorem strict_of_ratio (ha : 4≤a) (hb : a≤b) (hc : b<c)
    (hr : 2*c≤R) (he : a*b*c=(a+b+c-2)*R) : Strict a b c := by
  have hl : 2*(a+b+c-2)≤a*b := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<c)
    rw [he,show 2*(a+b+c-2)*c=(a+b+c-2)*(2*c) by ring]
    exact Nat.mul_le_mul_left _ hr
  refine ⟨ha,hb,hc,?_⟩
  unfold Upper
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
  omega

theorem seed_dimensions (hj : 2≤j) (hn : 3≤n)
    (hq : q=j*(2*n)+1) (ha : a=2*j+q) (hd : d=2*j-2)
    (hx : x=d*(2*n)) (hp : p=j*(q+1)) (hb : b=p*x)
    (hu : u=(j+q)*x-(d+1)) (hc : c=q*u) (hr : R=p*u) :
    Strict a b c ∧ a*b*c=(a+b+c-2)*R ∧ d*(q-1)≤b ∧
    (∀ r : ℕ, 0<r → r<q → ¬c∣r*R) ∧ GridSpan a b c R := by
  have hq' : 2*j+1≤q := by
    have H := Nat.mul_le_mul_left j (show 2≤2*n by omega)
    rw [Nat.mul_comm j 2] at H
    omega
  have hx' : 2≤x := by
    have := Nat.le_mul_of_pos_right d (show 0<2*n by omega);omega
  have hxj : j*x+d=q*d := by rw [hx,hq];ring
  have hj' : d+1≤j*x := by
    have h := Nat.mul_le_mul_left j hx'
    rw [Nat.mul_comm j 2] at h
    omega
  have hu' : q*x≤u := by rw [Nat.add_mul] at hu;omega
  have ha' : 2*q≤p := by
    have h := Nat.mul_le_mul_right (q+1) hj
    rw [Nat.mul_add] at h
    rw [hp];omega
  have hb' : p≤b := by rw [hb];exact Nat.le_mul_of_pos_right _ (by omega)
  have hc' : b<c := by
    have H : p<q*q := by
      have h := Nat.mul_le_mul_right (q+1) (show j≤q-1 by omega)
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add q q 1,Nat.mul_one q] at h
      omega
    rw [hb,hc]
    exact (Nat.mul_lt_mul_of_pos_right H (by omega : 0<x)).trans_le
      (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left q hu')
  have hD : a+b+c-2=q*a*x := by
    have h₀ : u+(d+1)=(j+q)*x := by
      rw [hu,Nat.sub_add_cancel (by rw [Nat.add_mul];omega)]
    have h : a+b+c+q*(d+1)=q*a*x+2+q*(d+1) := by
      calc
        _ = a+b+q*(u+(d+1)) := by rw [hc];ring
        _ = q*a*x+2*j+q+j*x := by rw [h₀,hb,hp,ha];ring
        _ = q*a*x+2+q+(j*x+d) := by omega
        _ = _ := by rw [hxj];ring
    omega
  have hv : a*b*c=(a+b+c-2)*R := by rw [hD,hb,hc,hr];ring
  have hR : 2*c≤R := by rw [hc,hr,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ ha'
  have hs := strict_of_ratio (by omega) (by omega) hc' hR hv
  have hw : d*(q-1)≤b := by
    rw [show d*(q-1)=j*x by rw [hx,hq,Nat.add_sub_cancel];ring,hb]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : q*R=j*(q+1)*c := by rw [hr,hc,hp];ring
  refine ⟨hs,hv,hw,fun _ => shortest (by omega) hq he,?_⟩
  have hcr := exact_critical hs hv
  rw [←hcr]
  exact balanced_rate (q:=q) (j:=j) (t:=1) (v:=0) (n:=n) (k:=1) hs hj hn
    (by decide) (by rw [Nat.add_zero];exact hq) (by omega) (by rw [Nat.mul_one];exact ha)
    (by rwa [←hd]) ⟨u,hc⟩ (by rw [hcr,he];ring)

#print axioms shortest
#print axioms strict_of_ratio
#print axioms seed_dimensions
end RectangularH3.Middle36.Example
