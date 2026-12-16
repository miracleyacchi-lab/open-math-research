import WideGeneral36
import WideCores34

/-! Scale the denominator *only inside a genuine marked core*.
After division of the exact cost, the arbitrary pure tail is paid
at the original primitive denominator. Two different scales may
then coexist, with the outside owner counts retained. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c q p t u W V i j n R : ℕ}

def Scaled (a q p t W : ℕ) : Prop :=
  ∃ y : ℕ, (q*a-p)*W=p*(a-2)+q*(p*t+y) ∧
    NatRealized a (q*t) W (p*t) 0 y 0

theorem Scaled.reduce (ht : 0<t)
    (g : ∃ y : ℕ, (q*t*a-p*t)*W=p*t*(a-2)+q*t*(p*t+y) ∧
      NatRealized a (q*t) W (p*t) 0 y 0) :
    Scaled a q p t W := by
  obtain ⟨y,he,G⟩ := g
  refine ⟨y,Nat.eq_of_mul_eq_mul_right ht ?_,G⟩
  calc
    _ = (q*t*a-p*t)*W := by
      rw [Nat.mul_right_comm (q*a-p) W t,Nat.sub_mul,Nat.mul_right_comm q a t]
    _ = _ := by rw [he];ring

theorem Scaled.core (G : Scaled a q p t W) (hq : 0<q) (hw : W≤b)
    (hc : (q*a-p)*b≤p*(a-2)+q*R) : Core a q p R t := by
  obtain ⟨y,he,g⟩ := G
  have hl := (Nat.mul_le_mul_left (q*a-p) hw).trans hc
  rw [he] at hl
  exact ⟨W,y,Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hl) hq,he,g⟩

theorem scaled_volume (ha : 2≤a) (hq : 0<q) (hqa : q≤a) (hp : q≤p)
    (hD : q≤q*a-p) (hw : W≤b) (hv : V≤b)
    (G : Scaled a q p t W) (F : Scaled a q p u V)
    (hn : 0<n) (he : n=t*i+u*j)
    (hc : a*(q*n)*b≤(a+q*n-2+b)*(p*n)) :
    GridSpan a (q*n) b (p*n) := by
  have hs := upper_ratio hn (show q*a-p+p=q*a by omega) hc
  have h₀ : (q*a-p)*b≤p*(a-2)+q*(p*n) :=
    hs.trans_eq (by rw [show a+q*n-2=a-2+q*n by omega];ring)
  have h₁ := (G.core hq hw h₀).extend hq hqa hp hD
  have h₂ := (F.core hq hv h₀).extend hq hqa hp hD
  have h₃ : p*(t*i)≤p*n := Nat.mul_le_mul_left p (by omega)
  have h₄ : p*(u*j)≤p*n := Nat.mul_le_mul_left p (by omega)
  have J := block_add (block_repeat h₁ i h₃) (block_repeat h₂ j h₄)
    (by rw [←he])
  rw [←he] at J
  unfold Block at J
  rw [Nat.sub_self] at J
  have ht : b≤tailCap a q p (p*n) :=
    (Nat.le_div_iff_mul_le (hq.trans_le hD)).mpr (by rwa [Nat.mul_comm])
  exact grid_of_complex (span_project_last ht (complex_of_grid (grid_of_realized J)))

theorem scaled_critical (H : Strict a b c) (hq : 0<q) (hqa : q≤a)
    (hw : W≤b) (hv : V≤b) (G : Scaled a q p t W) (F : Scaled a q p u V)
    (hc : c=q*n) (he : n=t*i+u*j) (hr : q*expected a b c=p*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hl,hu⟩ := first_ratio_bounds H
  have hp : q<p := by
    have := Nat.mul_lt_mul_of_pos_left hl hq
    rw [hr] at this
    exact Nat.lt_of_mul_lt_mul_right this
  have hD : 2*p<q*a := by
    have := Nat.mul_lt_mul_of_pos_left hu hq
    rw [Nat.mul_left_comm q 2,hr,←Nat.mul_assoc,←Nat.mul_assoc] at this
    exact Nat.lt_of_mul_lt_mul_right this
  have h : expected a b c=p*n :=
    Nat.eq_of_mul_eq_mul_left hq (by rw [hr,Nat.mul_left_comm q p,←hc])
  have ha := H.first
  have hn : 0<n := by
    have := H.ordered₂
    by_contra! hz
    rw [show n=0 by omega,Nat.mul_zero] at hc
    omega
  have hvol : a*c*b≤(a+c-2+b)*expected a b c := by
    rw [Nat.mul_right_comm,show a+c-2+b=a+b+c-2 by omega]
    exact (ceiling_bounds H).2.2.1
  apply Boundary.Matching.swap_last
  rw [h,hc] at hvol ⊢
  exact scaled_volume (by omega) hq hqa hp.le (by omega) hw hv G F hn he hvol

#print axioms Scaled.reduce
#print axioms Scaled.core
#print axioms scaled_volume
#print axioms scaled_critical
end RectangularH3.Wide29
