import WideTotalArm37
import WideScaledRise36

/-! Pure continuation for any exact marked chart. No comparison
of either reduced owner parameter with a or W is used. -/
namespace RectangularH3.Wide29
open Split26
variable {a b q p t W R u y z k : ℕ}

theorem slab
    (g : NatRealized a (q*t) W (p*t) 0 y 0) (ha : 3≤a) (hq : 0<q)
    (hp : q≤p) (hD : q≤q*a-p) (hy : (q*a-p)*u≤q*z) :
    NatRealized a (q*t) (W+u) (p*t) 0 (y+z) 0 := by
  have h : q*a-p+p=a*q := by rw [Nat.mul_comm a q];omega
  have H := Poles.total_band ha hq hD h hp hy
  exact realized_nat_split a (q*t) W u (p*t) 0 0 0 y z 0 g
    (by rw [Nat.zero_add];exact pure_cross H t)

theorem Scaled.fill (G : Scaled a q p t W) (ha : 3≤a) (hq : 0<q) (hp : q≤p)
    (hD : q≤q*a-p) (hw : W≤b) (hc : (q*a-p)*b≤p*(a-2)+q*R) :
    p*t≤R ∧ NatRealized a (q*t) b (p*t) 0 (R-p*t) 0 := by
  obtain ⟨y,he,g⟩ := G
  have hl := (Nat.mul_le_mul_left (q*a-p) hw).trans hc
  rw [he] at hl
  have hy : p*t+y≤R :=
    Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hl) hq
  have h₁ : (q*a-p)*(b-W)≤q*(R-(p*t+y)) := by
    rw [Nat.mul_sub,Nat.mul_sub];omega
  have J := slab g ha hq hp hD h₁
  rw [Nat.add_sub_of_le hw,show y+(R-(p*t+y))=R-p*t by omega] at J
  exact ⟨by omega,J⟩

theorem Scaled.widen (G : Scaled a q p t W) (ha : 3≤a) (hq : 0<q)
    (hp : q≤p) (hD : q≤q*a-p) (k : ℕ) :
    Scaled a q p t (W+q*k) := by
  obtain ⟨y,he,g⟩ := G
  have hm : (q*a-p)*(q*k)≤q*((q*a-p)*k) := by apply le_of_eq;ring
  refine ⟨_,?_,slab g ha hq hp hD hm⟩
  rw [Nat.mul_add _ W,he];ring

private theorem symmetric_price (ha : 2≤a) (hp : p≤q*a) :
    (q*a-p)*W=p*(a-2)+q*y ↔ q*a*W+2*p=p*(a+W)+q*y := by
  have h₁ : (q*a-p)*W+p*W=q*a*W := by rw [←Nat.add_mul,Nat.sub_add_cancel hp]
  have h₂ : p*(a-2)+2*p=p*a := by
    rw [Nat.mul_comm 2 p,←Nat.mul_add,Nat.sub_add_cancel ha]
  rw [Nat.mul_add p a W]
  omega

theorem Scaled.flip (G : Scaled a q p t W) (ha : 2≤a) (hw : 2≤W)
    (hp : p≤q*a) (hw' : p≤q*W) : Scaled W q p t a := by
  obtain ⟨y,he,g⟩ := G
  refine ⟨y,?_,realized_ab (realized_bc (realized_ab g))⟩
  rw [symmetric_price hw hw',Nat.mul_right_comm q W a,Nat.add_comm W a]
  exact (symmetric_price ha hp).mp he

theorem Scaled.total_lift (G : Scaled a q p t W) (ha : 2≤a) (hw : 3≤W)
    (hq : 0<q) (hp : q≤p) (hD : p≤q*a) (hW : q+p≤q*W) (k : ℕ) :
    Scaled (a+q*k) q p t W := by
  have F := (G.flip ha (by omega) hD (by omega)).widen hw hq hp (by omega) k
  exact F.flip (by omega) (by omega) (by omega)
    (hD.trans (Nat.mul_le_mul_left _ (by omega)))

/-- The q-step lift works even if both q and p−q exceed a.
An insufficient width is repaired by a single q-slab. -/
theorem Scaled.total_rise (G : Scaled a q p t W) (ha : 3≤a)
    (ht : 1≤t) (hq : 2≤q) (hp : q≤p) (hD : q+p≤q*a)
    (hw : W≤b) (hb : a+q*k≤b) :
    ∃ V : ℕ, V≤b ∧ Scaled (a+q*k) q p t V := by
  by_cases hz : k=0
  · rw [hz,Nat.mul_zero,Nat.add_zero];exact ⟨W,hw,G⟩
  by_cases h : 3≤W ∧ q+p≤q*W
  · exact ⟨W,hw,G.total_lift (by omega) h.1 (by omega) hp (by omega) h.2 k⟩
  have h₀ : W<a := by
    by_contra! h₁
    have h₂ := Nat.mul_le_mul_left q h₁
    omega
  have h₃ := Nat.le_mul_of_pos_right q (show 0<k by omega)
  have h₄ := G.paid ht hq (by omega)
  have h₅ := Nat.le_mul_of_pos_left q (show 0<q by omega)
  have h₆ : 0<W := by by_contra! h₇;rw [show W=0 by omega,Nat.zero_mul] at h₄;omega
  have J := G.widen ha (by omega) hp (by omega) 1
  rw [Nat.mul_one] at J
  exact ⟨W+q,by omega,J.total_lift (by omega) (by omega) (by omega) hp (by omega)
    (by rw [Nat.mul_add,Nat.mul_comm q W];omega) k⟩

#print axioms slab
#print axioms Scaled.fill
#print axioms Scaled.widen
#print axioms Scaled.flip
#print axioms Scaled.total_lift
#print axioms Scaled.total_rise
end RectangularH3.Wide29
