import WideScale36
import WideDilation36

/-! Exact scaled seeds from a pair of integer-width strip classes.
The second class may be empty, so its individual capacity is not
imposed when its multiplicity vanishes. -/
namespace RectangularH3.Wide29
open Split26
variable {a q p t u v W g e m n : ℕ}

theorem tiled_scale (ht : 0<t) (he : 1≤e) (hg : 1≤g) (hn : 1≤n)
    (ha : a=e*g+2) (hp : p*t=q*t+m*g)
    (hr : m*n≤q*t) (hr' : v=0 ∨ m*(n+1)≤q*t)
    (hc : q*t+e*g≤(e*g+1)*(e*n)+m*n)
    (hm : u*(q*t-m*n)+v*(q*t-m*(n+1))=p*t)
    (hw : W=u*(e*n)+v*(e*(n+1))) :
    Scaled a q p t W := by
  apply Scaled.reduce ht
  rw [ha,hp,hw]
  rw [hp] at hm
  obtain ⟨y,F⟩ := dilated_piece hg he rfl hn hr hc
  rcases hr' with hv|hv
  · subst v
    rw [Nat.zero_mul,Nat.add_zero] at hm ⊢
    have G := F.times u hm.le
    rw [hm] at G
    exact ⟨_,G.finish⟩
  have hc' : q*t+e*g≤(e*g+1)*(e*(n+1))+m*(n+1) :=
    hc.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨z,G⟩ := dilated_piece hg he rfl (by omega : 1≤n+1) hv hc'
  have H := (F.times u (by omega)).add (G.times v (by omega)) hm.le
  rw [hm] at H
  exact ⟨_,H.finish⟩

/-- Lifting the first axis only costs q per step, not q times the
owner multiplicity t. This matters when combining different scales. -/
theorem Scaled.lift (G : Scaled a q p t W) (ha : 2≤a) (hq : 0<q)
    (hW : q≤W) (hp : q≤p) (hp' : p≤q*a) (hD : q+p≤W*q) (k : ℕ) :
    Scaled (a+q*k) q p t W := by
  obtain ⟨y,hy,g⟩ := G
  let D := W*q-p
  have hd : D+p=W*q := Nat.sub_add_cancel (by omega)
  have h : NatRealized W q (q*k) 0 0 (D*k) p :=
    Poles.arm_band hq hW (by omega) hd hp (by apply le_of_eq;ring)
  have H := realized_nat_split (q*t) W a (q*k) (p*t) 0 y (D*k) 0 0 0
    (realized_bc (realized_ab g)) (by rw [Nat.zero_add];exact realized_ab (pure_cross h t))
  refine ⟨y+D*k,?_,realized_ab (realized_bc H)⟩
  have h₁ : q*(a+q*k)-p=(q*a-p)+q*(q*k) := by rw [Nat.mul_add];omega
  have h₂ : q*(q*k)*W=q*((D+p)*k) := by rw [hd];ring
  rw [h₁,Nat.add_mul,hy,h₂,show a+q*k-2=a-2+q*k by omega]
  ring

#print axioms tiled_scale
#print axioms Scaled.lift
end RectangularH3.Wide29
