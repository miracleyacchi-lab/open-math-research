import WideLadder36

/-! Decoupling owner slope l from the two realization scales
t = l*j and t+1. The strip heights are j and j+1. -/
namespace RectangularH3.Wide29.Ladder
variable {l j r x t T e u v : ℕ}

theorem strided_strip (hl : 2≤l) (hj : 2≤j) (hr : 1≤r) (hx : 1≤x)
    (ht : t=l*j) (h₀ : t≤T) (h₁ : T≤t+1) (h₂ : t≤e)
    (h₃ : e*T=t*(t+1)) (hu : u+v=l*x) (hv : (l*x)*j+v=T*x)
    (hc : v=0 ∨ (l*x-1)*(j+1)≤T*r+T*x)
    (hV : v≤(t+1)*r+j+1) :
    Scaled (A t r) (Q r x) (P l r x) T (W t x) := by
  have h₄ := Nat.mul_le_mul hl hj
  have hm : l*x-1+1=l*x :=
    Nat.sub_add_cancel (hx.trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hmj : (l*x-1)*j+j=(l*x)*j := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,hm]
  have hq : Q r x*T=T*r+T*x := by unfold Q;ring
  have hg : T*r≤Q r x*T := by omega
  have h₅ : 1≤T*r := hr.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hD : e*(T*r)=t*(t+1)*r := by rw [←Nat.mul_assoc,h₃]
  have hu' : u+v=l*x-1+1 := hu.trans hm.symm
  have hv' : u*j+v*(j+1)=Q r x*T-T*r := by
    rw [show u*j+v*(j+1)=(u+v)*j+v by ring,hu,hv]
    omega
  have hm₀ : (l*x-1)*j≤Q r x*T := by omega
  have hm₁ : v=0 ∨ (l*x-1)*(j+1)≤Q r x*T := by rwa [hq]
  have hsum := dilated_tally hg hu' hv' hm₀ hm₁
  refine tiled_scale (by omega) (by omega : 1≤e) h₅ (by omega : 1≤j)
    (by unfold A;rw [hD]) (identity hl hx r T) hm₀ hm₁ ?_
    (hsum.trans (identity hl hx r T).symm) ?_
  · have hf := Nat.mul_le_mul_right r h₁
    have hd := Nat.mul_le_mul_right ((t+1)*r) (show 2≤t by omega)
    rw [←Nat.mul_assoc t] at hd
    have hb := Nat.mul_le_mul_right j (show 3≤e by omega)
    have ha := Nat.mul_le_mul_left (t*(t+1)*r) (show 2≤e*j by omega)
    rw [hD,Nat.add_mul,Nat.one_mul]
    omega
  · calc
      _ = (e*T)*x := by unfold W;rw [h₃]
      _ = e*((l*x)*j+v) := by rw [hv];ring
      _ = _ := by rw [←hu];ring

theorem strided_low (hl : 2≤l) (hj : 2≤j) (hr : 1≤r) (hx : 1≤x)
    (ht : t=l*j) :
    Scaled (A t r) (Q r x) (P l r x) t (W t x) :=
  strided_strip (e:=t+1) (u:=l*x) (v:=0) hl hj hr hx ht le_rfl
    (by omega) (by omega) (Nat.mul_comm _ _) rfl (by rw [ht];ring) (.inl rfl) (by omega)

theorem strided_high (hl : 2≤l) (hj : 2≤j) (hr : 1≤r) (hx : 1≤x)
    (ht : t=l*j) (hc : (l-1)*x≤(t+1)*r+j+1) :
    Scaled (A t r) (Q r x) (P l r x) (t+1) (W t x) := by
  have hx' := Nat.le_mul_of_pos_left x (show 0<l-1 by omega)
  have hu : (l-1)*x+x=l*x := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have hv : (l*x)*j+x=(t+1)*x := by rw [ht];ring
  refine strided_strip (e:=t) hl hj hr hx ht (by omega) le_rfl le_rfl rfl
    hu hv (.inr ?_) (by omega)
  have hm : l*x-1+1=l*x := by omega
  have hj' : (l*x-1)*j+j=(l*x)*j := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,hm]
  rw [Nat.mul_succ]
  omega

#print axioms strided_strip
#print axioms strided_low
#print axioms strided_high
end RectangularH3.Wide29.Ladder
