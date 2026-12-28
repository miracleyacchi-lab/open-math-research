import Restrict673
namespace RectangularH3.Upper.Ridge
open V24U2
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

/-- A common numerical witness to (48), (49) and both the B₁ and
    coarse B₂ parts of (50). This is the needed output of the geometry. -/
def record674 (l e c r k : ℕ) : Prop :=
  ∃ t w p D : ℕ, w≤l ∧ w≤p ∧ p≤e ∧ t≤k ∧
    1+r*w≤D+c*p ∧
    (2*(t-2)≤w → D+(p-w)*(l-w)≤w*(e-p)) ∧
    D+k*(l-w)*(p-w)≤p*(e-p)+min (overlap673 k p w) (k*(k-1)*(p-w))

def short674 (l e c r k : ℕ) : Prop :=
  ∀ w : ℕ, w≤2*k-3 → twoTests e c r w (k*(l-w-(k-1)))

theorem impossible674 {l e c r k : ℕ} (hl : 0<l) (he : 2*l≤e) (hc : l<c)
    (price : c*e≤r*l) (hk : 2≤k) (length : 2*k-3+(k-1)≤l)
    (h51a : e*e≤k*l*(e-l)) (h51b : e≤(k-1)*l)
    (h51c : l*l≤((k-1)*l-e)*(c-l)) (h98 : l*l≤(e-l)*(c-l))
    (short : short674 l e c r k) : ¬record674 l e c r k := by
  rintro ⟨t,w,p,D,hw,hp,top,ht,h48,h49,h50⟩
  have low := restrict673 hl he hc price hw hp top hk ht h51a h51b h51c h98 h48 h49
    (h50.trans (Nat.add_le_add_left (min_le_left _ _) _))
  have test := (exactTwo (hl.trans hc) (hp.trans top)).mp (short w low) p hp top
  have b := h50.trans (Nat.add_le_add_left (min_le_right _ _) _)
  have eq : k*(l-w-(k-1))*(p-w)+k*(k-1)*(p-w)=k*(l-w)*(p-w) := by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
  omega

theorem small674 : short674 94 565 289 1739 8 := by
  have h : (List.range 14).all (fun w=>decide (twoTests 565 289 1739 w (8*(94-w-7))))=true := by
    decide +kernel
  exact fun w hw=>of_decide_eq_true (List.all_eq_true.mp h w (List.mem_range.mpr (by omega)))

theorem noRecord674 : ¬record674 94 565 289 1739 8 :=
  impossible674 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) small674

#print axioms impossible674
#print axioms noRecord674
end RectangularH3.Upper.Ridge
