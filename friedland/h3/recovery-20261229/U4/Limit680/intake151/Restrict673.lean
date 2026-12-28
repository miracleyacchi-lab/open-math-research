import Limit672
namespace RectangularH3.Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 128000

/-- The B₁ upper bound in (50), §7.63. -/
def overlap673 (k p w : ℕ) :=
  let i := min k (1+w/2)
  p*(k*(k-1)-i*(i-1))

/-- Numerical part of Lemma 7.28 as used in §8.112. No hypothesis b ≥ 65
    and no fixed upper limit on k. h49 and h50 refer to the *same* record. -/
theorem restrict673 {l e c r k t w p D : ℕ}
    (hl : 0<l) (he : 2*l≤e) (hc : l<c) (price : c*e≤r*l)
    (hw : w≤l) (hp : w≤p) (top : p≤e) (hk : 2≤k) (ht : t≤k)
    (h51a : e*e≤k*l*(e-l)) (h51b : e≤(k-1)*l)
    (h51c : l*l≤((k-1)*l-e)*(c-l)) (h98 : l*l≤(e-l)*(c-l))
    (h48 : 1+r*w≤D+c*p)
    (h49 : 2*(t-2)≤w → D+(p-w)*(l-w)≤w*(e-p))
    (h50 : D+k*(l-w)*(p-w)≤p*(e-p)+overlap673 k p w) : w≤2*k-3 := by
  by_contra! bad
  have i : min k (1+w/2)=k := min_eq_left (by omega)
  have h := h49 (by omega)
  have v : overlap673 k p w=0 := by unfold overlap673;dsimp only;rw [i];simp
  rw [v, Nat.add_zero] at h50
  have cost := Nat.mul_le_mul_right w price
  have orig := Nat.mul_le_mul_left l h48
  have pl : l≤e := by omega
  have cl : l≤c := hc.le
  have kl : 1≤k := by omega
  zify [hw,hp,top,pl,cl,kl,h51b] at h50 h h51a h51c h98 orig cost
  zify at hl he hc hw hp
  apply large672 hl he hc (Int.natCast_nonneg w) hw hp h51a h51c h98 (Int.natCast_nonneg D) _ h h50
  linarith only [orig,cost,hl]

theorem example673 {t w p D : ℕ}
    (hw : w≤94) (hp : w≤p) (top : p≤565) (ht : t≤8)
    (h48 : 1+1739*w≤D+289*p)
    (h49 : 2*(t-2)≤w → D+(p-w)*(94-w)≤w*(565-p))
    (h50 : D+8*(94-w)*(p-w)≤p*(565-p)+overlap673 8 p w) : w≤13 :=
  restrict673 (l:=94) (e:=565) (c:=289) (r:=1739) (k:=8)
    (by decide) (by decide) (by decide) (by decide) hw hp top (by decide) ht
    (by decide) (by decide) (by decide) (by decide) h48 h49 h50

#print axioms restrict673
#print axioms example673
end RectangularH3.Upper.Ridge
