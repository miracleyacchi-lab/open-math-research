import CenteredUniformCapAudit
namespace RectangularH3.Centered.Histogram
open Finset

theorem above_card_bound {m : Nat} (w : Fin m → Nat) (t : Nat) :
    (above w t).card ≤ m := by
  simpa using Finset.card_le_card (Finset.subset_univ (above w t))

theorem above_card_antitone {m : Nat} (w : Fin m → Nat) (l h : Nat) (hl : l ≤ h) :
    (above w h).card ≤ (above w l).card :=
  Finset.card_le_card (fun _i hi => mem_above.mpr (hl.trans (mem_above.mp hi)))

theorem above_card_eq_zero {m : Nat} (w : Fin m → Nat) (K t : Nat)
    (hw : ∀ i, w i ≤ K) (ht : K < t) : (above w t).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := mem_above.mp hi
  have h' := hw i
  omega

/-- Two (or one degenerate) overlap rectangles suffice. The numerical
hypotheses are cardinal bounds on the original unsorted weights, not
certificates of a sorting permutation. -/
theorem paddedCount_of_twoCuts {m n e K ell r a0 a1 b0 b1 : Nat}
    (w : Fin m → Nat) (z : Fin n → Nat)
    (size : m+n=e+ell) (hr : r≤ell)
    (hw : ∀ i, w i≤K) (hz : ∀ i, z i≤K)
    (hW0 : (above w (a0+1)).card+r≤m)
    (hW1 : (above w (a1+1)).card+ell≤m)
    (hZ0 : (above z (b0+1)).card+(ell-r)≤n)
    (hZ1 : (above z (b1+1)).card+ell≤n)
    (h0 : a0+b1≤K) (h1 : a1+b0≤K) :
    ∀ t ≤ K+1, paddedCount e w t + paddedCount e z (K+1-t) ≤ e := by
  intro t ht
  by_cases ht0 : t=0
  · subst t
    simp only [paddedCount,Nat.sub_zero,if_true, if_neg (show K+1 ≠ 0 by omega)]
    rw [above_card_eq_zero z K _ hz (by omega)]
    omega
  by_cases hs0 : K+1-t=0
  · have hk : t=K+1 := by omega
    simp only [paddedCount,if_neg ht0, if_pos hs0]
    rw [above_card_eq_zero w K _ hw (by omega)]
    omega
  simp only [paddedCount,if_neg ht0, if_neg hs0]
  by_cases left : t≤a0
  · have hb := above_card_antitone z (b1+1) (K+1-t) (by omega)
    have am := above_card_bound w t
    omega
  by_cases right : a1<t
  · have ha := above_card_antitone w (a1+1) t (by omega)
    have bm := above_card_bound z (K+1-t)
    omega
  have ha := above_card_antitone w (a0+1) t (by omega)
  have hb := above_card_antitone z (b0+1) (K+1-t) (by omega)
  omega

theorem paddedCount_of_oneCut {m n e K ell a b : Nat}
    (w : Fin m → Nat) (z : Fin n → Nat)
    (size : m+n=e+ell)
    (hw : ∀ i, w i≤K) (hz : ∀ i, z i≤K)
    (hW : (above w (a+1)).card+ell≤m)
    (hZ : (above z (b+1)).card+ell≤n)
    (h : a+b≤K) :
    ∀ t ≤ K+1, paddedCount e w t + paddedCount e z (K+1-t) ≤ e := by
  apply paddedCount_of_twoCuts (r:=ell) (a0:=a) (a1:=a) (b0:=0) (b1:=b)
    w z size le_rfl hw hz hW hW _ hZ h
  · omega
  · simpa using above_card_bound z 1

#print axioms paddedCount_of_twoCuts
#print axioms paddedCount_of_oneCut
end RectangularH3.Centered.Histogram
