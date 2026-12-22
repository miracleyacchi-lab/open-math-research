import EarlyRoundingExact0058
import OuterT12Numbers0013
import OddFourBlockRank2159

namespace RectangularH3.Backwards107
open scoped Nat

/-- Exact arithmetic witnesses consumed by the original early cuts.
No official scope is loaded here; the actual root consumer is separate. -/
theorem early_short_hits0058 {a b t : ℕ} (ha : 8≤a) (hab : a≤b)
    (hb : 14≤b) (ht : 1≤t) (ht' : t≤3)
    (hg : a*t*(2*a-4+t) < (4 - (4*((a*(2*b+t)+3)/4)-a*(2*b+t)))*(a+b+(a+b-2+t)-2)) :
    let c := a+b-2+t
    OuterT12Numbers0013 a b c ∨ (∃ m : ℕ, expected a b c=a*(m+1)) ∨
      (c=a+b+1 ∧ expected a b c=(a*(2*b+3))⌈/⌉4) := by
  let c := a+b-2+t
  let m := b/2
  let h := a/4
  let e := a%4
  have hL : c=a+b-2+t := rfl
  have hbm : b=2*m+b%2 := by dsimp [m]; omega
  have ham : a=h*4+e := by dsimp [h,e]; omega
  have hh : 2≤h := by dsimp [h]; omega
  have he : e≤3 := by dsimp [e]; omega
  have hm : 7≤m := by dsimp [m]; omega
  have hhm : h+1≤m := by dsimp [h,m]; omega
  have hr : expected a b c=(a*(2*b+t)+3)/4 :=
    (early_rounding_exact0058 (by omega) hab ht).mpr hg
  have hR : expected a b c=a*m+(a*(2*(b%2)+t)+3)/4 := by
    rw [hr]
    rw [show a*(2*b+t)+3=(a*(2*(b%2)+t)+3)+(a*m)*4 by
      conv_lhs => rw [hbm]
      ring, Nat.add_mul_div_right _ _ (by decide : 0<4)]
    omega
  rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with ht1|ht2|ht3
  · by_cases hb0 : b%2=0
    · have hh : OuterEvenOne0013 a b c := by
        refine ⟨m,by omega,by omega,by omega,by omega,?_⟩
        rw [hR,hb0,ht1]
        simp
      exact Or.inl (Or.inl hh)
    · have hb1 : b%2=1 := by omega
      have hbm' : b=2*m+1 := by omega
      have hcm : c=2*m+a := by omega
      have hz : expected a b c=a*m+(3*a+3)/4 := by
        rw [hR,hb1,ht1]
        ring
      have hval : (3*a+3)/4=3*h+e := by omega
      rw [hval] at hz
      by_cases he0 : e=0
      · have hAe : a=h*4 := by omega
        have hCe : c=2*m+h*4 := by omega
        have hrFour : expected (h*4) (2*m+1) (2*m+h*4)=(h*4)*m+3*h := by
          simpa only [hAe,hbm',hCe,he0,Nat.add_zero] using hz
        exact Or.inl (Or.inr (Or.inl ⟨h,m,hh,hhm,(odd_four_rank_gate2159 hh).mp hrFour,hAe,hbm',hCe⟩))
      · have hu : 4*((a*(2*b+t)+3)/4)-a*(2*b+t)=e := by
          rw [← hr,hz,ht1,hbm']
          have heq : 4*(a*m+(3*h+e))=a*(2*(2*m+1)+1)+e := by
            calc
              4*(a*m+(3*h+e))=4*(a*m)+4*(3*h+e) := by ring
              _=4*(a*m)+(3*a+e) := by rw [ham]; ring
              _=a*(2*(2*m+1)+1)+e := by ring
          omega
        rw [hu,ht1] at hg
        have hgt : (h*4+e)*(2*(h*4+e)-3)<(4-e)*(4*m+2*(h*4+e)-1) := by
          have hD : a+b+(a+b-2+1)-2=4*m+2*a-1 := by omega
          rw [hD] at hg
          rw [show 2*a-4+1=2*a-3 by omega] at hg
          rw [Nat.mul_one,ham] at hg
          exact hg
        exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h,e,m,hh,by omega,he,hhm,hgt,ham,hbm',by omega⟩)))
  · by_cases hb0 : b%2=0
    · have hh : OuterEvenTwo0013 a b c := by
        refine ⟨m,by omega,hm,by omega,by omega,?_⟩
        rw [hR,hb0,ht2]
        simp only [mul_zero,zero_add]
        omega
      exact Or.inl (Or.inr (Or.inr (Or.inr hh)))
    · have hb1 : b%2=1 := by omega
      have hdiv : expected a b c=a*(m+1) := by
        rw [hR,hb1,ht2]
        norm_num
        rw [show a*4+3=3+a*4 by omega,Nat.add_mul_div_right _ _ (by decide : 0<4)]
        ring
      exact Or.inr (Or.inl ⟨m,hdiv⟩)
  · apply Or.inr
    apply Or.inr
    refine ⟨by omega, ?_⟩
    rw [hr,ht3,Nat.ceilDiv_eq_add_pred_div]
    omega
#print axioms early_short_hits0058
end RectangularH3.Backwards107
