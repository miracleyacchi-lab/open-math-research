import OfficialAfterA17FifthD9AndD71104
import OuterSpareArithmetic2333
namespace RectangularH3.Backwards107
open scoped Nat
theorem outer_t23_old2333 {a b c : ℕ} (hs:Strict a b c)(ha:25≤a)(ha':a≤47)(hb:400*a≤b)
    (hcase:(c=L a b+2 ∧ b%2=1) ∨ c=L a b+3) : ¬scopeAfterA17FifthD9AndD71104 a b c := by
  have ht : L a b<c := by rcases hcase with h|h <;> omega
  have ht' : c≤L a b+3 := by rcases hcase with h|h <;> omega
  let t:=c-L a b
  let m:=b/2
  have hL : L a b=a+b-2 := rfl
  have hct : c=a+b-2+t := by dsimp [t];omega
  have h1:1≤t := by dsimp [t];omega
  have h3:t≤3 := by dsimp [t];omega
  have hr:=outer_short_exact_rank2333 ha ha' hb h1 (by omega : t≤4)
  rw [←hct] at hr
  have hm:4999≤m := by dsimp [m];omega
  have hb2:b=2*m+b%2 := by dsimp [m];omega
  have hr' : expected a b c=a*m+(a*(2*(b%2)+t)+3)/4 := by
    rw [hr]
    rw [show a*(2*b+t)+3=(a*(2*(b%2)+t)+3)+(a*m)*4 by
      conv_lhs => rw [hb2]
      ring, Nat.add_mul_div_right _ _ (by decide:0<4)]
    omega
  rcases hcase with ⟨hc,hp1⟩ | hc
  · have ht2 : t=2 := by dsimp[t];omega
    have hdiv : expected a b c=a*(m+1) := by
      rw [hr',hp1,ht2]
      norm_num
      rw [show a*4+3=3+a*4 by omega,Nat.add_mul_div_right _ _ (by decide:0<4)]
      ring
    have hhit : allPencilSpareHit0243 a b c :=
      Or.inr (Or.inl (spare_of_expected_owner_multiple2333 hs hdiv))
    exact fun h1104 => h1104.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2 hhit
  · have ht3:t=3:=by dsimp[t];omega
    have hhit : thirdAllFourHitNext a b c := by
      refine ⟨by omega,Or.inr ?_⟩
      rw [hr,ht3]
      rw [Nat.ceilDiv_eq_add_pred_div]
      omega
    exact fun h1104 => h1104.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2 hhit
#print axioms outer_t23_old2333
end RectangularH3.Backwards107
