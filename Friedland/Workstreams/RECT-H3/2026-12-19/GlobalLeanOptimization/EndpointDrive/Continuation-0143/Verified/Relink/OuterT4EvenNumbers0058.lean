import OuterShortExactRank2333
import OuterEvenOwnerT42333
namespace RectangularH3.Backwards107
open scoped Nat
open EarlyTransport46
theorem outer_t4_even_numbers0058 {a b c : ℕ}
    (ha:25≤a)(ha':a≤47)(hb:400*a≤b)
    (hc:c=L a b+4)(hpEven:b%2=0 ∨ a%2=0) :
    (∃ m : ℕ, expected a b c=a*m) ∨
      (∃ h m : ℕ, a=2*h ∧ EvenPureQuota1858 h b c (expected a b c)
        (m+1) (m+2) (m+1) (m+2)) := by
  have hL : L a b=a+b-2 := rfl
  have hr:=outer_short_exact_rank2333 ha ha' hb (by decide:1≤(4:ℕ)) (by decide:4≤(4:ℕ))
  rw [←hL,←hc] at hr
  let m:=b/2
  have hm:4999≤m := by dsimp [m];omega
  have hb2:b=2*m+b%2 := by dsimp [m];omega
  have hr' : expected a b c=a*m+(a*(2*(b%2)+4)+3)/4 := by
    rw [hr]
    rw [show a*(2*b+4)+3=(a*(2*(b%2)+4)+3)+(a*m)*4 by
      conv_lhs => rw [hb2]
      ring, Nat.add_mul_div_right _ _ (by decide:0<4)]
    omega
  by_cases hp:b%2=0
  · have hdiv : expected a b c=a*(m+1) := by
      rw [hr',hp]
      norm_num
      rw [show a*4+3=3+a*4 by omega,Nat.add_mul_div_right _ _ (by decide:0<4)]
      ring
    exact Or.inl ⟨m+1,hdiv⟩
  · have hp1:b%2=1 := by omega
    let h:=a/2
    have he:a%2=0 := hpEven.resolve_left hp
    have hae:a=2*h := by dsimp[h];omega
    have h13:13≤h := by omega
    have h23:h≤23 := by omega
    have hR:expected a b c=2*h*m+3*h := by
      rw [hr',hp1,hae]
      norm_num
      rw [show (2*h)*6+3=3+(3*h)*4 by ring,Nat.add_mul_div_right _ _ (by decide:0<4)]
      omega
    right
    refine ⟨h,m,hae,?_⟩
    rw [hR,show b=2*m+1 by omega,show c=2*m+2*h+3 by omega]
    exact outer_even_owner_t4_quota2333 h13 h23 hm
#print axioms outer_t4_even_numbers0058
end RectangularH3.Backwards107
