import OuterShortExactRank2333
namespace RectangularH3.Backwards107
open scoped Nat
def OuterEvenOne0013 (a b c : Nat) : Prop :=
  ∃ m : ℕ, 7≤a ∧ 5≤m ∧ b=2*m ∧ c=2*m+a-1 ∧ expected a b c=a*m+(a+3)/4
def OuterOddFour0013 (a b c : Nat) : Prop :=
  ∃ h m : ℕ, 2≤h ∧ h+1≤m ∧ (h-1)*(8*h-1)<4*m+2*h ∧ a=h*4 ∧ b=2*m+1 ∧ c=2*m+h*4
def OuterOddTail0013 (a b c : Nat) : Prop :=
  ∃ h e m : ℕ, 2≤h ∧ 1≤e ∧ e≤3 ∧ h+1≤m ∧
    (h*4+e)*(2*(h*4+e)-3)<(4-e)*(4*m+2*(h*4+e)-1) ∧ a=h*4+e ∧ b=2*m+1 ∧ c=2*m+(h*4+e)
def OuterEvenTwo0013 (a b c : Nat) : Prop :=
  ∃ m : ℕ, 7≤a ∧ 7≤m ∧ b=2*m ∧ c=2*m+a ∧ expected a b c=a*m+(a+1)/2
def OuterT12Numbers0013 (a b c : Nat) : Prop :=
  OuterEvenOne0013 a b c ∨ OuterOddFour0013 a b c ∨ OuterOddTail0013 a b c ∨ OuterEvenTwo0013 a b c
theorem outer_t12_numbers0013 {a b c : ℕ} (ha:25≤a)(ha':a≤47)(hb:400*a≤b)
    (hcase:c=L a b+1 ∨ (c=L a b+2 ∧ b%2=0)) : OuterT12Numbers0013 a b c := by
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
  rcases hcase with hc|⟨hc,hp⟩
  · have ht1:t=1:=by dsimp[t];omega
    by_cases hp:b%2=0
    · have hhit : OuterEvenOne0013 a b c := by
        refine ⟨m,by omega,by omega,by omega,by omega,?_⟩
        rw [hr',hp,ht1]
        simp
      exact Or.inl hhit
    · have hp1:b%2=1 := by omega
      let h:=a/4
      let e:=a%4
      have hae:a=h*4+e := by dsimp [h,e];omega
      have hh : 6≤h := by dsimp [h];omega
      have hh' : h≤11 := by dsimp [h];omega
      have he:e≤3 := by dsimp[e];omega
      by_cases he0:e=0
      · have hg : (h-1)*(8*h-1)<4*m+2*h := by
          have hBound : (h-1)*(8*h-1)≤10*87 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hhit : OuterOddFour0013 a b c :=
          ⟨h,m,by omega,by omega,hg,by omega,by omega,by omega⟩
        exact Or.inr (Or.inl hhit)
      · have hprod : (h*4+e)*(2*(h*4+e)-3)≤47*91 := Nat.mul_le_mul (by omega) (by omega)
        have hden : (4*m+2*(h*4+e)-1)≤(4-e)*(4*m+2*(h*4+e)-1) := by
          exact (by simpa only [one_mul] using Nat.mul_le_mul_right (4*m+2*(h*4+e)-1) (show 1≤4-e by omega))
        have hg : (h*4+e)*(2*(h*4+e)-3)<(4-e)*(4*m+2*(h*4+e)-1) := by omega
        have hhit : OuterOddTail0013 a b c :=
          ⟨h,e,m,by omega,by omega,he,by omega,hg,hae,by omega,by omega⟩
        exact Or.inr (Or.inr (Or.inl hhit))
  · have ht2:t=2:=by dsimp[t];omega
    have hhit : OuterEvenTwo0013 a b c := by
      refine ⟨m,by omega,by omega,by omega,by omega,?_⟩
      rw [hr',hp,ht2]
      simp only [mul_zero,zero_add]
      omega
    exact Or.inr (Or.inr (Or.inr hhit))
#print axioms outer_t12_numbers0013
end RectangularH3.Backwards107
