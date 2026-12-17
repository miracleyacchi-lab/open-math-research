import EarlyBalancedOwners100
import EarlyThirdAnalyticBalance100

/-! Sharp scalar bounds for the signed third-gap demand, including the
integer discrepancy of the balanced surplus. -/

namespace RectangularH3.EarlyTransport46

theorem third_slack_discrepancy107 {a σ : ℕ} (ha : 0<a) (g : Fin a) :
    σ+1 ≤ a*balancedOwner100 a σ g+a ∧ a*balancedOwner100 a σ g+1 ≤ σ+a := by
  let x := g.val*σ
  have h0 := Nat.mod_add_div x a
  have h1 := Nat.mod_add_div (x+σ) a
  have hr0 := Nat.mod_lt x ha
  have hr1 := Nat.mod_lt (x+σ) ha
  unfold balancedOwner100
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub]
  change σ+1 ≤ a*((x+σ)/a)-a*(x/a)+a ∧ a*((x+σ)/a)-a*(x/a)+1 ≤ σ+a
  omega

private theorem third_demand_range107 {a b m x p : ℕ} (ha : 8≤a) (hk : 5≤b-m-1)
    (hx : m≤x ∧ x≤m+1) (hp : b+1≤p ∧ p≤b+2) :
    (b-m-1)*(a-1)+b+2 ≤ (b-x)*(a+b+1-p)+p ∧
    (b-x)*(a+b+1-p)+p ≤ (b-m)*a+b+1 := by
  have h₁ : b-m-1 ≤ b-x := by omega
  have h₂ : b-x ≤ b-m := by omega
  rcases show p=b+1 ∨ p=b+2 by omega with h|h
  · rw [h,show a+b+1-(b+1)=a by omega]
    have hl := Nat.mul_le_mul_right a h₁
    have hka := Nat.le_mul_of_pos_right (b-m-1) (by omega : 0<a)
    have hu := Nat.mul_le_mul_right a h₂
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  · rw [h,show a+b+1-(b+2)=a-1 by omega]
    have hl := Nat.mul_le_mul_right (a-1) h₁
    have hu := Nat.mul_le_mul_right (a-1) h₂
    have hka := Nat.le_mul_of_pos_right (b-m) (by omega : 0<a)
    rw [Nat.mul_sub (b-m) a,Nat.mul_one] at hu
    omega

theorem third_scaled_demand107 {a b m r σ k zlo zhi : ℕ}
    (ha : 8≤a) (M : Fin a → ℕ) (g : Fin a)
    (hx : m≤M g ∧ M g≤m+1)
    (hp : b+1 ≤ M g+M ((finRotate a).symm g) ∧ M g+M ((finRotate a).symm g) ≤ b+2)
    (hr : M g+M ((finRotate a).symm g) ≤ r)
    (hX : r ≤ (b-m-1)*(a-1)+b+2)
    (hlo : zlo + 2*k*a + a + a*r ≤ a*((b-m-1)*(a-1)+b+2)+σ+1)
    (hhi : a*((b-m)*a+b+1)+σ+a ≤ zhi + 2*k*a + a*r + 1)
    (hK : 2*(zhi+2*k*a) + 5*(a-1)*a ≤ (b-m-1)*(a-1)*a) :
    let X := thirdX100 b (a+b+1) r M g
    let Z := X.toNat + balancedOwner100 a σ g
    0≤X ∧ zlo+2*k*a ≤ a*Z ∧ a*Z ≤ zhi+2*k*a ∧
      2*Z+5*(a-1) ≤ (b-m-1)*(a-1) := by
  have ha0 : 0<a := by omega
  have hk : 5≤b-m-1 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<a-1)
    apply Nat.le_of_mul_le_mul_right _ ha0
    exact (Nat.le_add_left _ _).trans hK
  let p := M g+M ((finRotate a).symm g)
  let B := (b-M g)*(a+b+1-p)
  let X := thirdX100 b (a+b+1) r M g
  have hXeq : X = (B:ℤ)-((r-p : ℕ):ℤ) := by
    dsimp [X,thirdX100,B,p]
    rw [Nat.sub_sub]
  obtain ⟨h₀,h₁⟩ := third_demand_range107 ha hk hx hp
  change (b-m-1)*(a-1)+b+2 ≤ B+p at h₀
  change B+p ≤ (b-m)*a+b+1 at h₁
  change p ≤ r at hr
  have hpos : 0≤X := by omega
  have hB : B+p = X.toNat+r := by omega
  rw [hB] at h₀ h₁
  have hl := Nat.mul_le_mul_left a h₀
  have hh := Nat.mul_le_mul_left a h₁
  rw [Nat.mul_add a X.toNat] at hl hh
  obtain ⟨hd₀,hd₁⟩ := third_slack_discrepancy107 (σ:=σ) ha0 g
  let Z := X.toNat + balancedOwner100 a σ g
  have hZ : a*Z=a*X.toNat+a*balancedOwner100 a σ g := Nat.mul_add _ _ _
  have hu : a*Z ≤ zhi+2*k*a := by omega
  refine ⟨hpos,show zlo+2*k*a ≤ a*Z by omega,hu,?_⟩
  change 2*Z + 5*(a-1) ≤ (b-m-1)*(a-1)
  apply Nat.le_of_mul_le_mul_right _ ha0
  rw [Nat.add_mul,Nat.mul_assoc 2 Z a,Nat.mul_comm Z a]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hu) _).trans hK

theorem third_slot_ceiling107 {a e q₁ q₂ K k₀ : ℕ}
    (ha : 8≤a) (he : a-1 ≤ e) (hk : k₀ ≤ K)
    (h : 2*(q₁+2*q₂)+5*(a-1) ≤ k₀*(a-1)) :
    2*((q₁+e-1)/e)+3*((q₂+e-1)/e) ≤ K := by
  have hK : 5 ≤ K :=
    (Nat.le_of_mul_le_mul_right ((Nat.le_add_left _ _).trans h) (by omega : 0<a-1)).trans hk
  have h' : 2*(q₁+2*q₂) ≤ (K-5)*e := by
    apply le_trans _ (Nat.mul_le_mul (Nat.sub_le_sub_right hk 5) he)
    rw [Nat.sub_mul]
    omega
  rw [Nat.sub_mul] at h'
  have hh := Nat.mul_le_mul_right e hK
  have hd₁ := Nat.div_mul_le_self (q₁+e-1) e
  have hd₂ := Nat.div_mul_le_self (q₂+e-1) e
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<e)
  rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc 3]
  omega

#print axioms third_scaled_demand107
#print axioms third_slot_ceiling107
end RectangularH3.EarlyTransport46
