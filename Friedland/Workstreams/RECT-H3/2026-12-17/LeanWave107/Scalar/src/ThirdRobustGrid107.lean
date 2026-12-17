import ThirdReserve107
import ThirdOwnerGroups107
import ThirdScaledDemand107
import EarlyThirdGroupBalance100
import EarlyPureNumericGrid102

/-! A scalar third-gap criterion, directly to the original grid. The
number of hypotheses does not depend on the number of owners. In particular
there are no input owner words, enumerations, masks, or rank hypotheses. -/

namespace RectangularH3.EarlyTransport46
theorem grid_of_third_scalar107 {a b m r σ n₁ n₂ N₁ N₂ k V T zlo zhi U₁ U₂ : ℕ}
    (ha : 8 ≤ a) (hb : m+1 ≤ b) (hpar : b=2*m ∨ b+1=2*m)
    (hm : m*a ≤ r) (hm' : r < (m+1)*a)
    (hcnt : n₁+n₂=a) (hnt : a*(b+1)+n₂=2*r)
    (hn₁ : 4≤n₁) (hn₂ : 4≤n₂)
    (hmass : N₁+N₂=r)
    (hpar₁ : b+1=2*m → N₁=n₁*m) (hpar₂ : b=2*m → N₂=n₂*(m+1))
    (hσ : σ+a*b*(a+b+1)=r*(2*a+2*b-1))
    (hX : r ≤ (b-m-1)*(a-1)+b+2)
    (hlo : zlo + 2*k*a + a + a*r ≤ a*((b-m-1)*(a-1)+b+2)+σ+1)
    (hhi : a*((b-m)*a+b+1)+σ+a ≤ zhi + 2*k*a + a*r + 1)
    (hK : 2*(zhi+2*k*a) + 5*(a-1)*a ≤ (b-m-1)*(a-1)*a)
    (hk : k≤10) (hV : V+k*a=N₂) (hT : N₁+2*V=T) (ht : 0<T)
    (hq₁ : 7*(a*T) ≤ N₁*zlo) (hq₂ : 10*(a*T) ≤ V*zlo+k*(a*T))
    (hu₁ : N₁*zhi+a*T ≤ U₁*(a*T)) (hu₂ : V*zhi+k*(a*T) ≤ U₂*(a*T))
    (hs₁ : ((a-1)/n₁+2)*3 ≤ m) (hs₂ : ((a-1)/n₂+2)*5 ≤ b-m+1)
    (hh₁ : (a+n₁-1)*3+((b-m+1)+2*U₁) ≤ N₁)
    (hh₁' : (a+n₁-1)*3+(2*(b-m+1)+U₁) ≤ N₁)
    (hh₂ : (a+n₂-1)*5+((m+1)+2*U₂) ≤ N₂)
    (hh₂' : (a+n₂-1)*5+(2*(m+1)+U₂) ≤ N₂) :
    GridSpan a b (a+b+1) r := by
  classical
  let M := balancedOwner100 a r
  let c := a+b+1
  let n (j : Bool) := if j then n₂ else n₁
  let S (j : Bool) := if j then m+1 else b-m+1
  let U (j : Bool) := if j then U₂ else U₁
  let w (j : Bool) := if j then 2 else 1
  let Z (g : Fin a) := (thirdX100 b c r M g).toNat + balancedOwner100 a σ g
  have ha0 : 0<a := by omega
  obtain ⟨hM,d,cls,hd,h₁,h₂,hN₁,hN₂⟩ :=
    third_owner_groups107 ha hpar hm hm' hcnt hnt hn₁ hmass hpar₁ hpar₂
  have hR : (∑ i,M i)=r := balanced_owner_total100 ha0
  have hpair (g : Fin a) : b+1 ≤ M g+M ((finRotate a).symm g) ∧
      M g+M ((finRotate a).symm g) ≤ b+2 := by
    have h := hd ((finRotate a).symm g)
    rw [(finRotate a).apply_symm_apply] at h
    change M ((finRotate a).symm g)+M g=b+(if d ((finRotate a).symm g) then 2 else 1) at h
    split at h <;> omega
  have hr (g : Fin a) : M g+M ((finRotate a).symm g) ≤ r := by
    rw [←hR]
    exact third_pair_le_total100 M g (cyclic_prev_ne98 (by omega) g)
  have he (g : Fin a) : a-1 ≤ c-(M g+M ((finRotate a).symm g)) := by
    have := hpair g
    dsimp only [c]
    omega
  have hct (g : Fin a) : M g+M ((finRotate a).symm g) < c := by
    have := he g
    omega
  have hbound (g : Fin a) : m ≤ M g ∧ M g ≤ m+1 := hM g
  have bm (g : Fin a) : M g ≤ b := (hbound g).2.trans hb
  have hfull (g : Fin a) : b ≤ M g+M (finRotate a g) := (hd g).symm ▸ Nat.le_add_right _ _
  have hw (i : Fin a) : w (d i)=M i+M (finRotate a i)-b := by
    change w (d i)=balancedOwner100 a r i+balancedOwner100 a r (finRotate a i)-b
    rw [hd,Nat.add_sub_cancel_left]
  have hsigned : (σ:ℤ)=(r:ℤ)*((a:ℤ)+b+c-2)-(a:ℤ)*b*c := by
    have hh : (σ:ℤ)+(a:ℤ)*b*c=(r:ℤ)*((2*a+2*b-1 : ℕ) : ℤ) := by exact_mod_cast hσ
    have hden : ((2*a+2*b-1 : ℕ) : ℤ)=(a:ℤ)+b+c-2 := by
      rw [Nat.cast_sub (by omega : 1≤2*a+2*b)]
      simp only [c,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      omega
    rw [hden] at hh
    exact eq_sub_of_add_eq hh
  have hz (g : Fin a) : 0 ≤ thirdX100 b c r M g ∧ zlo+2*k*a ≤ a*Z g ∧
      a*Z g ≤ zhi+2*k*a ∧ 2*Z g+5*(a-1) ≤ (b-m-1)*(a-1) :=
    third_scaled_demand107 ha M g (hbound g) (hpair g) (hr g) hX hlo hhi hK
  have hsum : (∑ g,Z g)=N₁+2*N₂ := by
    exact (third_padded_group_balance100 M d n cls (balancedOwner100 a σ)
      (balanced_owner_total100 ha0) hR hsigned bm hfull (fun g => (hct g).le)
      hr (fun g => (hz g).1) hw).trans (congrArg₂ (· + ·) hN₁ (congrArg (2*·) hN₂))
  obtain ⟨Q₁,Q₂,hQ₁,hQ₂,hQ⟩ := third_reserve_quotas107 ha0 Z hsum
    (fun g => (hz g).2.1) (fun g => (hz g).2.2.1) hk hV hT ht hq₁ hq₂ hu₁ hu₂
  let Q (j : Bool) := if j then Q₂ else Q₁
  have hn (j : Bool) : 4≤n j := by cases j; exact hn₁; exact hn₂
  apply grid_of_pure_numeric_transport102 ha M hR d Q n w S U cls hn
  · intro j; cases j <;> simp only [n,Bool.false_eq_true,if_false,if_true] <;> omega
  · intro j; cases j; exact fun i => (h₁ i).2; exact fun i => (h₂ i).2
  · intro j; cases j; exact fun g => (hQ g).2.2.2.1; exact fun g => (hQ g).2.2.2.2
  · intro j; cases j; exact hN₁.trans hQ₁.symm; exact hN₂.trans hQ₂.symm
  · intro j i
    rw [paper_sender_degree102 ha0 (by have := hn j; omega)]
    cases j
    · exact hs₁.trans (h₁ i).1
    · exact hs₂.trans (h₂ i).1
  · intro j; cases j; exact fun g => (hQ g).2.1; exact fun g => (hQ g).2.2.1
  · intro j; cases j; exact hh₁.trans_eq hQ₁.symm; exact hh₂.trans_eq hQ₂.symm
  · intro j; cases j; exact hh₁'.trans_eq hQ₁.symm; exact hh₂'.trans_eq hQ₂.symm
  · exact bm
  · exact hct
  · exact fun g => (Nat.le_succ b).trans (hpair g).1
  · exact hw
  · intro g j
    apply le_trans _ (he g)
    cases j <;> simp only [w,Bool.false_eq_true,if_false,if_true] <;> omega
  · intro g
    have hh := third_slot_ceiling107 (q₁:=Q₁ g) (q₂:=Q₂ g) (k₀:=b-m-1) (K:=b-M g) ha (he g)
      (by have := hbound g; omega) (by rw [(hQ g).1]; exact (hz g).2.2.2)
    rw [Fintype.sum_bool,Nat.add_comm]
    exact hh
  · intro g
    rw [hR]
    have hh : thirdX100 b c r M g ≤ (Z g:ℤ) := by dsimp only [Z]; omega
    rw [←(hQ g).1] at hh
    simpa [Fintype.sum_bool,w,Q,add_comm,thirdX100] using hh

#print axioms grid_of_third_scalar107
end RectangularH3.EarlyTransport46
