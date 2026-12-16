import Mathlib.Data.Nat.ModEq
import Lean.Elab.Tactic.Omega

/-! A complete arithmetic plan for the arbitrary-rate theorem.
q need not exceed s. The same congruence chooses the base height
and the lift, while the final incomplete batch is allocated exactly. -/
namespace RectangularH3.Wide29
variable {a q s e n : ℕ}

theorem rate_residue (hq : 2≤q) (hs : 1≤s) (hcop : Nat.Coprime q s)
    (ha : 2*q*s+2≤a) :
    ∃ e k : ℕ, q≤e ∧ e<2*q ∧ a=e*s+2+q*k := by
  let z := Nat.chineseRemainder hcop (a-2) 0
  have hz : z.val<q*s := Nat.chineseRemainder_lt_mul hcop _ _ (by omega) (by omega)
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp z.property.2
  have h₀ : v<q := Nat.lt_of_mul_lt_mul_right
    (show v*s<q*s by rw [Nat.mul_comm v s,←hv];exact hz)
  have h₁ : (q+v)*s ≡ a-2 [MOD q] := by
    rw [Nat.add_mul,Nat.modulus_mul_add_modEq_iff,Nat.mul_comm v s,←hv]
    exact z.property.1
  obtain ⟨k,hk⟩ := h₁.dvd'
  have h₂ := Nat.mul_le_mul_right s (show q+v≤2*q by omega)
  exact ⟨q+v,k,by omega,by omega,by omega⟩

theorem rate_owner_plan (hq : 2≤q) (s : ℕ) :
    ∃ t n : ℕ, 1≤n ∧ n≤q ∧ t*(q-1)+(q-n)=q+s ∧
      q+s≤q*(t+n) ∧ t+n≤q+s := by
  let u := s/(q-1)
  let v := s%(q-1)
  let n := q-1-v
  have hu : u≤s := Nat.div_le_self _ _
  have hv : v<q-1 := Nat.mod_lt _ (by omega)
  have he : (q-1)*u+v=s := Nat.div_add_mod _ _
  have hn : 1≤n := by unfold n;omega
  have hn' : n≤q-1 := Nat.sub_le _ _
  have hm : (u+1)*(q-1)+(q-n)=q+s := by
    rw [Nat.succ_mul,Nat.mul_comm u (q-1)]
    unfold n;omega
  have h₁ := Nat.mul_le_mul_right (u+1) (Nat.sub_le q 1)
  rw [Nat.mul_comm (q-1) (u+1)] at h₁
  have h₂ := Nat.le_mul_of_pos_right q hn
  exact ⟨u+1,n,hn,by omega,hm,by rw [Nat.mul_add];omega,by omega⟩

theorem rate_room (hq : 2≤q) (he : q≤e) (hn : 1≤n) (s : ℕ) :
    q+e*s≤(e*s+1)*(e*n)+n := by
  have h₁ := Nat.le_mul_of_pos_right e hn
  have h₂ := Nat.le_mul_of_pos_right (e*s) (show 0<e*n by omega)
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms rate_residue
#print axioms rate_owner_plan
#print axioms rate_room
end RectangularH3.Wide29
