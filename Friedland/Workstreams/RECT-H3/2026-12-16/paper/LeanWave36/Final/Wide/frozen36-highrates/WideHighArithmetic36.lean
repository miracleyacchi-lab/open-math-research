import Mathlib.Data.Nat.ModEq
import Lean.Elab.Tactic.Omega

/-! A pole count at least the denominator allows the height CRT
representative to start at one, rather than at q. The one-row
representative must switch to a different owner charge. -/
namespace RectangularH3.Wide29
variable {a q s e n j : ℕ}

theorem small_residue (hq : 2≤q) (hs : 1≤s) (hcop : Nat.Coprime q s)
    (hj : 1≤j) (hj' : j≤q) (ha : (q+j-1)*s+2≤a) :
    ∃ e k : ℕ, j≤e ∧ e≤q+j-1 ∧ a=e*s+2+q*k := by
  let z := Nat.chineseRemainder hcop (a-2) 0
  have hz : z.val<q*s := Nat.chineseRemainder_lt_mul hcop _ _ (by omega) (by omega)
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp z.property.2
  have h₀ : v<q := Nat.lt_of_mul_lt_mul_right
    (show v*s<q*s by rw [Nat.mul_comm v s,←hv];exact hz)
  let e := if v<j then q+v else v
  have h₁ : e*s ≡ a-2 [MOD q] := by
    unfold e
    split
    · rw [Nat.add_mul,Nat.modulus_mul_add_modEq_iff,Nat.mul_comm v s,←hv]
      exact z.property.1
    · rw [Nat.mul_comm v s,←hv]
      exact z.property.1
  obtain ⟨k,hk⟩ := h₁.dvd'
  have hb : j≤e ∧ e≤q+j-1 := by unfold e;split <;> omega
  have h₂ := Nat.mul_le_mul_right s hb.2
  exact ⟨e,k,hb.1,hb.2,by omega⟩

theorem high_one_plan (hq : 4≤q) (hs : q≤s) :
    ∃ t n : ℕ, 1≤n ∧ n≤q ∧ t*(q-1)+(q-n)=q+s ∧ t+n≤s := by
  let u := s/(q-1)
  let v := s%(q-1)
  let n := q-1-v
  have hu : 1≤u := Nat.div_pos (by omega) (by omega)
  have hv : v<q-1 := Nat.mod_lt _ (by omega)
  have he : (q-1)*u+v=s := Nat.div_add_mod _ _
  have hn : 1≤n := by unfold n;omega
  have hn' : n≤q-1 := Nat.sub_le _ _
  have hm : (u+1)*(q-1)+(q-n)=q+s := by
    rw [Nat.succ_mul,Nat.mul_comm u (q-1)]
    unfold n;omega
  refine ⟨u+1,n,hn,by omega,hm,?_⟩
  by_cases h : u=1
  · rw [h,Nat.mul_one] at he;unfold n;omega
  have h₁ := Nat.mul_le_mul_left (q-2) (show 2≤u by omega)
  have h₂ : (q-2)*u+u=(q-1)*u := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,show q-2+1=q-1 by omega]
  omega

theorem high_two_plan (hq : 4≤q) (hs : q≤s) :
    ∃ t n : ℕ, 2≤n ∧ n≤q ∧ t*(q-2)+(q-n)=q+s ∧ 2*t+n≤2*s+2 := by
  let u := (s+1)/(q-2)
  let v := (s+1)%(q-2)
  let n := q-1-v
  have hv : v<q-2 := Nat.mod_lt _ (by omega)
  have he : (q-2)*u+v=s+1 := Nat.div_add_mod _ _
  have h₁ := Nat.mul_le_mul_right u (show 2≤q-2 by omega)
  have hm : (u+1)*(q-2)+(q-n)=q+s := by
    rw [Nat.succ_mul,Nat.mul_comm u (q-2)]
    unfold n;omega
  exact ⟨u+1,n,by unfold n;omega,by unfold n;omega,hm,by unfold n;omega⟩

theorem high_room (_hq : 4≤q) (hs : q≤s) (he : 1≤e) (hn : 1≤n)
    (hn' : 2≤e ∨ 2≤n) : q+e*s≤(e*s+1)*(e*n)+n := by
  have h₀ : 2≤e*n := by
    have h₁ := Nat.le_mul_of_pos_left n he
    have h₂ := Nat.le_mul_of_pos_right e hn
    omega
  have h₁ := Nat.le_mul_of_pos_left s he
  have h₂ := Nat.mul_le_mul_left (e*s) h₀
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms small_residue
#print axioms high_one_plan
#print axioms high_two_plan
#print axioms high_room
end RectangularH3.Wide29
