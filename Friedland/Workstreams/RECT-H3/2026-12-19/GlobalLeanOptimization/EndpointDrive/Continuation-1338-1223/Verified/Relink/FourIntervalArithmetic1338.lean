import Target
import Mathlib.Tactic.Linarith
namespace RectangularH3.Four.V24

def intervalWidth1338 (l a b : ℕ) : ℕ := (b-1)/l-a/l+1
def intervalCarry1338 (l a : ℕ) : ℕ := if a%l=0 then 0 else l-a%l

theorem intervalWidth_pos1338 (l a b : ℕ) : 0 < intervalWidth1338 l a b := by
  unfold intervalWidth1338
  omega

theorem interval_last_column1338 {l a b : ℕ} (hab : a<b) :
    a/l+(intervalWidth1338 l a b-1)=(b-1)/l := by
  have hh : a/l≤(b-1)/l := Nat.div_le_div_right (by omega)
  unfold intervalWidth1338
  omega

/-- At a genuine cut inside a column, it is exactly the same original
column, with no independent copy allocated for the next interval. -/
theorem interval_shared_col1338 {l b : ℕ} (hl:0<l) (hr:b%l≠0) :
    (b-1)/l=b/l := by
  have he := Nat.mod_add_div b l
  have hm := Nat.mod_lt b hl
  have hb : b-1=(b%l-1)+l*(b/l) := by omega
  rw [hb,Nat.add_mul_div_left _ _ hl,Nat.div_eq_of_lt (by omega),zero_add]

theorem interval_full_split_arithmetic1338 {l q v a : ℕ}
    (hl : 0<l) (_hq : 0<q) (hv : 0<v) (hvl : v<l) :
    let b := a+q*l+v
    let s := intervalCarry1338 l a
    let s' := intervalCarry1338 l b
    let N := intervalWidth1338 l a b
    (s=0 ∧ N=q+1 ∧ s'=l-v) ∨
      (v≤s ∧ 0<s ∧ N=q+1 ∧ s'=s-v) ∨
      (0<s ∧ s<v ∧ N=q+2 ∧ s'=l-v+s) := by
  let r := a%l
  let b := a+q*l+v
  let s := intervalCarry1338 l a
  let s' := intervalCarry1338 l b
  let N := intervalWidth1338 l a b
  have hr : r<l := Nat.mod_lt a hl
  have he : r+l*(a/l)=a := Nat.mod_add_div a l
  have hb : b=r+v+l*(a/l+q) := by
    dsimp [b]
    rw [Nat.mul_add,Nat.mul_comm l q]
    omega
  have hbpred : b-1=(r+v-1)+l*(a/l+q) := by omega
  have hN : N=(r+v-1)/l+q+1 := by
    unfold N intervalWidth1338
    rw [hbpred,Nat.add_mul_div_left _ _ hl]
    have h (x y z : ℕ) : x+(y+z)-y+1=x+z+1 := by omega
    exact h _ _ _
  have hmod : b%l=(r+v)%l := by rw [hb,Nat.add_mul_mod_self_left]
  have hs : s=(if r=0 then 0 else l-r) := rfl
  have hs' : s'=(if (r+v)%l=0 then 0 else l-(r+v)%l) := by
    unfold s' intervalCarry1338
    rw [hmod]
  change (s=0 ∧ N=q+1 ∧ s'=l-v) ∨
      (v≤s ∧ 0<s ∧ N=q+1 ∧ s'=s-v) ∨
      (0<s ∧ s<v ∧ N=q+2 ∧ s'=l-v+s)
  by_cases hr0 : r=0
  · left
    have hd0 : (r+v-1)/l=0 := Nat.div_eq_of_lt (by omega)
    have hm0 : (r+v)%l=v := by rw [hr0,zero_add,Nat.mod_eq_of_lt hvl]
    rw [hs,hr0,if_pos rfl,hN,hd0,zero_add,hs',hm0,if_neg (by omega : v≠0)]
    exact ⟨rfl,rfl,rfl⟩
  · rw [hs,if_neg hr0]
    by_cases hrv : r+v≤l
    · right;left
      have hd0 : (r+v-1)/l=0 := Nat.div_eq_of_lt (by omega)
      refine ⟨by omega,by omega,by rw [hN,hd0,zero_add],?_⟩
      rw [hs']
      by_cases hh : r+v=l
      · rw [hh,Nat.mod_self,if_pos rfl]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : r+v<l),if_neg (by omega : r+v≠0)]
        omega
    · right;right
      have hd1 : (r+v-1)/l=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm : (r+v)%l=r+v-l := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      refine ⟨by omega,by omega,by rw [hN,hd1];omega,?_⟩
      rw [hs',hm,if_neg (by omega : r+v-l≠0)]
      omega

/-- The paper's final interval ends at the end of a full column.
It either has width ≤q or has width q+1 and remaining initial length
0<s≤v, so §6.13(ii) forces its highest coefficient to vanish. -/
theorem interval_final_split_arithmetic1338 {l q v a k : ℕ}
    (hl : 0<l) (hv : v<l) (ha : a<k*l) (hlen : k*l-a≤q*l+v) :
    intervalWidth1338 l a (k*l)≤q ∨
    (intervalWidth1338 l a (k*l)=q+1 ∧
      0 < intervalCarry1338 l a ∧ intervalCarry1338 l a≤v) := by
  have hk : 0<k := by
    by_contra! hn
    have hh : k=0 := by omega
    rw [hh,zero_mul] at ha
    omega
  have hpred : k*l-1=(k-1)*l+(l-1) := by
    have he : k*l=(k-1)*l+l := by
      have hh := congrArg (fun t : ℕ=>t*l) (show k-1+1=k by omega)
      rw [Nat.add_mul,one_mul] at hh
      exact hh.symm
    omega
  have hd : (k*l-1)/l=k-1 := by
    rw [hpred,Nat.add_comm,Nat.add_mul_div_right _ _ hl,Nat.div_eq_of_lt (by omega),zero_add]
  have hdiv : a/l<k := (Nat.div_lt_iff_lt_mul hl).mpr ha
  have hW : intervalWidth1338 l a (k*l)=k-a/l := by
    unfold intervalWidth1338;rw [hd];omega
  let r:=a%l
  have hr : r<l:=Nat.mod_lt _ hl
  have he : r+l*(a/l)=a := Nat.mod_add_div a l
  have hlen' : (k-a/l)*l≤q*l+v+r := by
    have hkdec : (k-a/l)*l+(a/l)*l=k*l := by
      rw [←Nat.add_mul];congr 1;omega
    rw [Nat.mul_comm l (a/l)] at he
    omega
  have hUpper : k-a/l≤q+1 := by
    by_contra! hn
    have hmm := Nat.mul_le_mul_right l (show q+2≤k-a/l by omega)
    rw [Nat.add_mul] at hmm
    omega
  by_cases hlow : intervalWidth1338 l a (k*l)≤q
  · exact .inl hlow
  · right
    have heq : intervalWidth1338 l a (k*l)=q+1 := by omega
    have hmulEq : (k-a/l)*l=(q+1)*l := by rw [←hW,heq]
    rw [hmulEq,Nat.add_mul,one_mul] at hlen'
    have hrpos : r≠0 := by omega
    unfold intervalCarry1338
    change _ ∧ 0<(if r=0 then 0 else l-r) ∧ (if r=0 then 0 else l-r)≤v
    rw [if_neg hrpos]
    exact ⟨heq,by omega,by omega⟩

#print axioms interval_shared_col1338
#print axioms interval_full_split_arithmetic1338
#print axioms interval_final_split_arithmetic1338
end RectangularH3.Four.V24
