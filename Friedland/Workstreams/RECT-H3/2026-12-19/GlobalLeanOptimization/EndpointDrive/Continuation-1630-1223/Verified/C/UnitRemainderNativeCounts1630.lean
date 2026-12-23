import Coverage
import AxisGraphCapacity

namespace RectangularH3.AxisGraph
open scoped BigOperators
noncomputable section
set_option linter.style.haveILetI false

/-- A q=1 residue period of V24 §6.79 using actual multicolour Gale slots.
All colours contain 1 modulo k marks. For k≥3 and s≥2, the balanced
colour sizes are controlled by m≥k+3. The inequality version also
allows additional integer slots in the actual ambient pair space. -/
theorem unit_remainder_native_counts1630 {a b m s k : ℕ}
    (ha : 4≤a) (hk : 3≤k) (hs : 2≤s) (hm : k+3≤m) (hsm : s≤m)
    (htb : k*m+1≤b) (he : s*(k*m+1)≤L a b+k*s) :
    ∃ n D : Fin (k*s+1)→ℕ,
      (∑ g,n g=k*m+1) ∧ (∑ g,D g≤b+(a-3)) ∧
      (∀ g,n g≤D g ∧ 0<D g) ∧
      (k*m+1+Fintype.card {g : Fin (k*s+1) // n g=0}≤b) ∧
      (∀ g,k*m+1-n g≤k*(D g+1)) := by
  let hp : 0<k*s+1 := by omega
  let x (g : Fin (k*s+1)) := visits (m-s) hp g
  let n (g : Fin (k*s+1)) := 1+k*x g
  let D (g : Fin (k*s+1)) := m-x g-1
  have hdouble : 2*k+1≤k*s+1 := by
    have h := Nat.mul_le_mul_left k hs
    rw [Nat.mul_comm k 2] at h
    omega
  have hx (g : Fin (k*s+1)) : (k+1)*x g≤m-2 := by
    have h0 := visits_le (m-s) hp g
    change x g≤(m-s-1)/(k*s+1)+1 at h0
    let u := (m-s-1)/(k*s+1)
    have hq : (2*k+1)*u≤m-s-1 :=
      (Nat.mul_le_mul_right u hdouble).trans (Nat.mul_div_le _ _)
    have hq' : (k+1)*(u+1)≤m-2 := by
      by_cases hu : u=0
      · rw [hu,zero_add,mul_one]
        omega
      · have hk' : k≤k*u := by
          simpa only [mul_one] using Nat.mul_le_mul_left k (show 1≤u from Nat.pos_of_ne_zero hu)
        have he' : (2*k+1)*u=(k+1)*u+k*u := by ring
        rw [he'] at hq
        rw [Nat.mul_add,mul_one]
        omega
    exact (Nat.mul_le_mul_left _ h0).trans hq'
  have hxs : ∑ g,x g=m-s := visits_sum _ _
  have hn : ∑ g,n g=k*m+1 := by
    calc
      _ = (k*s+1)+k*(m-s) := by
        simp [n,Finset.sum_add_distrib,←Finset.mul_sum,hxs]
      _ = _ := by
        have h := Nat.mul_add k (m-s) s
        rw [Nat.sub_add_cancel hsm] at h
        omega
  have hD (g : Fin (k*s+1)) : D g+x g+1=m := by
    dsimp [D]
    have h := hx g
    have h1 : (k+1)*x g=k*x g+x g := by ring
    omega
  have hsum : (∑ g,D g)+(m-s)+(k*s+1)=(k*s+1)*m := by
    have h : (∑ g,(D g+x g+1))=∑ _ : Fin (k*s+1),m :=
      Finset.sum_congr rfl (fun g _=>hD g)
    simpa only [Finset.sum_add_distrib,hxs,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] using h
  have he' : (k*s)*m+s≤L a b+k*s := by
    calc
      _ = s*(k*m+1) := by ring
      _ ≤ _ := he
  have hf : (k*s+1)*m=(k*s)*m+m := by ring
  rw [hf] at hsum
  have hslots : (∑ g : Fin (k*s+1),D g)≤b+(a-3) := by
    have hsum' : (∑ g : Fin (k*s+1),D g)+(k*s+1)=(k*s)*m+s := by omega
    have hS : (∑ g : Fin (k*s+1),D g)+1≤L a b := by omega
    have hL : L a b=b+(a-3)+1 := by unfold L; omega
    rw [hL] at hS
    omega
  refine ⟨n,D,hn,hslots,?_,?_,?_⟩
  · intro g
    have h := hx g
    have h1 : (k+1)*x g=k*x g+x g := by ring
    dsimp [D,n]
    omega
  · letI : IsEmpty {g : Fin (k*s+1) // n g=0} := ⟨fun g=>by
      have h := g.property
      dsimp [n] at h
      omega⟩
    simpa using htb
  · intro g
    have hg : k*(D g+1)+n g=k*m+1 := by
      calc
        _ = k*(D g+x g+1)+1 := by dsimp [n]; ring
        _ = _ := by rw [hD g]
    omega

#print axioms unit_remainder_native_counts1630
end
end RectangularH3.AxisGraph
