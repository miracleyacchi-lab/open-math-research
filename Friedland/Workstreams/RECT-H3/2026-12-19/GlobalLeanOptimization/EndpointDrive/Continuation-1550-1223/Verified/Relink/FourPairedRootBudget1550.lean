import FourV24OddBudget1225
namespace RectangularH3.Four.V24

/-- Original §6.18–19 arithmetic: in q=1 the W block contains at least
2δ positions; in q≥2 the q−1 left factors have enough disjoint half
rows. All bounds come from the exact paired arithmetic already accepted. -/
theorem paired_root_budget1550 {b D k l δ:ℕ}
    (hb:b=k+D+1) (hδ:0<δ) (hδD:δ≤D) (hk:D+3≤k) (hl:D+3≤l)
    (hlm:l<b+D) (hEq:k*l=(b+D)*(D+2)+δ) (hSlack:2*δ+l≤3*D+3) :
    let m:=b+D
    let q:=m/l
    let v:=m%l
    0<q ∧ 0<v ∧ v<l ∧ m=q*l+v ∧
    (q=1→2*δ≤v) ∧ (2≤q→δ≤(l/2)*(q-1)) := by
  dsimp only
  let m:=b+D
  let q:=m/l
  let v:=m%l
  have hl0:0<l := by omega
  have hq:0<q := Nat.div_pos hlm.le hl0
  have hvlt:v<l := Nat.mod_lt _ hl0
  have hm:m=q*l+v := by dsimp[q,v]; nlinarith [Nat.mod_add_div m l]
  have hv:0<v := by
    by_contra! hn
    have hv0:v=0 := by omega
    have hg:k*l=q*l*(D+2)+δ := by
      change k*l=m*(D+2)+δ at hEq
      rw [hm,hv0,add_zero] at hEq
      exact hEq
    have he:=congrArg (fun a:ℕ=>a%l) hg
    have he' : 0=δ := by
      rw [Nat.mul_right_comm q l (D+2),Nat.add_mod,Nat.mul_mod_left,
          Nat.mul_mod_left,zero_add,Nat.mod_eq_of_lt (by omega : δ<l),
          Nat.mod_eq_of_lt (by omega : δ<l)] at he
      exact he
    omega
  refine ⟨hq,hv,hvlt,hm,?_,?_⟩
  · intro h1
    change q=1 at h1
    change 2*δ≤v
    rw [h1,one_mul] at hm
    dsimp[m] at hm
    omega
  · intro h2
    change 2≤q at h2
    change δ≤(l/2)*(q-1)
    by_cases hq2:q=2
    · have hm' : m<3*l := by rw [hm,hq2]; omega
      have hk' : k≤3*(D+2) := by
        by_contra! hn
        have hmul := Nat.mul_le_mul_right l (show 3*(D+2)+1≤k by omega)
        have hml := Nat.mul_lt_mul_of_pos_right hm' (by omega : 0<D+2)
        change k*l=m*(D+2)+δ at hEq
        nlinarith
      have he : k*(l-(D+2))=(2*D+1)*(D+2)+δ := by
        have hd:D+2≤l := by omega
        rw [Nat.mul_sub_left_distrib]
        have hE : k*(D+2)+(2*D+1)*(D+2)+δ=k*l := by
          rw [hEq,hb]
          ring
        omega
      have hu : 2*l>3*D+3 := by
        by_contra! hn
        have hmul := Nat.mul_le_mul_right (l-(D+2)) hk'
        have hsub : l-(D+2)+D+2=l := by omega
        nlinarith
      have hdelta : δ≤l/2 := by omega
      rw [hq2]
      simpa using hdelta
    · have hq3:3≤q := by omega
      have hmul := Nat.mul_le_mul_left (l/2) (show 2≤q-1 by omega)
      omega

#print axioms paired_root_budget1550
end RectangularH3.Four.V24
