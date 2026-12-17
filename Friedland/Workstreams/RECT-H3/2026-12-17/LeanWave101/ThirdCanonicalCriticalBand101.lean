import ThirdCriticalDeficit101

namespace RectangularH3.EarlyTransport46

private theorem canonical_crossing_aux101 (L E n : Nat)
    (hn : E<(n+1)*(L-n)) :
    ∃ s, s≤n ∧ s*(L-s+1)≤E ∧ E<(s+1)*(L-s) := by
  induction n with
  | zero => exact ⟨0, by omega, by simp, hn⟩
  | succ n ih =>
    by_cases hprev : E<(n+1)*(L-n)
    · obtain ⟨s,h₀,h₁,h₂⟩ := ih hprev
      exact ⟨s,by omega,h₁,h₂⟩
    · have hnL : n+1 ≤ L := by
        by_cases hh : n+1≤L
        · exact hh
        · rw [Nat.sub_eq_zero_of_le (by omega : L≤n+1),Nat.mul_zero] at hn
          omega
      refine ⟨n+1,by omega,?_,hn⟩
      rw [show L-(n+1)+1=L-n by omega]
      omega

/-- Canonical choice requires only an upper endpoint, not a global monotonicity
result for the truncated quadratic. -/
theorem canonical_crossing101 {a b E : Nat} (ha : 0<a)
    (hE : E<a*(a+b-2-(a-1))) :
    ∃ s, s<a ∧ s*(a+b-2-s+1)≤E ∧ E<(s+1)*(a+b-2-s) := by
  have hf : E<(a-1+1)*(a+b-2-(a-1)) := by
    rwa [Nat.sub_add_cancel (by omega : 1≤a)]
  obtain ⟨s,h₀,h₁,h₂⟩ := canonical_crossing_aux101 (a+b-2) E (a-1) hf
  exact ⟨s,by omega,h₁,h₂⟩

/-- Existence of the paper's canonical band for the actual third-gap rank. -/
theorem third_canonical_critical_band101 {a b : Nat} (ha : 4≤a) (hab : a≤b) :
    ∃ s, s<a ∧ s*(a+b-2-s+1)≤a*b-thirdCritical101 a b ∧
      a*b-thirdCritical101 a b<(s+1)*(a+b-2-s) := by
  let L := a+b-2
  let c := a+b+1
  let D := L+c
  let p := a*b
  let R := thirdCritical101 a b
  have hden : a+b+c-2=D := by dsimp [D,L,c]; omega
  have hd : 0<D := by dsimp [D,L,c]; omega
  have hc : 0<c := by dsimp [c]; omega
  have hR : R=(p*c+D-1)/D := by simp only [R,thirdCritical101,p,←hden,c]
  have hN : p*c≤D*R := by
    have hm := Nat.mod_add_div (p*c+D-1) D
    have hr := Nat.mod_lt (p*c+D-1) hd
    rw [←hR] at hm
    omega
  have hD2 : D≤2*c := by dsimp [D,L,c]; omega
  have hP : p≤2*R := by
    apply Nat.le_of_mul_le_mul_right _ hc
    calc
      p*c ≤ D*R := hN
      _ ≤ (2*c)*R := Nat.mul_le_mul_right _ hD2
      _ = (2*R)*c := by ac_rfl
  have hpa : 2*a<p := calc
    2*a < b*a := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ = p := Nat.mul_comm _ _
  apply canonical_crossing101 (by omega : 0<a)
  change p-R < a*(L-(a-1))
  have hL : L-(a-1)=b-1 := by dsimp [L]; omega
  rw [hL]
  have hmul : a*(b-1)+a=p := by
    rw [←Nat.mul_succ]
    change a*(b-1+1)=p
    rw [Nat.sub_add_cancel (by omega : 1≤b)]
  omega

#print axioms canonical_crossing101
#print axioms third_canonical_critical_band101
end RectangularH3.EarlyTransport46
