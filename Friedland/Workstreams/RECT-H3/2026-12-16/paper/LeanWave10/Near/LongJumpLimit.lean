import PlateauEndpoint

namespace RectangularH3
open scoped Nat

/-- The single new slice row-and-column construction cannot resolve
a residual long-axis format. This is an exact critical-rank obstruction
to that proof route, not an obstruction to H3. -/
theorem long_jump_limit {a b c k : ℕ} (hs : Strict a b (c+1))
    (hl : L a b≤c+1) (hk : 0<k) (hka : k≤a) (hkb : k≤b)
    (hcorner : (a-k)*(b-k)≤expected a b c)
    (hjump : expected a b (c+1)=expected a b c+k) :
    k=1 ∧ deficit a b (c+1)≤L a b := by
  let p := a*b
  let r := expected a b c
  let D := L a b+c+1
  have ha := hs.first
  have hab := hs.ordered₁
  have hbc : b<c := by unfold L at hl; omega
  have hpre : Strict a b c :=
    ⟨ha,hab,hbc,(Nat.lt_succ_self c).trans hs.upper⟩
  have hr := expected_pos_lt_product hpre
  have hr1 := expected_pos_lt_product hs
  have hD : 0<D := by dsimp [D]; omega
  have hden : a+b+c-2=D-1 := by dsimp [D,L]; omega
  have hden' : a+b+(c+1)-2=D := by dsimp [D,L]; omega
  have hbound : p*c≤(D-1)*r := by
    have hh := (ceilDiv_le_iff_le_mul (by unfold L at *; dsimp [D]; omega : 0<D-1)).1
      (show p*c ⌈/⌉ (D-1) ≤ r by dsimp [p,r,expected]; rw [hden])
    exact hh
  have hlow : D*(r+k-1)<p*(c+1) := by
    have hC := (ceil_eq_iff hD hr1.1).1
      (show p*(c+1) ⌈/⌉ D=expected a b (c+1) by dsimp [p,expected]; rw [hden'])
    rw [hjump] at hC
    exact hC.1
  have hcut : D*(k-1)+r < p := by
    have h₁ : D*(r+k-1)=D*r+D*(k-1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have h₂ : D*r=(D-1)*r+r := by
      simpa [Nat.add_mul] using congrArg (fun x : ℕ => x*r) (show D=(D-1)+1 by omega)
    rw [h₁,h₂,Nat.mul_succ] at hlow
    omega
  have hprod : p = (a-k)*(b-k) + k*(a+b-k) := by
    dsimp [p]
    obtain ⟨u,hu⟩ : ∃ u, a=k+u := ⟨a-k,by omega⟩
    obtain ⟨v,hv⟩ : ∃ v, b=k+v := ⟨b-k,by omega⟩
    rw [hu,hv,show k+u-k=u by omega,show k+v-k=v by omega,
      show k+u+(k+v)-k=k+u+v by omega]
    ring
  have he : p-r≤k*(a+b-k) := by change (a-k)*(b-k)≤r at hcorner; omega
  have k1 : k=1 := by
    by_contra! H
    have htwo : 2≤k := by omega
    have h₂L : 2*L a b≤D := by dsimp [D]; omega
    have hle : k*(a+b-k)≤D*(k-1) := calc
      k*(a+b-k) ≤ k*L a b := Nat.mul_le_mul_left _ (by unfold L; omega)
      _ ≤ (2*(k-1))*L a b := Nat.mul_le_mul_right _ (by omega)
      _ = (2*L a b)*(k-1) := by ring
      _ ≤ D*(k-1) := Nat.mul_le_mul_right _ h₂L
    omega
  refine ⟨k1,?_⟩
  unfold deficit
  rw [hjump,k1]
  rw [k1,Nat.one_mul] at he
  unfold L
  omega

#print axioms long_jump_limit
end RectangularH3
