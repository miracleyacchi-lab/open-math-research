import SmallDeficitExactE0258
namespace RectangularH3.Backwards107

/-- The first interior deficit band admits an exact Euclidean identity
at every width, with no lower bound on the first axis other than Strict. -/
theorem first_band_parabolic_identity0812 {a b c s : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=L a b+s) :
    expected a b c*L a b+deficit a b c*((a-1)*s)=
      deficit a b c*expected a b c+a*s*(s+(a-2)) := by
  let e := deficit a b c
  let r := expected a b c
  let l := L a b
  let d := a-2
  have he : e=l+s := hE
  have hL : l=b+d := by dsimp [l,d,L]; have := hs.first; omega
  have hA : a-1+1=a := by have := hs.first; omega
  have hR : r+e=a*b := by
    dsimp [r,e,deficit]
    have := (strict_rank_range0143 hs).2
    omega
  have hAL : a*l=a*b+a*d := by rw [hL,Nat.mul_add]
  have hAE : a*e=r+e+a*d+a*s := by
    rw [he,Nat.mul_add,hAL,←hR]
    omega
  have hAE' : (a-1)*e+e=a*e := by
    calc
      _ = (a-1)*e+1*e := by simp
      _ = ((a-1)+1)*e := by rw [Nat.add_mul]
      _ = a*e := by rw [hA]
  have hx : (a-1)*e=r+a*s+a*d := by omega
  change r*l+e*((a-1)*s)=e*r+a*s*(s+d)
  calc
    _ = r*l+((a-1)*e)*s := by ring
    _ = r*l+(r+a*s+a*d)*s := by rw [hx]
    _ = (l+s)*r+a*s*(s+d) := by ring
    _ = _ := by rw [he]

/-- The exact quotient and slack depend only on the smaller band
parameters, at *all* widths. Natural subtraction retains its original
semantics (no signed-to-truncated replacement). -/
theorem first_band_exact_residue0812 {a b c s : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=L a b+s)
    (hTop : c=expected a b c*L a b/deficit a b c) :
    expected a b c-c=(a-1)*s-a*s*(s+(a-2))/deficit a b c ∧
    expected a b c*L a b-deficit a b c*c=a*s*(s+(a-2))%deficit a b c := by
  let e := deficit a b c
  let r := expected a b c
  let l := L a b
  let p := a*s*(s+(a-2))
  have hpos : 0<e := by dsimp [e]; have := hs.first; have := hs.ordered₁; unfold L at hE; omega
  have hTop' : c=r*l/e := hTop
  have h := first_band_parabolic_identity0812 hs hE
  change r*l+e*((a-1)*s)=e*r+p at h
  have h'' : r*l+e*((a-1)*s)=p+e*r := h.trans (Nat.add_comm _ _)
  have hQ := congrArg (·/e) h''
  rw [Nat.add_mul_div_left _ _ hpos,Nat.add_mul_div_left _ _ hpos,←hTop'] at hQ
  have hM := congrArg (·%e) h''
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at hM
  have heq := Nat.mod_add_div (r*l) e
  rw [hM,←hTop'] at heq
  change r-c=(a-1)*s-p/e ∧ r*l-e*c=p%e
  exact ⟨by omega,by omega⟩

/-- On the parabolic width family, the literal slack is the polynomial
itself (not a loose lower estimate), and rank minus c is (a−1)s. -/
theorem first_band_parabolic_budget0812 {a b c s : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=L a b+s)
    (hTop : c=expected a b c*L a b/deficit a b c)
    (hWide : a*s*(s+(a-2))<deficit a b c) :
    expected a b c-c=(a-1)*s ∧
    expected a b c*L a b-deficit a b c*c=a*s*(s+(a-2)) := by
  have h := first_band_exact_residue0812 hs hE hTop
  rwa [Nat.div_eq_of_lt hWide,Nat.sub_zero,Nat.mod_eq_of_lt hWide] at h

/-- This is the exact slack hypothesis required by the historical
AxisGraph.strict_remainder, and contains no numerical search. -/
theorem first_band_parabolic_remainder_slack0812 {a b c s : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=L a b+s) (hs' : 0<s)
    (hTop : c=expected a b c*L a b/deficit a b c)
    (hWide : a*s*(s+(a-2))<deficit a b c) :
    (expected a b c-c)*(L a b%s)≤
      expected a b c*L a b-deficit a b c*c := by
  obtain ⟨hR,hS⟩ := first_band_parabolic_budget0812 hs hE hTop hWide
  rw [hR,hS]
  calc
    _ ≤ ((a-1)*s)*s := Nat.mul_le_mul_left _ (Nat.mod_lt _ hs').le
    _ ≤ (a*s)*(s+(a-2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right s (by omega)) (by omega)

#print axioms first_band_parabolic_identity0812
#print axioms first_band_exact_residue0812
#print axioms first_band_parabolic_budget0812
#print axioms first_band_parabolic_remainder_slack0812
end RectangularH3.Backwards107
