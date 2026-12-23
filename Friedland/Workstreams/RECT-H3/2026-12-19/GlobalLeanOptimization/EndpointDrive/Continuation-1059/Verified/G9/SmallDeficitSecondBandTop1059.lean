import SmallDeficitExactE0258
namespace RectangularH3.Backwards107
/-- Exact second-band identity without truncated signed differences. -/
theorem second_band_parabolic_identity1059 {a b c s : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=2*L a b+s) :
    4*expected a b c*L a b+deficit a b c*((a-2)*s)=
      deficit a b c*(2*expected a b c)+a*s*(2*(a-2)+s) := by
  let e := deficit a b c
  let r := expected a b c
  let l := L a b
  let d := a-2
  have he : e=2*l+s := hE
  have hL : l=b+d := by dsimp [l,d,L]; have := hs.first; omega
  have hA : d+2=a := by dsimp [d]; have := hs.first; omega
  have hR : r+e=a*b := by
    dsimp [r,e,deficit]
    have := (strict_rank_range0143 hs).2
    omega
  have hAE : a*e=2*(r+e)+a*(2*d+s) := by
    calc
      _ = 2*(a*b)+a*(2*d+s) := by rw [he,hL]; ring
      _ = _ := by rw [hR]
  have hDE : d*e+2*e=a*e := by
    rw [←Nat.add_mul,hA]
  have hx : d*e=2*r+a*(2*d+s) := by omega
  change 4*r*l+e*(d*s)=e*(2*r)+a*s*(2*d+s)
  calc
    _ = 4*r*l+(d*e)*s := by ring
    _ = 4*r*l+(2*r+a*(2*d+s))*s := by rw [hx]
    _ = (2*l+s)*(2*r)+a*s*(2*d+s) := by ring
    _ = _ := by rw [he]

/-- The scaled quotient and remainder express true slack, including
its residue modulo four. No restriction on the width or parity. -/
theorem second_band_exact_residue1059 {a b c s : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=2*L a b+s)
    (hTop : c=expected a b c*L a b/deficit a b c) :
    let e := deficit a b c
    let r := expected a b c
    let l := L a b
    let p := a*s*(2*(a-2)+s)
    let slack := r*l-e*c
    4*c+(a-2)*s+4*slack/e=2*r+p/e ∧
      4*slack%e=p%e := by
  dsimp
  let e := deficit a b c
  let r := expected a b c
  let l := L a b
  let p := a*s*(2*(a-2)+s)
  let z := r*l-e*c
  have he : e=2*l+s := hE
  have hpos : 0<e := by
    have := hs.first
    have := hs.ordered₁
    dsimp [l,L] at he
    omega
  have hTop' : c=r*l/e := hTop
  have h := second_band_parabolic_identity1059 hs hE
  change 4*r*l+e*((a-2)*s)=e*(2*r)+p at h
  have hz : r*l=z+e*c := by
    have hq := Nat.mod_add_div (r*l) e
    rw [←hTop'] at hq
    dsimp [z]
    omega
  have hh : 4*z+e*(4*c+(a-2)*s)=p+e*(2*r) := by
    calc
      _ = 4*(z+e*c)*1+e*((a-2)*s) := by ring
      _ = 4*r*l+e*((a-2)*s) := by rw [←hz]; ring
      _ = _ := h.trans (Nat.add_comm _ _)
  have hQ := congrArg (·/e) hh
  rw [Nat.add_mul_div_left _ _ hpos,Nat.add_mul_div_left _ _ hpos] at hQ
  have hM := congrArg (·%e) hh
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at hM
  change 4*c+(a-2)*s+4*z/e=2*r+p/e ∧ 4*z%e=p%e
  exact ⟨by omega,hM⟩
/-- Explicit quotient and literal scaled slack at the true top of the
second band. The residue modulo four is retained, not rounded away. -/
theorem second_band_top_formula1059 {a b c s : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=2*L a b+s)
    (hTop : c=expected a b c*L a b/deficit a b c) :
    let e:=deficit a b c
    let r:=expected a b c
    let l:=L a b
    let p:=a*s*(2*(a-2)+s)
    let q:=2*r+p/e-(a-2)*s
    c=q/4 ∧ 4*(r*l-e*c)=e*(q%4)+p%e := by
  let e:=deficit a b c
  let r:=expected a b c
  let l:=L a b
  let p:=a*s*(2*(a-2)+s)
  let z:=r*l-e*c
  let q:=2*r+p/e-(a-2)*s
  have he : e=2*l+s := hE
  have hpos : 0<e := by
    have := hs.first
    have := hs.ordered₁
    dsimp [l,L] at he
    omega
  have hTop' : c=r*l/e := hTop
  have hz : z=(r*l)%e := by
    have h := Nat.mod_add_div (r*l) e
    rw [←hTop'] at h
    dsimp [z]
    omega
  have hzlt : z<e := by rw [hz]; exact Nat.mod_lt _ hpos
  have h4z : 4*z/e<4 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  obtain ⟨hQ,hM⟩ := second_band_exact_residue1059 hs hE hTop
  change 4*c+(a-2)*s+4*z/e=2*r+p/e at hQ
  change 4*z%e=p%e at hM
  clear hTop hTop'
  let w:=4*z/e
  have hw : w<4 := h4z
  change 4*c+(a-2)*s+w=2*r+p/e at hQ
  have hq : q=4*c+w := by
    change (2*r+p/e)-(a-2)*s=4*c+w
    calc
      _ = (4*c+(a-2)*s+w)-(a-2)*s := congrArg (fun v=>v-(a-2)*s) hQ.symm
      _ = _ := by
        rw [show 4*c+(a-2)*s+w=(4*c+w)+(a-2)*s by ac_rfl,Nat.add_sub_cancel]
  have hc : c=q/4 := by
    rw [hq,show 4*c+w=w+c*4 by ring,Nat.add_mul_div_right _ _ (by decide : 0<4),Nat.div_eq_of_lt hw]
    simp
  have hmod : q%4=w := by
    rw [hq,show 4*c+w=w+c*4 by ring,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hw]
  change q%4=4*z/e at hmod
  have h := Nat.mod_add_div (4*z) e
  rw [hM,←hmod] at h
  change c=q/4 ∧ 4*z=e*(q%4)+p%e
  exact ⟨hc,by omega⟩
#print axioms second_band_top_formula1059
#print axioms second_band_parabolic_identity1059
#print axioms second_band_exact_residue1059
end RectangularH3.Backwards107
