import FourIntervalChainActual1338
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix Polynomial
open Polynomial
noncomputable section

/-- V24 §6.159 underfilled end: every kernel vector is determined
by the untouched coordinate tail. A partial last shared column is
read in the original column-major coordinates, not a new free column. -/
theorem interval_prefix_tail_zero1405 {l q v k J : ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hLen:J*(q*l+v)≤k*l)
    (π : Equiv.Perm (Fin l)) (hπ : ∀j,(π j).val=(j.val+v)%l)
    (β:Fin l→ℂ) (hβ:∀j,β j≠0) (X₀:ℕ→Fin l→ℂ)
    (hImage : ∀ i, i<J →
      ∃ g:Fin l→ℂ[X],
        cyclicPolyMatrix1338 π β (carryDegrees1338 l q v)*ᵥg =
          intervalPoly1338 X₀ ((i*(q*l+v))/l)
            (intervalWidth1338 l (i*(q*l+v)) ((i+1)*(q*l+v))))
    (hTail : ∀ r, r<k → ∀ x:Fin l, J*(q*l+v)≤r*l+x.val → X₀ r x=0) :
    ∀ r, r<k → ∀ x, X₀ r x=0 := by
  let m := q*l+v
  let a (i:ℕ) := i*m
  let b (i:ℕ) := (i+1)*m
  let W (i:ℕ) := intervalWidth1338 l (a i) (b i)
  let s (i:ℕ) := intervalCarry1338 l (a i)
  let f (i:ℕ) := intervalPoly1338 X₀ (a i/l) (W i)
  have hm : 0<m := by dsimp [m];omega
  have hnext (i:ℕ) : a (i+1)=a i+m := by simp [a,Nat.add_mul]
  have hnon (i:ℕ) : a i<b i := by
    change a i<a (i+1)
    rw [hnext];omega
  have hfull (i:ℕ) : b i=a (i+1) := rfl
  have hlast : b (J-1)=J*m := by
    unfold b
    rw [show J-1+1=J by omega]
  have hlocal (i:ℕ) (hi:i<J) : ∃g:Fin l→ℂ[X],
      cyclicPolyMatrix1338 π β (carryDegrees1338 l q v)*ᵥg=f i := hImage i hi
  have hcarry (i:ℕ) (hi:i<J)
      (hfirst:s i≠0→∀x:Fin l,x.val<l-s i→(f i x).coeff 0=0) :
      (∀x:Fin l,x.val<l-s (i+1)→(f i x).coeff (W i-1)=0) ∧
      ((∀x:Fin l,(f i x).coeff (W i-1)=0)→f i=0) := by
    obtain ⟨g,hg⟩:=hlocal i (by omega)
    have hf : b i=a i+q*l+v := by
      rw [hfull i,hnext]
      simp [m,Nat.add_assoc]
    have hs' : intervalCarry1338 l (a i+q*l+v)=s (i+1) := by rw [←hf,hfull i]
    have hW : intervalWidth1338 l (a i) (a i+q*l+v)=W i := by rw [←hf]
    have h := interval_full_carry_actual1338 (a:=a i) hl hq hv hvl π hπ β hβ X₀ g
    dsimp only at h
    rw [hW,hs'] at h
    exact h hg hfirst
  have hshared (i:ℕ) (_hi:i+1<J) (hh:b i%l≠0) (x:Fin l) :
      (f i x).coeff (W i-1)=(f (i+1) x).coeff 0 := by
    have h := interval_poly_adjacent1338 hl (hnon i)
      (show b i<b (i+1) by rw [hfull i];exact hnon (i+1)) hh X₀ x
    change (intervalPoly1338 X₀ (a i/l) (W i) x).coeff (W i-1)=
      (intervalPoly1338 X₀ (a (i+1)/l) (W (i+1)) x).coeff 0
    unfold W
    rw [hfull i] at h ⊢
    exact h
  have hStart (i:ℕ) (hi:i<J) :
      s i≠0→∀x:Fin l,x.val<l-s i→(f i x).coeff 0=0 := by
    induction i with
    | zero =>
      intro h
      simp [s,a,intervalCarry1338] at h
    | succ i ih =>
      intro hne x hx
      have hh : b i%l≠0 := by
        intro hzero
        apply hne
        unfold s intervalCarry1338
        rw [←hfull i,hzero,if_pos rfl]
      exact (hshared i hi hh x).symm.trans ((hcarry i (by omega) (ih (by omega))).1 x hx)
  have hLast : f (J-1)=0 := by
    let j:=J-1
    have hj:j<J := by dsimp [j];omega
    have hc:=hcarry j hj (hStart j hj)
    apply hc.2
    intro x
    by_cases hh : b j%l=0
    · have hs0 : s (j+1)=0 := by unfold s intervalCarry1338;rw [←hfull j,hh,if_pos rfl]
      exact hc.1 x (by rw [hs0,Nat.sub_zero];exact x.isLt)
    · by_cases hx:x.val<l-s (j+1)
      · exact hc.1 x hx
      · have hsx : l-s (j+1)=b j%l := by
          unfold s intervalCarry1338
          rw [←hfull j,if_neg hh]
          have ht:=Nat.mod_lt (b j) hl
          omega
        have hcol : (b j-1)/l=b j/l := interval_shared_col1338 hl hh
        have hidx : a j/l+(W j-1)=(b j-1)/l := interval_last_column1338 (hnon j)
        have hr : b j/l<k := by
          have hb : b j=J*m := hlast
          change J*m≤k*l at hLen
          have hb' : b j<l*k := by
            rw [Nat.mul_comm]
            by_contra! h
            have he : b j=k*l := by omega
            exact hh (by rw [he,Nat.mul_mod_left])
          exact (Nat.div_lt_iff_lt_mul hl).2 (by simpa [Nat.mul_comm] using hb')
        have ht : J*(q*l+v)≤(b j/l)*l+x.val := by
          have hmod:=Nat.mod_add_div (b j) l
          rw [Nat.mul_comm l (b j/l)] at hmod
          have hb:b j=J*m:=hlast
          rw [hsx] at hx
          change J*m≤_
          omega
        change (intervalPoly1338 X₀ (a j/l) (W j) x).coeff (W j-1)=0
        rw [interval_poly_coeff1338,if_pos (Nat.sub_lt (intervalWidth_pos1338 l (a j) (b j)) (by decide)),hidx,hcol]
        exact hTail _ hr x ht
  have hBack (n i:ℕ) (hi:i<J) (hn:J-1-i≤n) : f i=0 := by
    induction n generalizing i with
    | zero =>
      have he : i=J-1 := by omega
      rw [he];exact hLast
    | succ n ih =>
      by_cases he:i=J-1
      · rw [he];exact hLast
      · have hi' : i+1<J := by omega
        have hF := ih (i+1) hi' (by omega)
        have hc := hcarry i (by omega) (hStart i hi)
        apply hc.2
        intro x
        by_cases hh : b i%l=0
        · have hs0 : s (i+1)=0 := by
            unfold s intervalCarry1338
            rw [←hfull i,hh,if_pos rfl]
          apply hc.1 x
          rw [hs0,Nat.sub_zero]
          exact x.isLt
        · rw [hshared i hi' hh x,hF]
          rfl
  intro r hr x
  let p:=r*l+x.val
  by_cases hp : J*m≤p
  · exact hTail r hr x hp
  have hpJ : p<J*m := by omega
  let i:=p/m
  have hi : i<J := (Nat.div_lt_iff_lt_mul hm).mpr hpJ
  have hPa : a i≤p := Nat.div_mul_le_self p m
  have hPb : p<b i := (Nat.div_lt_iff_lt_mul hm).mp (by dsimp [i];omega)
  have hpdiv : p/l=r := by
    dsimp [p]
    rw [Nat.mul_comm r l,Nat.mul_add_div hl]
    simp [Nat.div_eq_of_lt x.isLt]
  have hA : a i/l≤r := by rw [←hpdiv];exact Nat.div_le_div_right hPa
  have hB : r≤(b i-1)/l := by rw [←hpdiv];exact Nat.div_le_div_right (by omega)
  let u:=r-a i/l
  have hu:u<W i := by unfold u W intervalWidth1338;omega
  have hidx : a i/l+u=r := by unfold u;omega
  have hz : f i=0 := hBack (J-1-i) i hi le_rfl
  have hc := congrArg (fun F : Fin l→ℂ[X] => (F x).coeff u) hz
  change (intervalPoly1338 X₀ (a i/l) (W i) x).coeff u=0 at hc
  rw [interval_poly_coeff1338,if_pos hu,hidx] at hc
  exact hc

#print axioms interval_prefix_tail_zero1405
end
end RectangularH3.Four.V24
