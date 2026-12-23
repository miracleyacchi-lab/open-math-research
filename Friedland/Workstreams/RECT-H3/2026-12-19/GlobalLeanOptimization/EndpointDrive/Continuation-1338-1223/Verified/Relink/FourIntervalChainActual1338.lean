import FourIntervalCarryActual1338
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix Polynomial
open Polynomial
noncomputable section

/-- Actual contiguous intervals of length q*l+v, truncated only at k*l.
The exact shared coefficients propagate forward support then backward
zero. No assumption that separate copies of a shared column are free. -/
theorem interval_chain_actual_zero1338 {l q v k J : ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hBefore:(J-1)*(q*l+v)<k*l) (hCover:k*l≤J*(q*l+v))
    (π : Equiv.Perm (Fin l)) (hπ : ∀j,(π j).val=(j.val+v)%l)
    (β:Fin l→ℂ) (hβ:∀j,β j≠0) (X₀:ℕ→Fin l→ℂ)
    (hImage : ∀ i, i<J →
      ∃ g:Fin l→ℂ[X],
        cyclicPolyMatrix1338 π β (carryDegrees1338 l q v)*ᵥg =
          intervalPoly1338 X₀ ((i*(q*l+v))/l)
            (intervalWidth1338 l (i*(q*l+v)) (min ((i+1)*(q*l+v)) (k*l)))) :
    ∀ r, r<k → ∀ x, X₀ r x=0 := by
  let m := q*l+v
  let a (i:ℕ) := i*m
  let b (i:ℕ) := min ((i+1)*m) (k*l)
  let W (i:ℕ) := intervalWidth1338 l (a i) (b i)
  let s (i:ℕ) := intervalCarry1338 l (a i)
  let f (i:ℕ) := intervalPoly1338 X₀ (a i/l) (W i)
  have hm : 0<m := by dsimp [m];omega
  have hnext (i:ℕ) : a (i+1)=a i+m := by simp [a,Nat.add_mul]
  have hsmall (i:ℕ) (hi:i<J) : a i<k*l := by
    have hh := Nat.mul_le_mul_right m (show i≤J-1 by omega)
    exact hh.trans_lt hBefore
  have hnon (i:ℕ) (hi:i<J) : a i<b i := by
    unfold b
    apply lt_min
    · change a i<a (i+1)
      rw [hnext];omega
    · exact hsmall i hi
  have hfull (i:ℕ) (hi:i+1<J) : b i=a (i+1) :=
    min_eq_left (Nat.le_of_lt (hsmall (i+1) hi))
  have hlast : b (J-1)=k*l := by
    unfold b
    rw [show J-1+1=J by omega]
    exact min_eq_right hCover
  have hlocal (i:ℕ) (hi:i<J) : ∃g:Fin l→ℂ[X],
      cyclicPolyMatrix1338 π β (carryDegrees1338 l q v)*ᵥg=f i := hImage i hi
  have hcarry (i:ℕ) (hi:i+1<J)
      (hfirst:s i≠0→∀x:Fin l,x.val<l-s i→(f i x).coeff 0=0) :
      (∀x:Fin l,x.val<l-s (i+1)→(f i x).coeff (W i-1)=0) ∧
      ((∀x:Fin l,(f i x).coeff (W i-1)=0)→f i=0) := by
    obtain ⟨g,hg⟩:=hlocal i (by omega)
    have hf : b i=a i+q*l+v := by
      rw [hfull i hi,hnext]
      simp [m,Nat.add_assoc]
    have hs' : intervalCarry1338 l (a i+q*l+v)=s (i+1) := by rw [←hf,hfull i hi]
    have hW : intervalWidth1338 l (a i) (a i+q*l+v)=W i := by rw [←hf]
    have h := interval_full_carry_actual1338 (a:=a i) hl hq hv hvl π hπ β hβ X₀ g
    dsimp only at h
    rw [hW,hs'] at h
    exact h hg hfirst
  have hshared (i:ℕ) (hi:i+1<J) (hh:b i%l≠0) (x:Fin l) :
      (f i x).coeff (W i-1)=(f (i+1) x).coeff 0 := by
    have h := interval_poly_adjacent1338 hl (hnon i (by omega))
      (show b i<b (i+1) by rw [hfull i hi];exact hnon (i+1) hi) hh X₀ x
    change (intervalPoly1338 X₀ (a i/l) (W i) x).coeff (W i-1)=
      (intervalPoly1338 X₀ (a (i+1)/l) (W (i+1)) x).coeff 0
    unfold W
    rw [hfull i hi] at h ⊢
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
        rw [←hfull i hi,hzero,if_pos rfl]
      exact (hshared i hi hh x).symm.trans ((hcarry i hi (ih (by omega))).1 x hx)
  have hLast : f (J-1)=0 := by
    have hlen : k*l-a (J-1)≤q*l+v := by
      have he : a (J-1)+m=J*m := by
        rw [←hnext]
        congr 1;omega
      change k*l≤J*m at hCover
      dsimp [m] at *
      omega
    obtain ⟨g,hg⟩:=hlocal (J-1) (by omega)
    have h := interval_final_zero_actual1338 (a:=a (J-1)) (k:=k) hl hq hvl
      (hsmall (J-1) (by omega)) hlen π hπ β hβ X₀ g
    have he : intervalWidth1338 l (a (J-1)) (k*l)=W (J-1) := by rw [←hlast]
    dsimp only at h
    rw [he] at h
    exact h hg (hStart (J-1) (by omega))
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
        have hc := hcarry i hi' (hStart i hi)
        apply hc.2
        intro x
        by_cases hh : b i%l=0
        · have hs0 : s (i+1)=0 := by
            unfold s intervalCarry1338
            rw [←hfull i hi',hh,if_pos rfl]
          apply hc.1 x
          rw [hs0,Nat.sub_zero]
          exact x.isLt
        · rw [hshared i hi' hh x,hF]
          rfl
  intro r hr x
  let p:=r*l
  let i:=p/m
  have hp : p<k*l := Nat.mul_lt_mul_of_pos_right hr hl
  have hi : i<J := (Nat.div_lt_iff_lt_mul hm).mpr (hp.trans_le hCover)
  have hPa : a i≤p := Nat.div_mul_le_self p m
  have hPb : p<b i := by
    unfold b
    apply lt_min _ hp
    exact (Nat.div_lt_iff_lt_mul hm).mp (by dsimp [i];omega)
  have hpdiv : p/l=r := by dsimp [p];exact Nat.mul_div_cancel r hl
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

#print axioms interval_chain_actual_zero1338
end
end RectangularH3.Four.V24
