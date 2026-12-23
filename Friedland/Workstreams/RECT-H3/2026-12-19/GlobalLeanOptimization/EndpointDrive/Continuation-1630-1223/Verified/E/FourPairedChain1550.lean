import FourPairedFullCarry1550
import FourPairedTail1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section
theorem paired_chain_tail_zero1550 {l q v k J δ:ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hδ:0<δ) (hδl:δ<l) (hEq:k*l=J*(q*l+v)+δ)
    (π:Equiv.Perm (Fin l)) (hπ:∀j,(π j).val=(j.val+v)%l)
    (β:Fin l→ℂ) (hβ:∀j,β j≠0)
    (M:Matrix (Fin l) (Fin l) ℂ[X])
    (hM:∀i j,natDegree (M i j)≤carryDegrees1338 l q v j)
    (hLead:∀i j,(M i j).coeff (carryDegrees1338 l q v j)=if i=π j then β j else 0)
    (h0:∀i j,(M i j).coeff 0=if i=j then 1 else 0)
    (X₀:ℕ→Fin l→ℂ)
    (hImage:∀i,i<J→∃g:Fin l→ℂ[X],M*ᵥg=
      intervalPoly1338 X₀ ((i*(q*l+v))/l)
        (intervalWidth1338 l (i*(q*l+v)) ((i+1)*(q*l+v))))
    (ζ:Fin δ→Fin l→ℂ)
    (hI:Function.Injective (Matrix.of (fun i j=>ζ i (pairedTailIndex1550 hδl.le j))).mulVec)
    (hTailTest:∀i,dotProduct (ζ i) (X₀ (k-1))=0) :
    ∀r,r<k→∀x,X₀ r x=0 := by
  let m:=q*l+v
  let a (i:ℕ):=i*m
  let b (i:ℕ):=(i+1)*m
  let W (i:ℕ):=intervalWidth1338 l (a i) (b i)
  let s (i:ℕ):=intervalCarry1338 l (a i)
  let f (i:ℕ):=intervalPoly1338 X₀ (a i/l) (W i)
  have hm:0<m := by dsimp[m];omega
  have hnext (i:ℕ):a (i+1)=a i+m := by simp[a,Nat.add_mul]
  have hsmall (i:ℕ)(hi:i<J):a i<J*m := Nat.mul_lt_mul_of_pos_right hi hm
  have hnon (i:ℕ)(_hi:i<J):a i<b i := by change a i<a (i+1);rw[hnext];omega
  have hfull (i:ℕ)(_hi:i+1<J):b i=a (i+1):=rfl
  have hlocal (i:ℕ)(hi:i<J):∃g:Fin l→ℂ[X], M*ᵥg=f i:=hImage i hi
  have hcarry (i:ℕ) (hi:i<J)
      (hfirst:s i≠0→∀x:Fin l,x.val<l-s i→(f i x).coeff 0=0) :
      (∀x:Fin l,x.val<l-s (i+1)→(f i x).coeff (W i-1)=0) ∧
      ((∀x:Fin l,(f i x).coeff (W i-1)=0)→f i=0) := by
    obtain ⟨g,hg⟩:=hlocal i hi
    have hf:b i=a i+q*l+v := by change a (i+1)=_;rw[hnext];simp[m,Nat.add_assoc]
    have hs':intervalCarry1338 l (a i+q*l+v)=s (i+1):=by rw[←hf]
    have hW:intervalWidth1338 l (a i) (a i+q*l+v)=W i:=by rw[←hf]
    have h:=paired_full_carry1550 (a:=a i) hl hq hv hvl π hπ β hβ M hM hLead h0 X₀ g
    dsimp only at h
    rw[hW,hs'] at h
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
      exact (hshared i hi hh x).symm.trans ((hcarry i (by omega) (ih (by omega))).1 x hx)

  have hJm : J*m+δ=k*l := hEq.symm
  have hk:0<k := by
    by_contra! hh
    have hk0:k=0 := by omega
    rw [hk0,zero_mul] at hJm
    omega
  have hkm : J*m=(k-1)*l+(l-δ) := by
    rw [Nat.sub_mul,Nat.one_mul]
    have hkl:l≤k*l := by nlinarith
    omega
  have hLastS: s J=δ := by
    unfold s intervalCarry1338 a
    rw [hkm,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_eq_of_lt (by omega : l-δ<l),
      Nat.mod_eq_of_lt (by omega : l-δ<l),if_neg (by omega : l-δ≠0)]
    omega
  have hLastCol: (b (J-1)-1)/l=k-1 := by
    have hb:b (J-1)=J*m := by unfold b;rw[show J-1+1=J by omega]
    rw [hb]
    apply Nat.le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul hl).mpr
      rw [show (k-1).succ=k by omega]
      omega
    · apply (Nat.le_div_iff_mul_le hl).mpr
      rw [hkm]
      omega
  have hLast:f (J-1)=0 := by
    have hc:=hcarry (J-1) (by omega) (hStart (J-1) (by omega))
    have hRead (x:Fin l):(f (J-1) x).coeff (W (J-1)-1)=X₀ (k-1) x := by
      change (intervalPoly1338 X₀ (a (J-1)/l) (W (J-1)) x).coeff (W (J-1)-1)=_
      have hW:0<W (J-1):=intervalWidth_pos1338 l _ _
      rw [interval_poly_coeff1338,if_pos (by omega)]
      unfold W
      rw [interval_last_column1338 (hnon (J-1) (by omega)),hLastCol]
    have hSupp:∀x:Fin l,x.val<l-δ→X₀ (k-1) x=0 := by
      intro x hx
      rw [←hRead x]
      apply hc.1
      rwa [show J-1+1=J by omega,hLastS]
    have hZ:=paired_tail_detect1550 hδl.le ζ hI (X₀ (k-1)) hSupp hTailTest
    apply hc.2
    intro x
    rw [hRead,hZ]
    rfl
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
        have hc := hcarry i hi (hStart i hi)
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
  have hp : p<J*m := by
    have hh:=Nat.mul_le_mul_right l (show r≤k-1 by omega)
    change p≤(k-1)*l at hh
    rw [hkm]
    omega
  have hi : i<J := (Nat.div_lt_iff_lt_mul hm).mpr hp
  have hPa : a i≤p := Nat.div_mul_le_self p m
  have hPb : p<b i := by
    unfold b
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


#print axioms paired_chain_tail_zero1550
end
end RectangularH3.Four.V24
