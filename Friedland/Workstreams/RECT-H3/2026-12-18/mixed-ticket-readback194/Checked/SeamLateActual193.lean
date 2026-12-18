import SmallWideSeamShift192
import SeamSawtooth193

/-! Specializes the sawtooth estimate and the common-shift lemma to
the actual critical rank. The explicit difference formula remains the
input to this bridge; it does not claim the geometric row-4 assertion. -/
namespace RectangularH3.SmallWide
open scoped BigOperators

theorem seam_late_from_actual_recurrence193 {a b c : ℕ}
    (strict : Strict a b c) (ha : 13≤a) (haa : a≤24) (hb : 600≤b)
    (hg : L a b+5≤c) (hu : c+6≤2*L a b) (ht : 3*b≤4*(c-L a b))
    (hl : (17/20:ℝ)*b<(c-L a b:ℕ))
    [NeZero a] (C u : ZMod a → ℕ) (h σ j : ZMod a)
    (hzero : C j=0) (hbit : ∀ i, u i≤1)
    (hq : let m : ℝ := (expected a b c/a:ℕ)
      let D := 2*m-(b:ℝ)
      let t : ℝ := (c-L a b:ℕ)
      let y := t-2*D
      ∀ i, (C i:ℝ)-(C j:ℝ) =
        (m+D)*((((h*(j+1)).val:ℝ)-((h*(i+1)).val:ℝ))/(a:ℝ))+
        (2*m-D-1)*((((h*(j+2)).val:ℝ)-((h*(i+2)).val:ℝ))/(a:ℝ))+
        (m+y+(a:ℝ)-3)*((((h*(j+3)).val:ℝ)-((h*(i+3)).val:ℝ))/(a:ℝ))+
        (seamBinarySlack193 u σ i-seamBinarySlack193 u σ j)) :
    let D := 2*(expected a b c/a)-b
    ∃ sh : Fin D, ∀ i : ZMod a, let d := D+u i+u (i+1)
      let q := (C i+sh.val)/d; let r := (C i+sh.val)%d
      r=0 ∨ q+2≤r := by
  classical
  let m : ℝ := (expected a b c/a:ℕ)
  let D := 2*m-(b:ℝ)
  let t : ℝ := (c-L a b:ℕ)
  let y := t-2*D
  have hL : L a b≤c := by omega
  have htr : t=(c:ℝ)-(L a b:ℝ) := Nat.cast_sub hL
  have hLpos : (0:ℝ)<L a b := by
    exact_mod_cast (by unfold L; omega : 0<L a b)
  have htb : (3:ℝ)*b≤4*t := by
    dsimp only [t]
    exact_mod_cast ht
  have ht0 : 0≤t := Nat.cast_nonneg _
  have htL : t≤L a b := by
    dsimp only [t]
    exact_mod_cast (by omega : c-L a b≤L a b)
  have hb0 : (0:ℝ)≤b := Nat.cast_nonneg _
  have hb600 : (600:ℝ)≤b := by exact_mod_cast hb
  have ha13 : (13:ℝ)≤a := by exact_mod_cast ha
  have ha0 : (0:ℝ)<a := by linarith
  have hfrac : (b:ℝ)*t/(2*(L a b:ℝ)+t)≤(b:ℝ)/3 := by
    apply (div_le_iff₀ (by linarith : 0<2*(L a b:ℝ)+t)).mpr
    nlinarith only [mul_nonneg hb0 (sub_nonneg.mpr htL)]
  have hinv : (2:ℝ)/a≤1 := (div_le_iff₀ ha0).mpr (by linarith)
  have Dhi : D<(b:ℝ)/3+1 := by
    have hh := (seam_owner_round148 strict hL).2.1
    change D<(b:ℝ)*((c:ℝ)-(L a b:ℝ))/(2*(L a b:ℝ)+((c:ℝ)-(L a b:ℝ)))+2/(a:ℝ) at hh
    rw [← htr] at hh
    linarith only [hh,hfrac,hinv]
  obtain ⟨_,Dlo,mlo,_,_,_,_⟩ := upper_smallwide_actual148 strict ha haa hb hg hu ht
  have Dlo' : (262/1000:ℝ)*b<D := Dlo
  have mlo' : (378:ℝ)≤m := by
    dsimp only [m]
    exact_mod_cast mlo
  have hA : 0≤m+D := by linarith only [Dlo',hb0,mlo']
  have hB : 0≤2*m-D-1 := by dsimp [D]; linarith only [hb600]
  have hC : 0≤m+y+(a:ℝ)-3 := by dsimp [y]; linarith only [mlo',htb,Dhi,hb600,ha13]
  have meanZ := seam_discrepancy_of_seven193 h σ C u j m D y (b:ℝ) t
    rfl rfl hA hB hC hzero hbit hq
  let e : Fin a ≃ ZMod a := (ZMod.finEquiv a).toEquiv
  let nxt : Equiv.Perm (Fin a) := e.trans <|
    ({toFun := fun i : ZMod a => i+1, invFun := fun i => i-1,
      left_inv := fun i => by ring, right_inv := fun i => by ring} : Equiv.Perm (ZMod a)).trans e.symm
  have hnext (i : Fin a) : e (nxt i)=e i+1 := by simp [nxt]
  have hs : (∑ i : Fin a, (C (e i):ℝ)) = ∑ i : ZMod a, (C i:ℝ) :=
    e.sum_comp (fun i : ZMod a => (C i:ℝ))
  have meanFin : (∑ i : Fin a, (C (e i):ℝ))/(a:ℝ) ≤
      (1-1/(a:ℝ))*(2*(b:ℝ)+(c-L a b:ℕ)+a-4)/2+4 := by rw [hs]; exact meanZ
  obtain ⟨sh,hsh⟩ := seam_actual_late_shift192 strict ha haa hb hg hu ht hl
    (fun i => C (e i)) (fun i => u (e i)) nxt meanFin
  refine ⟨sh,fun i => ?_⟩
  simpa [hnext] using hsh (e.symm i)

#print axioms seam_late_from_actual_recurrence193
end RectangularH3.SmallWide
