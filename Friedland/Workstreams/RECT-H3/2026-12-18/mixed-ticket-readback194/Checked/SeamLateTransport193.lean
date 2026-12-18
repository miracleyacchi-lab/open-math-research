import SeamCyclicIdentity193
import SeamLateActual193

/-! Complete the arithmetic pipeline from signed cyclic transport
balances to one common late-seam shift. No geometric lift is assumed
or claimed by this arithmetic theorem. -/
namespace RectangularH3.SmallWide
open scoped Nat

theorem seam_late_from_balances193 {a b c : ℕ} [NeZero a]
    (strict : Strict a b c) (ha : 13≤a) (haa : a≤24) (hb : 600≤b)
    (hg : L a b+5≤c) (hu : c+6≤2*L a b) (ht : 3*b≤4*(c-L a b))
    (hl : (17/20:ℝ)*b<(c-L a b:ℕ))
    (h σ : ZMod a) (S : ZMod a → ℤ)
    (hbal : let u := seamMechanical193 h
      let m : ℝ := (expected a b c/a:ℕ)
      let D := 2*m-(b:ℝ)
      let t : ℝ := (c-L a b:ℕ)
      let y := t-2*D
      let L := (a:ℝ)+b-2
      let H := (h.val:ℝ)/(a:ℝ)
      let R := (a:ℝ)*(m+H)
      let σavg := (m+H)*(2*L+t)-b*(L+t)
      ∀ i : ZMod a, (S i:ℝ)-(S (i-1):ℝ) =
        (m+(u i:ℝ))*(D+(u i:ℝ)+u (i+1)) -
        (((b:ℝ)-m-u (i+2))*(D+y+a-2-u (i+1)-u (i+2))-
        (R-2*m-u (i+1)-u (i+2))+σavg+
        ((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ))) :
    let u := seamMechanical193 h
    let D := 2*(expected a b c/a)-b
    ∃ j : ZMod a, (∀ i, S j≤S i) ∧
      ∃ sh : Fin D, ∀ i : ZMod a,
        let C := (S i-S j).toNat
        let d := D+u i+u (i+1)
        let q := (C+sh.val)/d; let r := (C+sh.val)%d
        r=0 ∨ q+2≤r := by
  classical
  let m : ℝ := (expected a b c/a:ℕ)
  let D := 2*m-(b:ℝ)
  let t : ℝ := (c-L a b:ℕ)
  let u := seamMechanical193 h
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod a)) S
    ⟨0,Finset.mem_univ _⟩
  have hmin (i : ZMod a) := hj i (Finset.mem_univ _)
  let C (i : ZMod a) := (S i-S j).toNat
  have hzero : C j=0 := by simp [C]
  have hC (i : ZMod a) : (C i:ℝ)=(S i:ℝ)-(S j:ℝ) := by
    have hInt : (↑(C i):ℤ) = S i-S j := Int.toNat_of_nonneg (sub_nonneg.mpr (hmin i))
    exact_mod_cast hInt
  have heq (i : ZMod a) : (C i:ℝ)-(C (i-1):ℝ)=(S i:ℝ)-(S (i-1):ℝ) := by
    rw [hC,hC]
    ring
  -- Convert the real width used in the paper into the local scalar
  -- normalization b=2m-D, before applying the discrete identity.
  have hbD : 2*m-D=(b:ℝ) := by dsimp [D]; ring
  have hrec := seam_seven_readback193 h σ C m D t (by
    dsimp only
    intro i
    rw [heq,hbD]
    exact hbal i)
  have hShift := seam_late_from_actual_recurrence193 strict ha haa hb hg hu ht hl
    C u h σ j hzero (seamMechanical_bit193 h) (fun i => hrec i j)
  exact ⟨j,hmin,hShift⟩

/-- Critical-rank normalization of the two scalars in the SEVEN
increment. It uses the literal ceiling rank, not a substituted real
optimum. -/
theorem seam_critical_normalizations193 {a b c : ℕ} [NeZero a]
    (strict : Strict a b c) (hg : L a b≤c) :
    let R := expected a b c
    let m : ℝ := (R/a:ℕ)
    let h : ZMod a := R%a
    let σ := R*(L a b+c)-a*b*c
    let H := (h.val:ℝ)/(a:ℝ)
    let t : ℝ := (c-L a b:ℕ)
    let l := (a:ℝ)+b-2
    (R:ℝ)=(a:ℝ)*(m+H) ∧
    (σ:ℝ)/(a:ℝ)=(m+H)*(2*l+t)-(b:ℝ)*(l+t) := by
  let R := expected a b c
  let m : ℝ := (R/a:ℕ)
  let h : ZMod a := R%a
  let σ := R*(L a b+c)-a*b*c
  let H := (h.val:ℝ)/(a:ℝ)
  let t : ℝ := (c-L a b:ℕ)
  let l := (a:ℝ)+b-2
  have haN : 0<a := Nat.pos_of_ne_zero (NeZero.ne a)
  have haR : (a:ℝ)≠0 := by exact_mod_cast NeZero.ne a
  have hval : h.val=R%a := by
    dsimp [h]
    rw [ZMod.val_natCast,Nat.mod_mod]
  have hR0 : ((R%a:ℕ):ℝ)+(a:ℝ)*m=(R:ℝ) := by
    dsimp only [m]
    exact_mod_cast Nat.mod_add_div R a
  have hR : (R:ℝ)=(a:ℝ)*(m+H) := by
    unfold H
    rw [hval]
    field_simp [haR]
    nlinarith only [hR0]
  have hrank : a*b*c≤R*(L a b+c) := by
    have hFirst := strict.first
    have hDen : 0<L a b+c := by unfold L; omega
    have hSame : a+b+c-2=L a b+c := by unfold L; omega
    have he : R=(a*b*c)⌈/⌉(L a b+c) := by unfold R expected; rw [hSame]
    have hh := (ceilDiv_le_iff_le_mul hDen).mp he.ge
    simpa only [mul_comm (L a b+c)] using hh
  have hL : (L a b:ℝ)=l := by
    have h2 : 2≤a+b := by have := strict.first; omega
    unfold l L
    rw [Nat.cast_sub h2,Nat.cast_add,Nat.cast_ofNat]
  have htr : t=(c:ℝ)-l := by unfold t; rw [Nat.cast_sub hg,hL]
  have hσ : (σ:ℝ)=(R:ℝ)*(l+c)-(a:ℝ)*b*c := by
    unfold σ
    rw [Nat.cast_sub hrank,Nat.cast_mul,Nat.cast_add,hL,Nat.cast_mul,Nat.cast_mul]
  refine ⟨hR,?_⟩
  change (σ:ℝ)/(a:ℝ)=(m+H)*(2*l+t)-(b:ℝ)*(l+t)
  rw [hσ,hR,htr]
  field_simp [haR]
  ring

#print axioms seam_critical_normalizations193
#print axioms seam_late_from_balances193
end RectangularH3.SmallWide
