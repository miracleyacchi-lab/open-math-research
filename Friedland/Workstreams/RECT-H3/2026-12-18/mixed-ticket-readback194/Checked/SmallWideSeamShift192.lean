import SmallWideUnboundedSeam148
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! SEAM_9_24 late branch: a single shift simultaneously avoids all
forbidden remainders. Only symbolic cardinality and arithmetic are
used, rather than separate per-vertex choices or a finite width scan. -/
namespace RectangularH3.SmallWide
open scoped BigOperators

/-- With window length no greater than any divisor, each forbidden
residue excludes at most one shift. Check all forbidden pairs before
choosing one common shift. -/
theorem seam_common_avoidance192 {ι : Type*} [Fintype ι]
    {D : ℕ} (C d Q : ι → ℕ) (hd : ∀ i, D ≤ d i)
    (budget : (∑ i, (Q i+1)) < D) :
    ∃ sh : Fin D, ∀ i, (C i+sh.val)%d i=0 ∨ Q i+2≤(C i+sh.val)%d i := by
  classical
  let cell (i : ι) (j : ℕ) : Finset ℕ :=
    (Finset.range D).filter (fun sh => (C i+sh)%d i=j+1)
  have cellCap (i : ι) (j : ℕ) : (cell i j).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hxD : x<D := Finset.mem_range.mp hx'.1
    have hyD : y<D := Finset.mem_range.mp hy'.1
    have he : Nat.ModEq (d i) (C i+x) (C i+y) := hx'.2.trans hy'.2.symm
    have hs := Nat.ModEq.add_left_cancel' (C i) he
    change x%d i=y%d i at hs
    simpa only [Nat.mod_eq_of_lt (hxD.trans_le (hd i)),
      Nat.mod_eq_of_lt (hyD.trans_le (hd i))] using hs
  let forbidden (i : ι) : Finset ℕ := (Finset.range (Q i+1)).biUnion (cell i)
  have ownerCap (i : ι) : (forbidden i).card≤Q i+1 := by
    calc
      (forbidden i).card ≤ ∑ j ∈ Finset.range (Q i+1), (cell i j).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (Q i+1), (1:ℕ) :=
        Finset.sum_le_sum (fun j _ => cellCap i j)
      _ = Q i+1 := by simp
  let bad : Finset ℕ := Finset.univ.biUnion forbidden
  have badCap : bad.card<D := by
    have h : bad.card ≤ ∑ i, (forbidden i).card := Finset.card_biUnion_le
    exact (h.trans (Finset.sum_le_sum (fun i _ => ownerCap i))).trans_lt budget
  have notAll : ¬ Finset.range D ⊆ bad := by
    intro h
    have le := Finset.card_le_card h
    rw [Finset.card_range] at le
    exact (not_le_of_gt badCap) le
  obtain ⟨s, hs, avoids⟩ := Finset.not_subset.mp notAll
  refine ⟨⟨s,Finset.mem_range.mp hs⟩,fun i => ?_⟩
  change (C i+s)%d i=0 ∨ Q i+2≤(C i+s)%d i
  by_cases hz : (C i+s)%d i=0
  · exact Or.inl hz
  right
  by_contra! hsmall
  let j := (C i+s)%d i - 1
  have hj : j<Q i+1 := by dsimp [j]; omega
  have he : (C i+s)%d i=j+1 := by dsimp [j]; omega
  have hs' : s ∈ cell i j := Finset.mem_filter.mpr ⟨hs,he⟩
  have hbad : s ∈ bad := Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,hs'⟩⟩
  exact avoids hbad

/-- The quotient at shift D-1 bounds all quotients in the window.
The input is the sawtooth mean-minus-minimum inequality of (1);
the forbidden cardinality bound is derived rather than assumed. -/
theorem seam_common_late_shift192 {a b t D : ℕ} (ha : 13≤a) (ha' : a≤24)
    (hb : 600≤b) (ht : t≤a+b-8) (hD : (287/1000:ℝ)*b<D)
    (C d : Fin a → ℕ) (hd : ∀ i, D≤d i)
    (hmean : (∑ i, (C i:ℝ))/(a:ℝ) ≤
      (1-1/(a:ℝ))*(2*(b:ℝ)+t+a-4)/2+4) :
    ∃ sh : Fin D, ∀ i, let q := (C i+sh.val)/d i; let r := (C i+sh.val)%d i
      r=0 ∨ q+2≤r := by
  let Q (i : Fin a) := (C i+(D-1))/d i
  let B : ℝ := 2*(b:ℝ)+t+a-4
  let avgConst : ℝ := (23/48:ℝ)*(3061/1000)+4/600
  let cst : ℝ := avgConst/(287/1000)
  have aPos : (0:ℝ)<a := by exact_mod_cast (by omega : 0<a)
  have ha24 : (a:ℝ)≤24 := by exact_mod_cast ha'
  have ha13 : (13:ℝ)≤a := by exact_mod_cast ha
  have hb600 : (600:ℝ)≤b := by exact_mod_cast hb
  have dp : (0:ℝ)<D := by linarith
  have htN : t+8≤a+b := by omega
  have htR : (t:ℝ)+8≤(a:ℝ)+b := by exact_mod_cast htN
  have ht0 : (0:ℝ)≤t := Nat.cast_nonneg _
  have hB0 : 0≤B := by dsimp [B]; linarith
  have hB : B≤(3061/1000:ℝ)*b := by dsimp [B]; linarith
  have hcoef : (1-1/(a:ℝ))/2≤23/48 := by
    have hf : (1:ℝ)/24≤1/a := div_le_div_of_nonneg_left (by norm_num) aPos ha24
    linarith
  have hcost : (1-1/(a:ℝ))*B/2+4≤avgConst*b := calc
    _ ≤ (23/48:ℝ)*B+4 := by
      have h := mul_le_mul_of_nonneg_right hcoef hB0
      nlinarith only [h]
    _ ≤ avgConst*b := by dsimp [avgConst]; linarith
  have havg : (∑ i, (C i:ℝ))/(a:ℝ) ≤ avgConst*b := hmean.trans hcost
  have hcst : 0≤cst := by norm_num [cst,avgConst]
  have hbc : avgConst*b≤cst*D := calc
    _ = cst*((287/1000:ℝ)*b) := by dsimp [cst]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD.le hcst
  have hsum : (∑ i, (C i:ℝ))/(D:ℝ)≤(a:ℝ)*cst := by
    apply (div_le_iff₀ dp).mpr
    calc
      (∑ i, (C i:ℝ)) ≤ (avgConst*b)*(a:ℝ) := (div_le_iff₀ aPos).mp havg
      _ ≤ (cst*D)*(a:ℝ) := mul_le_mul_of_nonneg_right hbc aPos.le
      _ = ((a:ℝ)*cst)*D := by ring
  have hQi (i : Fin a) : (Q i:ℝ)+1≤(C i:ℝ)/D+2 := by
    have hq0 : (0:ℝ)≤Q i := Nat.cast_nonneg _
    have hd' : (D:ℝ)≤d i := by exact_mod_cast hd i
    have hx : Q i*d i ≤ C i+(D-1) := Nat.div_mul_le_self _ _
    have hx' : Q i*d i≤C i+D := hx.trans (Nat.add_le_add_left (Nat.sub_le _ _) _)
    have hxR : (Q i:ℝ)*(d i:ℝ)≤(C i:ℝ)+D := by exact_mod_cast hx'
    have hu : (Q i:ℝ)*D≤(C i:ℝ)+D :=
      (mul_le_mul_of_nonneg_left hd' hq0).trans hxR
    have hu' : (Q i:ℝ)≤(C i:ℝ)/D+1 := by
      have hk : (Q i:ℝ)-1≤(C i:ℝ)/D := (le_div_iff₀ dp).mpr (by nlinarith only [hu])
      linarith only [hk]
    linarith
  have hS : (∑ i : Fin a, ((Q i:ℝ)+1)) ≤ 24*(cst+2) := calc
    _ ≤ ∑ i, ((C i:ℝ)/D+2) := Finset.sum_le_sum (fun i _ => hQi i)
    _ = (∑ i, (C i:ℝ))/(D:ℝ)+(a:ℝ)*2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      simp [nsmul_eq_mul]
    _ ≤ 24*(cst+2) := by
      have hm := mul_le_mul_of_nonneg_right ha24 (show 0≤cst+2 by linarith)
      rw [mul_add] at hm
      exact (add_le_add hsum (le_refl ((a:ℝ)*2))).trans hm
  have hreal : (∑ i, ((Q i:ℝ)+1)) < (D:ℝ) :=
    (upper_seam_residue_margin148 hb600 hD hS).2
  have hnat : (∑ i, (Q i+1))<D := by exact_mod_cast hreal
  obtain ⟨sh,hsh⟩ := seam_common_avoidance192 C d Q hd hnat
  refine ⟨sh,fun i => ?_⟩
  have hshD := sh.isLt
  have hshMax : sh.val≤D-1 := by omega
  have hq : (C i+sh.val)/d i≤Q i :=
    Nat.div_le_div_right (Nat.add_le_add_left hshMax (C i))
  exact (hsh i).imp id (fun hr => (Nat.add_le_add_right hq 2).trans hr)

/-- Instantiation on the actual item-4 lower seam with t>.85b.
The two consecutive mechanical bits give the real donor divisor,
not a substituted common divisor. The remaining cyclic arithmetic
input is the mean-minus-minimum inequality for the actual C_i. -/
theorem seam_actual_late_shift192 {a b c : ℕ}
    (strict : Strict a b c) (ha : 13≤a) (haa : a≤24) (hb : 600≤b)
    (hg : L a b+5≤c) (hu : c+6≤2*L a b) (ht : 3*b≤4*(c-L a b))
    (hl : (17/20:ℝ)*b<(c-L a b:ℕ))
    (C u : Fin a → ℕ) (next : Equiv.Perm (Fin a))
    (hmean : (∑ i, (C i:ℝ))/(a:ℝ) ≤
      (1-1/(a:ℝ))*(2*(b:ℝ)+(c-L a b:ℕ)+a-4)/2+4) :
    let D := 2*(expected a b c/a)-b
    ∃ sh : Fin D, ∀ i, let d := D+u i+u (next i)
      let q := (C i+sh.val)/d
      let r := (C i+sh.val)%d
      r=0 ∨ q+2≤r := by
  let m := expected a b c/a
  let D := 2*m-b
  let t := c-L a b
  have hcL : L a b≤c := by omega
  have htr : (t:ℝ)=(c:ℝ)-(L a b:ℝ) := Nat.cast_sub hcL
  have hL : (17/20:ℝ)*b<(c:ℝ)-(L a b:ℝ) := by
    rw [← htr]
    exact hl
  have hDr : (287/1000:ℝ)*b<2*(m:ℝ)-b :=
    (upper_smallwide_actual148 strict ha haa hb hg hu ht).2.2.2.2.2.2 hL
  have hB : b≤2*m := by
    have hb0 : (0:ℝ)≤b := Nat.cast_nonneg _
    have hr : (b:ℝ)≤2*(m:ℝ) := by linarith
    exact_mod_cast hr
  have hD : (287/1000:ℝ)*b<(D:ℝ) := by
    rw [show (D:ℝ)=2*(m:ℝ)-b by
      unfold D
      rw [Nat.cast_sub hB,Nat.cast_mul,Nat.cast_ofNat]]
    exact hDr
  have hT : t≤a+b-8 := by
    dsimp [t]
    unfold L at *
    omega
  exact seam_common_late_shift192 ha haa hb hT hD C (fun i => D+u i+u (next i))
    (fun i => by omega) hmean

/-- Adding one shift to all normalized prefixes leaves the cyclic
balance intact. Here the casts are integral, never truncated Nat
differences. -/
theorem seam_shift_preserves_balance192 {ι : Type*} (C : ι → ℕ)
    (prev : ι → ι) (sh : ℕ) (i : ι) :
    ((C i+sh:ℕ):ℤ)-((C (prev i)+sh:ℕ):ℤ) =
      (C i:ℤ)-(C (prev i):ℤ) := by
  push_cast
  omega

#print axioms seam_shift_preserves_balance192
#print axioms seam_common_avoidance192
#print axioms seam_common_late_shift192
#print axioms seam_actual_late_shift192
end RectangularH3.SmallWide
