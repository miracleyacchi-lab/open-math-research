import Target
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Supply the real selection margins from the literal expected rank
in the official strip, without assuming the real deficit is an integer
or replacing any floor by its asymptotic approximation. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped Nat

theorem coreFan_critical_input198 {a b c : ℕ} (s : Strict a b c)
    (ha : 13≤a) (hb : 600≤b) (hc : 2*L a b≤c+5) :
    let l : ℝ := L a b
    let Q : ℝ := (deficit a b c : ℕ)/l
    let U : ℝ := l/((c:ℝ)-l)
    (0<U ∧ U≤1+5/(l-5)) ∧ Q≤(a:ℝ)*b/(3*l-5) ∧
      (1<U → ((a:ℝ)*b/3-1)/l<Q) ∧
      l=(a:ℝ)+b-2 := by
  let l : ℝ := L a b
  let e := deficit a b c
  let r := expected a b c
  let D := L a b+c
  have hab := s.ordered₁
  have hbc := s.ordered₂
  have hL' : 0<L a b := by unfold L; omega
  have hL5 : 5<L a b := by unfold L; omega
  have hdl : 0<D := by dsimp [D]; omega
  have hlshape : l=(a:ℝ)+b-2 := by
    have hh : 2≤a+b := by omega
    simp [l,L,Nat.cast_sub hh]
  have hl : 0<l := by dsimp [l]; exact_mod_cast hL'
  have hl5 : 0<l-5 := by
    have hh : (5:ℝ)<l := by dsimp [l]; exact_mod_cast hL5
    linarith
  have hcr : 2*l≤(c:ℝ)+5 := by dsimp [l]; exact_mod_cast hc
  have hcl : 0<(c:ℝ)-l := by linarith
  have hr : r=(a*b*c)⌈/⌉D := by
    unfold r expected D L
    congr 1
    omega
  have hle : a*b*c≤D*r := (ceilDiv_le_iff_le_mul hdl).mp hr.ge
  have hrle : r≤a*b := by
    rw [hr]
    apply (ceilDiv_le_iff_le_mul hdl).2
    rw [Nat.mul_comm D]
    exact Nat.mul_le_mul_left _ (by dsimp [D]; omega)
  have hrpos : 0<r := by
    by_contra! h0
    have hz : r=0 := by omega
    rw [hz,mul_zero] at hle
    exact (not_le_of_gt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))) hle
  have hgt : D*(r-1)<a*b*c := by
    by_contra! hh
    have hk := (ceilDiv_le_iff_le_mul hdl).mpr hh
    rw [←hr] at hk
    omega
  have add : D*(r-1)+D=D*r := by
    rw [←Nat.mul_succ,show (r-1).succ=r by omega]
  have hDC : (D:ℝ)=l+c := by simp [D,l]
  have hR : (a:ℝ)*b*c≤(l+c)*(r:ℝ) := by
    rw [← hDC]
    exact_mod_cast hle
  have hR' : (l+c)*(r:ℝ)<(a:ℝ)*b*c+(l+c) := by
    rw [← hDC]
    exact_mod_cast (show D*r<a*b*c+D by omega)
  have heq : (e:ℝ)=(a:ℝ)*b-r := by
    simp only [e,deficit,r,Nat.cast_sub hrle,Nat.cast_mul]
  have eupper : (e:ℝ)*(l+c)≤(a:ℝ)*b*l := by rw [heq]; nlinarith only [hR]
  have elower : (a:ℝ)*b*l<((e:ℝ)+1)*(l+c) := by rw [heq]; nlinarith only [hR']
  have hup : 0<l/((c:ℝ)-l) := div_pos hl hcl
  have hu : l/((c:ℝ)-l)≤1+5/(l-5) := by
    have hle : l/((c:ℝ)-l)≤l/(l-5) := by
      apply (div_le_div_iff₀ hcl hl5).2
      nlinarith only [mul_nonneg hl.le (show 0≤(c:ℝ)-2*l+5 by linarith)]
    have hid : l/(l-5)=1+5/(l-5) := by field_simp [ne_of_gt hl5]; ring
    exact hle.trans_eq hid
  have hL3 : 0<3*l-5 := by linarith
  have hab0 : 0≤(a:ℝ)*b := by positivity
  have he0 : 0≤(e:ℝ) := Nat.cast_nonneg e
  have heQ : (e:ℝ)/l≤(a:ℝ)*b/(3*l-5) := by
    apply (div_le_div_iff₀ hl hL3).2
    nlinarith only [eupper,mul_nonneg he0 (show 0≤(c:ℝ)-2*l+5 by linarith)]
  refine ⟨⟨hup,hu⟩,heQ,?_,hlshape⟩
  intro hU
  have hU' := (lt_div_iff₀ hcl).1 hU
  apply (div_lt_div_iff_of_pos_right hl).2
  have hD3 : l+(c:ℝ)<3*l := by linarith
  have he1 : 0<(e:ℝ)+1 := by linarith
  have hpp := mul_lt_mul_of_pos_left hD3 he1
  have hh : (a:ℝ)*b*l<((e:ℝ)+1)*(3*l) := elower.trans hpp
  have h' : ((a:ℝ)*b-((e:ℝ)+1)*3)*l<0 := by nlinarith only [hh]
  have h'' : (a:ℝ)*b-((e:ℝ)+1)*3<0 := neg_of_mul_neg_left h' hl.le
  linarith

#print axioms coreFan_critical_input198
end RectangularH3.FortyEight.SmallWide
