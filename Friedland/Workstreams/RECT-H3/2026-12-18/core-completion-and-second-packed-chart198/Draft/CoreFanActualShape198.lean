import CoreFanCriticalInput198
import CoreFanRealSelection198
import CoreFanCeilShape197

/-! Convert the analytic inequalities back into the exact natural
dimensions used by the CORE_FANS roster and private slot allocation. -/
namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_actual_shape198 {a b c : ℕ} (s : Strict a b c)
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (hdef : 3*b<deficit a b c) :
    let e := deficit a b c
    let l : ℝ := L a b
    let Q : ℝ := (e:ℝ)/l
    let U : ℝ := l/((c:ℝ)-l)
    let q : ℕ := (⌈Q+max 0 (U-1)⌉ : ℤ).toNat
    ∃ m : ReserveShape197, let P := reserveParams197 m
      let B := b-P.k
      let T := B/P.h
      P.k=q+2 ∧ P.h=(e+B-1)/B ∧ P.p<a ∧ 0<B ∧
      P.k≤T ∧ (a-1)*P.k≤(a-P.p)*T ∧ T*P.h≤B := by
  let e := deficit a b c
  let l : ℝ := L a b
  let Q : ℝ := (e:ℝ)/l
  let U : ℝ := l/((c:ℝ)-l)
  let z : ℤ := ⌈Q+max 0 (U-1)⌉
  let q := z.toNat
  obtain ⟨⟨_,hU⟩,hQ,_,hL⟩ := coreFan_critical_input198 s ha hb hc
  have hL' : 0<L a b := by unfold L; omega
  have hl : 0<l := by exact_mod_cast hL'
  have hcastE : (3:ℝ)*b<(e:ℝ) := by exact_mod_cast hdef
  have qe : Q*l=(e:ℝ) := div_mul_cancel₀ _ (ne_of_gt hl)
  have hQa : (3:ℝ)*b<Q*l := by rw [qe]; exact hcastE
  have haR : (13:ℝ)≤a := by exact_mod_cast ha
  have hAR : (a:ℝ)≤24 := by exact_mod_cast hA
  have hbR : (600:ℝ)≤b := by exact_mod_cast hb
  obtain ⟨hq3,hq8,hqA,hyl,hyu⟩ := coreFan_real_selection198 haR hAR hbR hL hQa hQ hU
  change 3≤z at hq3
  change z≤8 at hq8
  have hzq : (q:ℤ)=z := Int.toNat_of_nonneg (by omega)
  have hzR : (q:ℝ)=(z:ℝ) := by exact_mod_cast hzq
  have hq3' : 3≤q := by omega
  have hq8' : q≤8 := by omega
  have hva : 3*q < a+3 := by
    have ht : (3:ℝ)*q<(a:ℝ)+3 := by
      rw [hzR]
      change 3*(z:ℝ)-2<(a:ℝ)+1 at hqA
      linarith
    exact_mod_cast ht
  have hqA' : 3*q-2≤a := by omega
  have hkb : q+2<b := by omega
  let B := b-(q+2)
  have hBp : 0<B := by dsimp [B]; omega
  have hBr : (B:ℝ)=(b:ℝ)-((q:ℝ)+2) := by
    dsimp [B]
    rw [Nat.cast_sub hkb.le]
    push_cast
    rfl
  have hBpR : 0<(B:ℝ) := by exact_mod_cast hBp
  have hlo : (q-1)*B<e := by
    change (z:ℝ)-1<Q*l/((b:ℝ)-((z:ℝ)+2)) at hyl
    rw [←hzR,←hBr,qe] at hyl
    have ht := (lt_div_iff₀ hBpR).1 hyl
    have hq1 : 1≤q := by omega
    have hsub : ((q-1:ℕ):ℝ)=(q:ℝ)-1 := by rw [Nat.cast_sub hq1]; norm_num
    rw [←hsub] at ht
    exact_mod_cast ht
  have hhi : e<(q+1)*B := by
    change Q*l/((b:ℝ)-((z:ℝ)+2))<(z:ℝ)+1 at hyu
    rw [←hzR,←hBr,qe] at hyu
    exact_mod_cast (div_lt_iff₀ hBpR).1 hyu
  have hB : B≤b := by dsimp [B]; omega
  have h3 : 3*B<e := lt_of_le_of_lt (Nat.mul_le_mul_left 3 hB) hdef
  have h4 : 4≤(e+B-1)/B := (Nat.le_div_iff_mul_le hBp).2 (by omega)
  obtain ⟨m,hk,hh,hma,hmb⟩ := coreFan_choose_shape197 (by omega : 9≤a) hb hq3' hq8' hqA' hkb hlo hhi h4
  obtain ⟨hp,hT,hcap,hTc⟩ := coreFan_reserveCapacity197 m hma hmb
  refine ⟨m,hk,?_,hp,?_,hT,hcap,hTc⟩
  · rw [hk]
    exact hh
  · rw [hk]
    exact hBp

#print axioms coreFan_actual_shape198
end RectangularH3.FortyEight.SmallWide
