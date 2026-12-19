import CoreFanCommonBase267
import CoreFanFiniteReserve268

/-! The h=q common geometry and the actual reserve capacity now use the
same p,B,E computed from the official critical rank. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial

theorem fan_actual_common271 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q)
    (cert : ∀ i : Fin fanReceiptKeys232.length, fanRankGate234 (fanReceiptKeys232.get i))
    (valid : ∀ r u, u ∈ fanVertices230 r → ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h))
    (seed : ∀ r u, u ∈ fanVertices230 r → ∀ hu : fanDim230 r u ≤ fanFirst230 r*u.1,
      Contact.Generic (fun z : CoreMarkIndex226 (fanFirst230 r*u.1-fanDim230 r u)
          (fanFirst230 r) u.1 → ℂ =>
        Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
          (fanCanonicalPivot234 _ _ _ hu)).map (eval z)) (fanHead257 r)).mulVec)) :
    let r := fanChooseRow235 q b
    let B := b-(q+2)
    let k := fanHeight230 r+2
    let p := fanFirst230 r
    let T := B / fanHeight230 r
    fanHeight230 r=q ∧ Nonempty (FanCommonBase267 r B (deficit a b c)) ∧
      k≤T ∧ T*fanHeight230 r≤B ∧ p<a ∧
      ∀ mark : Fin k ↪ Fin p, Nonempty (ReserveCell192 mark ↪ Fin (a-p) × Fin (T-k)) := by
  obtain ⟨hr,hE,hB,hN⟩ := fan_actual_equal235 s ha ha' hb hc he hq hh
  let r := fanChooseRow235 q b
  let ℓ : ℝ := L a b
  let Q : ℝ := (deficit a b c : ℕ)/ℓ
  let U : ℝ := ℓ/((c:ℝ)-ℓ)
  have hℓn : 0<L a b := by unfold L; omega
  have hℓ : 0<ℓ := by dsimp [ℓ]; exact_mod_cast hℓn
  have hEQ : Q*ℓ=(deficit a b c:ℝ) := div_mul_cancel₀ _ hℓ.ne'
  have hreal : (3:ℝ)*b < Q*ℓ := by
    rw [hEQ]
    exact_mod_cast he
  obtain ⟨⟨_,hU⟩,hQ,_,hShape⟩ := coreFan_critical_input198 s ha hb hc
  have hSel := coreFan_real_selection198 (by exact_mod_cast ha) (by exact_mod_cast ha')
    (by exact_mod_cast hb) hShape hreal hQ hU
  change (q:ℤ)=⌈Q+max 0 (U-1)⌉ at hq
  dsimp only at hSel
  rw [← hq] at hSel
  have hInt : 3*(q:ℤ)-2<(a:ℤ)+1 := by exact_mod_cast hSel.2.2.1
  have hqA : 3*q-2≤a := by omega
  have hq₂ : q≤8 := by exact_mod_cast hSel.2.1
  have hq₁ : 4≤q := by
    have h : ∀ r : Fin 6, 4≤fanHeight230 r := by decide +kernel
    rw [← hr]
    exact h r
  have hRes := fan_reserve_actual268 (a:=a) (b:=b) (q:=q) (by omega) hb hq₁ hq₂ hqA
  refine ⟨hr,fan_common_base267 r _ _ _ hE hB hN cert (valid r) (seed r),?_⟩
  dsimp only at hRes ⊢
  rw [hr] at hRes ⊢
  exact hRes

#print axioms fan_actual_common271
end RectangularH3.FortyEight.SmallWide
