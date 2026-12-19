import CoreFanOfficialRow286
import CoreFanCert10W200Join251
import CoreFanCert11W200Join251
import CoreFanCert12W200Join251
import CoreFanCert13W200Join251
import CoreFanCert14W200Join251
import CoreFanCert15W200Join251
import CoreFanCert16W200Join251
import CoreFanCert17W200Join251
import CoreFanCert18W200Join251
import CoreFanCert19W200Join251
import CoreFanCert11W200Vertex250
import CoreFanCert11W200Prefix257
import CoreFanCert15W200Vertex250
import CoreFanCert15W200Prefix257
import CoreFanCert19W200Vertex250
import CoreFanCert19W200Prefix257

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module
noncomputable section

private def certifiedRowOneKeys287 : List FanKey230 :=
  [fanReceiptKeys232.get ⟨10,by decide⟩,
   fanReceiptKeys232.get ⟨11,by decide⟩,
   fanReceiptKeys232.get ⟨12,by decide⟩,
   fanReceiptKeys232.get ⟨13,by decide⟩,
   fanReceiptKeys232.get ⟨14,by decide⟩,
   fanReceiptKeys232.get ⟨15,by decide⟩,
   fanReceiptKeys232.get ⟨16,by decide⟩,
   fanReceiptKeys232.get ⟨17,by decide⟩,
   fanReceiptKeys232.get ⟨18,by decide⟩,
   fanReceiptKeys232.get ⟨19,by decide⟩]

theorem fan_row_one_cert287 (k : FanKey230) (h : k ∈ fanRowKeys230 1) :
    fanRankGate234 k := by
  have hv : (fanRowKeys230 1).all (fun u => decide (u ∈ certifiedRowOneKeys287)) = true :=
    by decide +kernel
  have hk := of_decide_eq_true (List.all_eq_true.mp hv k h)
  simp only [certifiedRowOneKeys287, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Certificate10W200.receipt251
  · exact Certificate11W200.receipt251
  · exact Certificate12W200.receipt251
  · exact Certificate13W200.receipt251
  · exact Certificate14W200.receipt251
  · exact Certificate15W200.receipt251
  · exact Certificate16W200.receipt251
  · exact Certificate17W200.receipt251
  · exact Certificate18W200.receipt251
  · exact Certificate19W200.receipt251

theorem fan_row_one_valid287 :
    ∀ u ∈ fanVertices230 1, ∀ h : fanDim230 1 u ≤ fanFirst230 1*u.1,
       Contact.Generic (fanValid234 (fanFirst230 1) (fanHeight230 1+2) u.1 (fanDim230 1 u) h) := by
  intro u hu h
  simp [fanVertices230] at hu
  rcases hu with rfl|rfl|rfl
  · exact Certificate11W200.vertex250
  · exact Certificate15W200.vertex250
  · exact Certificate19W200.vertex250


theorem fan_row_one_seed287 :
    ∀ u ∈ fanVertices230 1, ∀ hu : fanDim230 1 u ≤ fanFirst230 1*u.1,
      Contact.Generic (fun z : CoreMarkIndex226 (fanFirst230 1*u.1-fanDim230 1 u)
          (fanFirst230 1) u.1 → ℂ =>
        Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
          (fanCanonicalPivot234 _ _ _ hu)).map (eval z)) (fanHead257 1)).mulVec) := by
  intro u hu h
  simp [fanVertices230] at hu
  rcases hu with rfl|rfl|rfl
  · exact Certificate11W200.prefix250
  · exact Certificate15W200.prefix250
  · exact Certificate19W200.prefix250


theorem fan_actual_common_one287 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q)

    (hrow : fanChooseRow235 q b = 1) :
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
  have hB0 : Nonempty (FanCommonBase267 r (b-(q+2)) (deficit a b c)) := by
    have hr0 : r = 1 := hrow
    let B := b-(q+2)
    let d (i : Fin 6) := deficit a b c-(fanHeight230 i-1)*B
    change deficit a b c = (fanHeight230 r-1)*B + d r at hE
    change d r ≤ B at hB
    change r.val = 5 → B≤4*d r at hN
    rw [hr0] at hE hB hN ⊢
    exact fan_common_base_row286 1 _ _ _ hE hB hN
      fan_row_one_cert287 fan_row_one_valid287 fan_row_one_seed287
  refine ⟨hr,hB0,?_⟩
  dsimp only at hRes ⊢
  rw [hr] at hRes ⊢
  exact hRes

theorem fan_official_ready_one287 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q)
    (hrow : fanChooseRow235 q b = 1) :
    Nonempty (FanReadyRecord282 (fanChooseRow235 q b) (b-(q+2)) (deficit a b c) a) := by
  obtain ⟨hr,⟨W⟩,hT,cap,_,hextra⟩ := fan_actual_common_one287 s ha ha' hb hc he hq hh hrow
  let r := fanChooseRow235 q b
  let B := b-(q+2)
  have hqu : q≤8 := by
    have h : ∀ r : Fin 6, fanHeight230 r≤8 := by decide +kernel
    rw [←hr]
    exact h r
  have hB : 0<B := by dsimp [B]; omega
  have hdiv : (deficit a b c+B-1)/B < q+1 := by
    dsimp [B]
    rw [hh]
    exact Nat.lt_succ_self q
  have hE := (Nat.div_lt_iff_lt_mul hB).mp hdiv
  rw [Nat.add_mul,one_mul] at hE
  have hp : q≤fanFirst230 r := by
    have h : ∀ r : Fin 6, fanHeight230 r≤fanFirst230 r := by decide +kernel
    rw [←hr]
    exact h r
  have hbound : deficit a b c≤fanFirst230 r*B :=
    (show deficit a b c≤q*B by omega).trans (Nat.mul_le_mul_right _ hp)
  obtain ⟨extra⟩ := hextra (fanMark269 r)
  exact fan_ready_from_common282 W hT cap extra hbound

#print axioms fan_official_ready_one287
end
end RectangularH3.FortyEight.SmallWide
