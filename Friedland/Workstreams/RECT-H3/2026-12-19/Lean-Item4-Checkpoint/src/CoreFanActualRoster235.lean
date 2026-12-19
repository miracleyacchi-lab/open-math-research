import CoreFanDispatch231
import CoreFanCriticalInput198
import CoreFanRealSelection198
import CoreFanNarrowEight198

/-! Instantiate the dispatch with the literal critical deficit in the
h=q branch, including the p=19 lower endpoint and cutoff at b=850. -/
namespace RectangularH3.FortyEight.SmallWide

def fanChooseRow235 (q b : ℕ) : Fin 6 :=
  if q = 8 then (if b < 850 then 5 else 4) else ⟨(q-4)%6, Nat.mod_lt _ (by decide)⟩

theorem fan_row_height235 {q b : ℕ} (hq : 4≤q) (hq' : q≤8) :
    fanHeight230 (fanChooseRow235 q b) = q := by
  have hs : q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases hb : b < 850 <;> simp [fanChooseRow235,hb] <;> decide

theorem fan_row_narrow235 {q b : ℕ} (hqmax : q≤8) (h : (fanChooseRow235 q b).val = 5) :
    q=8 ∧ b<850 := by
  unfold fanChooseRow235 at h
  split_ifs at h with hq hb
  · exact ⟨hq,hb⟩
  · norm_num at h
  · have ht : (q-4)%6 = 5 := h
    have hz : q-4<6 := by omega
    rw [Nat.mod_eq_of_lt hz] at ht
    omega

theorem fan_actual_equal235 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q) :
    let r := fanChooseRow235 q b
    let B := b-(q+2)
    let d := deficit a b c-(fanHeight230 r-1)*B
    fanHeight230 r=q ∧
    deficit a b c=(fanHeight230 r-1)*B+d ∧ d≤B ∧
      (r.val=5 → B≤4*d) := by
  let l : ℝ := L a b
  let Q : ℝ := (deficit a b c : ℕ)/l
  let U : ℝ := l/((c:ℝ)-l)
  let E := deficit a b c
  let B := b-(q+2)
  have hl : 0<l := by
    have h : 0<L a b := by unfold L; omega
    dsimp [l]
    exact_mod_cast h
  have hEQ : Q*l=(E:ℝ) := div_mul_cancel₀ _ hl.ne'
  obtain ⟨⟨_,hU⟩,hQ,hCrit,hlA⟩ := coreFan_critical_input198 s ha hb hc
  have hrlo : (3:ℝ)*b<Q*l := by
    rw [hEQ]
    exact_mod_cast he
  have h3 := coreFan_real_selection198 (by exact_mod_cast ha) (by exact_mod_cast ha')
    (by exact_mod_cast hb) hlA hrlo hQ hU
  change (q:ℤ) = ⌈Q+max 0 (U-1)⌉ at hq
  dsimp only at h3
  rw [←hq] at h3
  have hql : 3≤q := by exact_mod_cast h3.1
  have hqu : q≤8 := by exact_mod_cast h3.2.1
  have hp : 0<B := by dsimp [B]; omega
  change (E+B-1)/B=q at hh
  have hd₁ : q*B≤E+B-1 := (Nat.le_div_iff_mul_le hp).1 hh.ge
  have hd₂ : E+B-1<(q+1)*B := (Nat.div_lt_iff_lt_mul hp).1 (by omega)
  have hprod₂ : (q+1)*B=q*B+B := by ring
  have hprod₁ : q*B=(q-1)*B+B := by
    nth_rw 1 [← show (q-1)+1=q by omega]
    simp only [Nat.add_mul,one_mul]
  have hE₁ : (q-1)*B < E := by rw [hprod₁] at hd₁; omega
  have hE₂ : E ≤ q*B := by rw [hprod₂] at hd₂; omega
  have hq4 : 4≤q := by
    by_contra! hn
    have hu : q*B≤3*b := by
      exact (Nat.mul_le_mul_right B (by omega)).trans (Nat.mul_le_mul_left 3 (Nat.sub_le ..))
    omega
  let r := fanChooseRow235 q b
  have hR : fanHeight230 r=q := fan_row_height235 hq4 hqu
  let d := E-(fanHeight230 r-1)*B
  have hD : E=(fanHeight230 r-1)*B+d := by
    dsimp [d]
    rw [hR]
    omega
  have hdB : d≤B := by
    dsimp [d]
    rw [hR]
    omega
  change fanHeight230 r=q ∧ E=(fanHeight230 r-1)*B+d ∧ d≤B ∧ _
  refine ⟨hR,hD,hdB,?_⟩
  intro heq
  obtain ⟨hq8,hb850⟩ := fan_row_narrow235 hqu heq
  have hAreal : (22:ℝ)≤a := by
    push_cast at h3
    have hqr : (q:ℝ)=8 := by exact_mod_cast hq8
    have hR' : (21:ℝ)<a := by linarith only [h3.2.2.1,hqr]
    have hA : 21<a := by exact_mod_cast hR'
    exact_mod_cast (show 22≤a by omega)
  have hn := coreFan_narrow_eight198 hAreal (by exact_mod_cast ha') (by exact_mod_cast hb)
    (by exact_mod_cast hb850) hlA (hq.symm.trans (by exact_mod_cast hq8)) hCrit
  have hcast : (B:ℝ)=(b:ℝ)-10 := by
    dsimp [B]
    rw [hq8]
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hEQ,←hcast] at hn
  have hBp : (0:ℝ)<(B:ℝ) := by exact_mod_cast hp
  have hn' := (lt_div_iff₀ hBp).mp hn
  have hDe : (E:ℝ)=7*(B:ℝ)+(d:ℝ) := by
    have hdn : E=7*B+d := by simpa only [hR,hq8] using hD
    exact_mod_cast hdn
  have hnB : (B:ℝ)≤4*(d:ℝ) := by linarith only [hn',hDe]
  exact_mod_cast hnB

#print axioms fan_actual_equal235
end RectangularH3.FortyEight.SmallWide
