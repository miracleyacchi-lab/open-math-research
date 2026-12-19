import CoreFanCapacity197
import CoreFanActualRoster235
import CoreFanReserveSlots192

/-! The actual critical height q+1 reaches the paper's exact unbounded
reserve inequalities: k=q+2, p=2q+1 and core width B=b-k. -/
namespace RectangularH3.FortyEight.SmallWide

theorem fan_actual_higher_shape350 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q+1) :
    let h := q+1
    let p := 2*q+1
    let k := q+2
    let B := b-k
    let T := B/h
    let E := deficit a b c
    3≤q ∧ q≤8 ∧ 0<B ∧ q*B < E ∧ E≤h*B ∧ E≤p*B ∧
    k≤p ∧ k≤T ∧ T*h≤B ∧ p<a ∧
    ∀ mark : Fin k ↪ Fin p, Nonempty (ReserveCell192 mark ↪ Fin (a-p) × Fin (T-k)) := by
  let ℓ : ℝ := L a b
  let Q : ℝ := (deficit a b c : ℕ)/ℓ
  let U : ℝ := ℓ/((c:ℝ)-ℓ)
  have hlN : 0<L a b := by unfold L; omega
  have hl : 0<ℓ := by dsimp [ℓ]; exact_mod_cast hlN
  have hEQ : Q*ℓ=(deficit a b c:ℝ) := div_mul_cancel₀ _ hl.ne'
  have hreal : (3:ℝ)*b < Q*ℓ := by rw [hEQ]; exact_mod_cast he
  obtain ⟨⟨_,hU⟩,hQ,_,hShape⟩ := coreFan_critical_input198 s ha hb hc
  have hsel := coreFan_real_selection198 (by exact_mod_cast ha) (by exact_mod_cast ha')
    (by exact_mod_cast hb) hShape hreal hQ hU
  change (q:ℤ)=⌈Q+max 0 (U-1)⌉ at hq
  dsimp only at hsel
  rw [←hq] at hsel
  have hqL : 3≤q := by exact_mod_cast hsel.1
  have hqU : q≤8 := by exact_mod_cast hsel.2.1
  have hInt : 3*(q:ℤ)-2<(a:ℤ)+1 := by exact_mod_cast hsel.2.2.1
  have hqA : 3*q-2≤a := by omega
  let i : Fin 6 := ⟨q-3,by omega⟩
  let P := reserveParams197 (.upper i)
  have hi : i.val+3=q := by dsimp [i]; omega
  have hParams : P = ⟨q+2,q+1,2*q+1,max 9 (3*q-2),600⟩ := by
    dsimp [P,reserveParams197]
    rw [hi]
  obtain ⟨hp,hT,hCap,hCore⟩ := reserveCapacity_mono197 P
    (reserveEndpoint_all197 (.upper i)) (a:=a) (b:=b)
    (by rw [hParams]; exact max_le (by omega) hqA)
    (by rw [hParams]; exact hb)
  rw [hParams] at hp hT hCap hCore
  dsimp only at hp hT hCap hCore
  let B := b-(q+2)
  let E := deficit a b c
  have hB : 0<B := by dsimp [B]; omega
  change (E+B-1)/B=q+1 at hh
  have h₁ : (q+1)*B≤E+B-1 := (Nat.le_div_iff_mul_le hB).1 hh.ge
  have h₂ : E+B-1<(q+2)*B := (Nat.div_lt_iff_lt_mul hB).1 (by omega)
  have h₃ : q*B<E := by rw [Nat.add_mul,one_mul] at h₁; omega
  have h₄ : E≤(q+1)*B := by
    have e : (q+2)*B=(q+1)*B+B := by ring
    rw [e] at h₂
    omega
  refine ⟨hqL,hqU,hB,h₃,h₄,h₄.trans (Nat.mul_le_mul_right B (by omega)),by omega,
    hT,hCore,hp,fun mark => ?_⟩
  refine ⟨reserveExtras192 mark hT (by omega) ?_⟩
  have heq : 2*q+1+(a-(2*q+1))-1=a-1 := by omega
  rw [heq]
  exact hCap

#print axioms fan_actual_higher_shape350
end RectangularH3.FortyEight.SmallWide
