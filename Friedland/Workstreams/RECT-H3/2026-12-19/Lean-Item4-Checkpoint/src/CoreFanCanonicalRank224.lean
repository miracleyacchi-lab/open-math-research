import CoreFanOrderedFrame220
import CoreFanCanonicalFrame222

/-! Connect independently chosen local frames to the one frame of the
physical target group, preserving the full ordered matrix rank. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
variable {S : Type*} [DecidableEq S]
variable {n q R : S → ℕ} {p k : ℕ}

theorem raw_kernel_ordered224 (D : Blocks149 n q R p)
    (g h : S) (B : Fin (R g) → Fin (q h) → ℂ)
    (hB : (actualCoreOrderedMatrix151 (k := k) D g h).mulVec (fun t => B t.1 t.2) = 0) :
    OrderedCotangent149 D k g h B := by
  classical
  have get (r : OrderedRows151 p k (n g) (n h) (R g) (q h)) :
      (∑ l : Fin (R g), ∑ d : Fin (q h),
        actualCoreOrderedMatrix151 (k := k) D g h r (l,d) * B l d) = 0 := by
    have he := congrFun hB r
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Pi.zero_apply] using he
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi u d
    simpa [actualCoreOrderedMatrix151,coreOrderedMatrix151,ite_mul,Finset.sum_ite_eq']
      using get (.inl (⟨i,hi⟩,u,d))
  · intro i hi u j
    have he := get (.inr (.inl (⟨i,hi⟩,u,j)))
    simp only [actualCoreOrderedMatrix151,coreOrderedMatrix151] at he
    rw [Finset.sum_comm] at he
    convert he using 1
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · intro l j
    have he := get (.inr (.inr (.inl (l,j))))
    simp only [actualCoreOrderedMatrix151,coreOrderedMatrix151] at he
    rw [Finset.sum_eq_single l] at he
    · simpa [mul_comm] using he
    · intro w _ hw
      simp [hw]
    · simp
  · rintro rfl l i
    have he := get (.inr (.inr (.inr (l,i))))
    simp only [actualCoreOrderedMatrix151,coreOrderedMatrix151] at he
    rw [Finset.sum_eq_single l] at he
    · simpa [mul_comm] using he
    · intro w _ hw
      simp [hw]
    · simp

theorem ordered_rank_context_frame224
    (D D' : Blocks149 n q R p) (g h : S)
    (hx : D'.x = D.x) (hy : D'.y = D.y)
    (hr : (orderedFrame220 D' h).mulVecLin.range ≤ (orderedFrame220 D h).mulVecLin.range)
    (hF' : Function.Injective (orderedFrame220 D' h).mulVec)
    (hi : Function.Injective (actualCoreOrderedMatrix151 (k := k) D g h).mulVec) :
    Function.Injective (actualCoreOrderedMatrix151 (k := k) D' g h).mulVec := by
  let A := actualCoreOrderedMatrix151 (k := k) D' g h
  change Function.Injective A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro b hb
  have hgood (B : Fin (R g) → Fin (q h) → ℂ) (hB : OrderedCotangent149 D k g h B) :
      B = 0 := by
    have h0 := ordered_mem_raw_kernel151 D g h B hB
    have he := hi (h0.trans (Matrix.mulVec_zero _).symm)
    funext l d
    exact congrFun he (l,d)
  have hB := raw_kernel_ordered224 (k := k) D' g h (fun l d => b (l,d)) hb
  have h0 := ordered_zero_context_frame220 D D' g h hx hy hr hF' hgood _ hB
  funext z
  obtain ⟨l,d⟩ := z
  exact congrFun (congrFun h0 l) d

#print axioms ordered_rank_context_frame224
end RectangularH3.FortyEight.SmallWide
