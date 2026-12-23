import FourPairedP2Solve1550
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The predecessor open is obtained from the same actual accepted
marked-frame moment identity (u=2); the identity matrix in the
finite solve is not assumed independently. -/
theorem paired_marked_predecessor_open1550 {R:Type*} [Fintype R] {M D:ℕ}
    (row:R↪Fin M) (mark:Fin D↪Fin M) (pre:Fin D↪R)
    (hp:∀j,(row (pre j)).val+1=(mark j).val)
    (hdis:∀x j,row x≠mark j)
    (t:Fin M→ℂ) (Y:Matrix R (Fin M) ℂ) (w:Fin D→Fin M→ℂ)
    (hY:∀j,Y.mulVec (w j)=0)
    (hMoment:∀j i x u,u-1≤(mark j).val →
      markedMoment1405 t Y w u j i x =
        if (row x).val≤(mark j).val ∧ (mark j).val-(row x).val<u
        then t i^(u-1-((mark j).val-(row x).val)) else 0) :
    ∃x:ℂ,x≠0 ∧ (∀i,1-t i*x≠0) ∧
      (Matrix.of (fun j k=>∑ i,w j i*Y (pre k) i/(1-t i*x))).det≠0 ∧
      Function.Surjective (Matrix.of (fun j k=>∑ i,w j i*Y (pre k) i/(1-t i*x))).mulVec := by
  classical
  have hZero (j k:Fin D):∑i,w j i*Y (pre k) i=0 := by
    have hz:=congrFun (hY j) (pre k)
    simpa [Matrix.mulVec,dotProduct,mul_comm] using hz
  have hMom:∀j k:Fin D,∑i,t i*w j i*Y (pre k) i=if j=k then 1 else 0 := by
    intro j k
    have h:=hMoment j (mark j) (pre k) 2 (by have:=hp j;omega)
    have hRead:markedMoment1405 t Y w 2 j (mark j) (pre k)=
        t (mark j)*(∑i,w j i*Y (pre k) i)+(∑i,t i*w j i*Y (pre k) i) := by
      unfold markedMoment1405
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
        show 2-1-0=1 by decide,show 2-1-1=0 by decide,one_mul,mul_one,
        Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hRead,hZero,mul_zero,zero_add] at h
    rw [h]
    by_cases hj:j=k
    · subst k
      have hh:=hp j
      rw [if_pos (by omega : (row (pre j)).val ≤ (mark j).val ∧
        (mark j).val - (row (pre j)).val < 2),if_pos rfl]
      rw [show 2-1-((mark j).val-(row (pre j)).val)=0 by omega,pow_zero]
    · rw [if_neg hj]
      apply if_neg
      rintro ⟨ha,hb⟩
      have hne:(row (pre k)).val≠(mark j).val := by
        intro he
        exact hdis (pre k) j (Fin.ext he)
      have hm:=hp k
      have he:(mark j).val=(mark k).val:=by omega
      exact hj (mark.injective (Fin.ext he))
  obtain ⟨x,hx,hpole,hdet⟩:=paired_recip_predecessor_open1550 t w (fun k i=>Y (pre k) i) hZero hMom
  exact ⟨x,hx,hpole,hdet,Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))⟩

#print axioms paired_marked_predecessor_open1550
end
end RectangularH3.Four.V24
