import FourMarkedFrameCore1405
import FourPairedWeight1520
namespace RectangularH3.Four.V24
open RectangularH3.EvenDivisor
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

theorem paired_marked_frame1520 {R:Type*} [Fintype R] {D m:ℕ}
    (row:R↪Fin m) (mark:Fin D↪Fin m) (hdis:∀x j,row x≠mark j)
    (t:Fin m→ℂ) (ht:Function.Injective t) (ht0:∀i,t i≠0) :
    ∃ (Y:Matrix R (Fin m) ℂ) (w:Fin D→Fin m→ℂ),
      Function.Surjective Y.mulVec ∧
      (∀x i,Y x i=paperP1302 t (row x).val (t i)) ∧
      (∀ j,Y.mulVec (w j)=0) ∧
      (∀ j i,w j i≠0) ∧
      (∀ j i x u,u-1≤(mark j).val →
        markedMoment1405 t Y w u j i x =
          if (row x).val≤(mark j).val ∧ (mark j).val-(row x).val<u
          then t i^(u-1-((mark j).val-(row x).val)) else 0) := by
  classical
  obtain ⟨v,hv⟩:=paper_moment_frame1302 t ht
  let Y:Matrix (R) (Fin m) ℂ:=fun x i=>paperP1302 t (row x).val (t i)
  let w:Fin D→Fin m→ℂ:=fun j=>v (mark j)
  have hdual (a:Fin m) (x:R) : Y.mulVec (v a) x=if row x=a then 1 else 0 := by
    have hh:=hv a (row x).val 0 (row x).isLt (Nat.zero_le _)
    simpa [Y,Matrix.mulVec,dotProduct,Fin.ext_iff] using hh
  refine ⟨Y,w,?_,?_,?_,?_,?_⟩
  · intro z
    refine ⟨fun i=>∑ x,z x*v (row x) i,?_⟩
    funext x
    change (∑ i,Y x i*(∑ y,z y*v (row y) i))=z x
    calc
      _=∑ y,z y*(Y.mulVec (v (row y)) x) := by
        simp only [Finset.mul_sum,Matrix.mulVec,dotProduct]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro y _
        apply Finset.sum_congr rfl;intro i _;ring
      _=z x := by simp [hdual,row.injective.eq_iff]
  · intro x i
    rfl
  · intro j
    funext x
    simpa [w,hdis] using hdual (mark j) x
  · intro j i
    apply paired_dual_weight_ne_zero1520 t ht ht0 v _ (mark j) i
    intro a s
    have hh:=hv a s.val 0 s.isLt (Nat.zero_le _)
    simpa [Fin.ext_iff] using hh
  · intro j i x u hu
    have hh:=paper_divided_moment1302 t v hv (mark j) (row x).val u (row x).isLt
      hu i
    simpa only [markedMoment1405,Y,w] using hh


#print axioms paired_marked_frame1520
end
end RectangularH3.Four.V24
