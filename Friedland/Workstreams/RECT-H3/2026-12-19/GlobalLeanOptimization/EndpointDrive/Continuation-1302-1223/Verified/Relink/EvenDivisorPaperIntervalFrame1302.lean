import EvenDivisorPaperMoment1302
import EvenDivisorFirstPartnerBundle1302
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators

/-- One frame for §6.157 and §6.159: the original exponent roster is arbitrary
subject to the interval/mark incidence. The ordinary label and the marked
predecessors are read in the same row numbering. -/
theorem paper_interval_common_frame1302 (k D : ℕ) (hk:0<k) (hD:0<D)
    (row : Fin (k+D) ↪ Fin (k+2*D))
    (mark : Fin D ↪ Fin (k+2*D))
    (hzero : (row ⟨0,by omega⟩).val=0)
    (hdis : ∀ i j,row i≠mark j)
    (hpred : ∀ j,(row (predecessor1302 k D j)).val+1=(mark j).val)
    (t : Fin (k+2*D)→ℂ) (ht : Function.Injective t) :
    ∃ (Y : Matrix (Fin (k+D)) (Fin (k+2*D)) ℂ)
      (w : Fin D→Fin (k+2*D)→ℂ),
      Function.Surjective Y.mulVec ∧
      (∀ i,Y ⟨0,by omega⟩ i=1) ∧
      (∀ j,Y.mulVec (w j)=0) ∧
      (∀ j,Y.mulVec (fun i=>t i*w j i)=
          fun i=>if i=predecessor1302 k D j then 1 else 0) ∧
      (∀ j s u i,u-1≤(mark j).val →
        (∑ l,(∑ h ∈ Finset.range u,t i^(u-1-h)*t l^h)*
          Y s l*w j l) =
          if (row s).val≤(mark j).val ∧ (mark j).val-(row s).val<u
          then t i^(u-1-((mark j).val-(row s).val)) else 0) := by
  classical
  obtain ⟨v,hv⟩:=paper_moment_frame1302 t ht
  let Y : Matrix (Fin (k+D)) (Fin (k+2*D)) ℂ := fun i l=>paperP1302 t (row i).val (t l)
  let w : Fin D→Fin (k+2*D)→ℂ := fun j=>v (mark j)
  have hvY (a : Fin (k+2*D)) (i : Fin (k+D)) :
      Y.mulVec (v a) i=if row i=a then 1 else 0 := by
    have hh:=hv a (row i).val 0 (row i).isLt (Nat.zero_le _)
    simpa [Y,Matrix.mulVec,dotProduct,Fin.ext_iff] using hh
  refine ⟨Y,w,?_,?_,?_,?_,?_⟩
  · intro z
    refine ⟨fun l=>∑ j,z j*v (row j) l,?_⟩
    funext i
    change (∑ l,Y i l*(∑ j,z j*v (row j) l))=z i
    calc
      _=∑ j,z j*(Y.mulVec (v (row j)) i) := by
        simp only [Finset.mul_sum,Matrix.mulVec,dotProduct]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _=z i := by simp [hvY,row.injective.eq_iff]
  · intro i
    simp [Y,hzero,paperP_zero1302]
  · intro j
    funext i
    simpa [w,hdis] using hvY (mark j) i
  · intro j
    funext i
    have hm : 1≤(mark j).val := by rw [←hpred j]; omega
    have hh:=hv (mark j) (row i).val 1 (row i).isLt hm
    have hp : (row i).val+1=(mark j).val ↔ i=predecessor1302 k D j := by
      rw [←hpred j]
      constructor
      · intro h
        apply row.injective
        apply Fin.ext
        omega
      · rintro rfl
        rfl
    simp only [hp, pow_one] at hh
    change (∑ l,paperP1302 t (row i).val (t l)*(t l*v (mark j) l))=_
    rw [←hh]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · intro j s u i hh
    exact paper_divided_moment1302 t v hv (mark j) (row s).val u (row s).isLt hh i

#print axioms paper_interval_common_frame1302
end RectangularH3.EvenDivisor
