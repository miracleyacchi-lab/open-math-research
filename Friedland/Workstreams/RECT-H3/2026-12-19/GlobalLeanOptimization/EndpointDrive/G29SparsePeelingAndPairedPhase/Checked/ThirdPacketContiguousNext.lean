import ThirdPacketGroupedAddresses
import ThirdPacketSplitNext
import Mathlib.Algebra.BigOperators.Fin

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
noncomputable section

def thirdPacketSizeNext (P n : ℕ) (j : Fin (splitThirdPacketNext P n).length) : ℕ :=
  (splitThirdPacketNext P n)[j]

private theorem sum_ofFn_third_next {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f).sum = ∑ j, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

theorem thirdPacketSizeNext_sum (P n : ℕ) (hP : 0<P) (hn : n=0 ∨ P≤n) :
    (∑ j, thirdPacketSizeNext P n j) = n := by
  calc
    _ = (List.ofFn (thirdPacketSizeNext P n)).sum := (sum_ofFn_third_next _).symm
    _ = (splitThirdPacketNext P n).sum := by rw [show List.ofFn (thirdPacketSizeNext P n) =
        splitThirdPacketNext P n from List.ofFn_getElem]
    _ = n := splitThirdPacketNext_sum P n hP hn

def thirdPacketInnerNext (P n : ℕ) (hP : 0<P) (hn : n=0 ∨ P≤n) :
    (Σ j : Fin (splitThirdPacketNext P n).length, Fin (thirdPacketSizeNext P n j)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr (thirdPacketSizeNext_sum P n hP hn))

theorem thirdPacketInnerNext_value (P n : ℕ) (hP : 0<P) (hn : n=0 ∨ P≤n)
    (j : Fin (splitThirdPacketNext P n).length) (t : Fin (thirdPacketSizeNext P n j)) :
    (thirdPacketInnerNext P n hP hn ⟨j,t⟩).val =
      (∑ z : Fin j, thirdPacketSizeNext P n (Fin.castLE j.isLt.le z)) + t.val := by
  exact finSigmaFinEquiv_apply ⟨j,t⟩

def thirdPacketOuterNext {n : ℕ} (A : Fin n → ℕ) (q : ℕ) (hq : ∑ i, A i=q) :
    (Σ i, Fin (A i)) ≃ Fin q :=
  finSigmaFinEquiv.trans (finCongr hq)

theorem thirdPacketOuterNext_value {n : ℕ} (A : Fin n → ℕ) (q : ℕ) (hq : ∑ i, A i=q)
    (i : Fin n) (t : Fin (A i)) :
    (thirdPacketOuterNext A q hq ⟨i,t⟩).val =
      (∑ z : Fin i, A (Fin.castLE i.isLt.le z)) + t.val := by
  exact finSigmaFinEquiv_apply ⟨i,t⟩

end
end RectangularH3.EarlyTransport46
