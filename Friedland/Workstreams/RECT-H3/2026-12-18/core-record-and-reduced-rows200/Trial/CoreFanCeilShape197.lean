import CoreFanCapacity197
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_ceil_choice197 {E B q : ℕ} (hB : 0<B) (hq : 0<q)
    (lo : (q-1)*B<E) (hi : E<(q+1)*B) :
    let h := (E+B-1)/B
    h=q ∨ h=q+1 := by
  dsimp only
  have hshift : (q-1)*B+B=q*B := by
    calc
      _ = (q-1+1)*B := by ring
      _ = _ := by rw [show q-1+1=q by omega]
  have hshift' : (q+1)*B+B=(q+2)*B := by
    ring
  have hlow : q ≤ (E+B-1)/B := (Nat.le_div_iff_mul_le hB).2 (by omega)
  have hhigh : (E+B-1)/B < q+2 := (Nat.div_lt_iff_lt_mul hB).2 (by omega)
  omega

/-- The shape dispatch is total at the exact cutoff, including 849 and
850. The first-coordinate arithmetic from §2 enters only through q. -/
theorem coreFan_choose_shape197 {a b E : ℕ} (ha : 9≤a) (hb : 600≤b)
    {q : ℕ} (hql : 3≤q) (hqu : q≤8) (hqA : 3*q-2≤a)
    (hkb : q+2<b)
    (lo : (q-1)*(b-(q+2))<E) (hi : E<(q+1)*(b-(q+2)))
    (hFour : 4≤(E+(b-(q+2))-1)/(b-(q+2))) :
    ∃ m : ReserveShape197, let P := reserveParams197 m
      P.k=q+2 ∧ P.h=(E+(b-(q+2))-1)/(b-(q+2)) ∧
      P.a₀≤a ∧ P.b₀≤b := by
  rcases coreFan_ceil_choice197 (by omega : 0<b-(q+2)) (by omega : 0<q) lo hi with hh | hh
  · have hq4 : 4≤q := by omega
    by_cases hw : q=8 ∧ 850≤b
    · obtain ⟨rfl,hb₈₅₀⟩ := hw
      exact ⟨.eightWide,rfl,hh.symm,by norm_num at hqA; exact hqA,hb₈₅₀⟩
    · let i : Fin 5 := ⟨q-4,by omega⟩
      have e : i.val+4=q := by dsimp [i]; omega
      refine ⟨.lower i,?_,?_,?_,hb⟩
      · change i.val+4+2=q+2
        rw [e]
      · change i.val+4=_
        rw [e,hh]
      · change max 9 (3*(i.val+4)-2)≤a
        rw [e]
        exact max_le ha hqA
  · let i : Fin 6 := ⟨q-3,by omega⟩
    have e : i.val+3=q := by dsimp [i]; omega
    refine ⟨.upper i,?_,?_,?_,hb⟩
    · change i.val+3+2=q+2
      rw [e]
    · change i.val+3+1=_
      rw [e,hh]
    · change max 9 (3*(i.val+3)-2)≤a
      rw [e]
      exact max_le ha hqA

#print axioms coreFan_choose_shape197
end RectangularH3.FortyEight.SmallWide
