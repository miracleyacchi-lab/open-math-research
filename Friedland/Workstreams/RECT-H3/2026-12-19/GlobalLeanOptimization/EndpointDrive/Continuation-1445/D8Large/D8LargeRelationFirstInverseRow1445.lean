import D8LargeRelationRetained01To081445
import D8LargeRelationRetained09To161445
import D8LargeRelationRetained17To241445
import D8LargeRelationRetained25To321445
import D8LargeRelationRetained33To401445
import D8LargeRelationRetained41To481445
namespace RectangularH3.Case3aD8Gale
open Gale Matrix
open scoped BigOperators

theorem large_relation_first_inverse_row1445 (t : I8) (k : Fin 8) :
    (∑ r : Fin 8 × Fin 57, (paddedLargeU1445 r.1 r.2 : ZMod 1009) *
      galeReduced1422 L8 sharedH1422 r (t,k)) =
        (if (finSumFinEquiv t).val=0 ∧ k=0 then 1 else 0) := by
  cases t with
  | inl ti => exact large_relation_first_inverse_donor_columns1445 ti k
  | inr ti =>
    by_cases hz : ti = 0
    · subst ti
      exact large_relation_first_inverse_first_retained1445 k
    apply Retained1445.checked_entry
    have hpos : 0 < ti.val := by
      by_contra! h
      exact hz (Fin.ext (by omega))
    have useRange (lo : Nat) (h : ∀ i : Fin 8, Retained1445.Check (.inr (Fin.ofNat 49 (lo+i.val))))
        (ha : lo ≤ ti.val) (hb : ti.val < lo+8) : Retained1445.Check (.inr ti) := by
      let i : Fin 8 := ⟨ti.val-lo,by omega⟩
      have he : Fin.ofNat 49 (lo+i.val) = ti := by
        apply Fin.ext
        change (lo+(ti.val-lo))%49=ti.val
        rw [Nat.add_sub_of_le ha,Nat.mod_eq_of_lt ti.isLt]
      simpa only [he] using h i
    by_cases h1 : ti.val < 9
    · exact useRange 1 Retained1445.check01 (by omega) h1
    by_cases h9 : ti.val < 17
    · exact useRange 9 Retained1445.check09 (by omega) h9
    by_cases h17 : ti.val < 25
    · exact useRange 17 Retained1445.check17 (by omega) h17
    by_cases h25 : ti.val < 33
    · exact useRange 25 Retained1445.check25 (by omega) h25
    by_cases h33 : ti.val < 41
    · exact useRange 33 Retained1445.check33 (by omega) h33
    exact useRange 41 Retained1445.check41 (by omega) ti.isLt

#print axioms large_relation_first_inverse_row1445
end RectangularH3.Case3aD8Gale
