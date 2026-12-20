import ThirdGridGeometryNext
import ThirdAllocationArithmeticBridgeNext

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

/-- Convert an already checked numerical allocation receipt into the
literal GridSpan without re-evaluating any finite numerical predicate. -/
theorem grid_of_allocReceipt_next {a b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (ha : 3≤a) (rec : allocReceiptNext a b r arr) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  have hexp : expected a b (a+b+1)=r := by
    unfold expected
    rw [Nat.ceilDiv_eq_add_pred_div, show a+b+(a+b+1)-2=2*(a+b)-1 by omega]
    exact rec.1.symm
  rw [hexp]
  let M (i : Fin a) := allocOwnerNext a r i
  let d (i : Fin a) : Fin 3 := ⟨allocClassNext a b r i,(rec.2.1 i).1⟩
  let A (i g : Fin a) := allocReadNext arr i g
  let Q (j : Fin 3) (g : Fin a) := allocQtyNext a b r arr j g
  have hR : ∑ i, M i = r := by
    change (∑ i : Fin a, allocOwnerNext a r i)=r
    rw [allocOwnerPrefixSum_next,Nat.mul_div_cancel_left _ (by omega : 0<a)]
  have hcol (j : Fin 3) (g : Fin a) : (∑ i : {i : Fin a // d i=j}, A i.val g)=Q j g := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin a => d i = j), A i g :=
        (Finset.sum_subtype (p := fun i : Fin a => d i=j)
          (Finset.univ.filter (fun i : Fin a => d i=j)) (by simp) (fun i => A i g)).symm
      _ = _ := by
        rw [Finset.sum_filter]
        dsimp only [Q,allocQtyNext,A]
        apply Finset.sum_congr rfl
        intro i _
        simp only [show (d i=j) ↔ allocClassNext a b r i=j.val from Fin.ext_iff]
  have hs (i g : Fin a) : A i g=0 ∨ (d i).val+1≤A i g := by
    by_cases hz : A i g=0
    · exact .inl hz
    · exact .inr ((rec.2.1 i).2.2 g (Nat.pos_of_ne_zero hz)).2.2
  have hl (i g : Fin a) (hpos : 0 < A i g) : i ≠ g ∧ finRotate a i ≠ g := by
    have hlit := (rec.2.1 i).2.2 g hpos
    refine ⟨hlit.1,?_⟩
    intro he
    apply hlit.2.1
    rw [← allocRotateValue_next ha i, he]
  have hp (g : Fin a) : M ((finRotate a).symm g) = allocOwnerNext a r (allocPriorNext a g) := by
    dsimp only [M]
    rw [allocRotatePrevValue_next ha]
  have he (g : Fin a) : (a+b+1)-(M g+M ((finRotate a).symm g))=allocWidthNext a b r g := by
    rw [hp]
    dsimp [M,allocWidthNext]
    omega
  have hb (g : Fin a) : M g ≤ b := (rec.2.2 g).1
  have hf (g : Fin a) : b ≤ M g + M ((finRotate a).symm g) := by
    rw [hp]
    exact (rec.2.2 g).2.1
  refine grid_of_grouped_third_next ha M hR d A Q (fun i => (rec.2.1 i).2.1)
    hcol hs hl hb ?_ hf ?_ ?_ ?_ ?_
  · intro g
    have hh : 5 ≤ allocWidthNext a b r g := (rec.2.2 g).2.2.1
    rw [← he g] at hh
    omega
  · intro i
    have htotal : b ≤ M (finRotate a i) + M i := by
      simpa only [Equiv.symm_apply_apply] using hf (finRotate a i)
    have hsm : M (finRotate a i) ≤ b := hb (finRotate a i)
    have hd : (d i).val = M i + M (finRotate a i) - b := by
      dsimp [d,allocClassNext,M]
      rw [allocRotateValue_next ha]
    omega
  · intro g j
    rw [he g]
    have hj := j.isLt
    have hh : 5 ≤ allocWidthNext a b r g := (rec.2.2 g).2.2.1
    omega
  · intro g
    rw [he g]
    exact (rec.2.2 g).2.2.2.1
  · intro g
    rw [he g,hp]
    exact (rec.2.2 g).2.2.2.2

#print axioms grid_of_allocReceipt_next
end RectangularH3.EarlyTransport46
