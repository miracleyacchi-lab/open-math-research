import SplitR1Data168
import SplitReceiver1NestedThird168

namespace RectangularH3.SmallWide.Split168
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split167
noncomputable section

/-- The one common R1Data witnesses every one of the 286 third factors,
using the exact column index of its checked middle polynomial matrix.
This is independent of how any middle row origin was proved. -/
theorem r1_nested_third_proj (W : R1Data) (t : Tag) (j : Fin 26) :
    vecMul (W.z (r1NestedThird t j)) W.G=axis (r1SeatAxis (.inl t)) :=
  r1_nested_third_of_full W.z W.G W.thirdAt t j

/-- Keep both exact raw mark and its projected third coordinate.
This is convenient at the actual-origin/readback assembly boundary. -/
def R1NestedThirdAligned (W : R1Data) (t : Tag) (j : Fin 26) (p : Fin 593) : Prop :=
  r1NestedThird t j=p ∧ vecMul (W.z p) W.G=axis (r1SeatAxis (.inl t))

theorem r1_aligned_nested_mark (W : R1Data) (t : Tag) (j : Fin 26) (p : Fin 593)
    (h : r1NestedThird t j=p) : R1NestedThirdAligned W t j p :=
  ⟨h,h ▸ r1_nested_third_proj W t j⟩

/-- Exact input-by-input readback, in b_routes' existing axis order.
The left branch (earlier unit, ordinary eval, or core combination)
uses the donor evaluation; only completion uses its own raw mark. -/
theorem r1_regular14_row_third (W : R1Data) (t : Fin 6) (j : Index (t.val+1) (13-t.val) 12) :
    R1NestedThirdAligned W (.inl t) (axes14 t j)
      (Sum.elim (fun _ => r1NestedEval (.inl t)) (reg14 t).completion j) := by
  apply r1_aligned_nested_mark
  exact nested_third_14_columns t j

theorem r1_exception14_row_third (W : R1Data) (j : Index 7 4 15) :
    R1NestedThirdAligned W (.inr (.inl ())) (axes14Exc j)
      (Sum.elim (fun _ => r1NestedEval (.inr (.inl ()))) exc14.completion j) := by
  apply r1_aligned_nested_mark
  exact nested_third_14exc_columns j

theorem r1_regular13_row_third (W : R1Data) (t : Fin 4) (j : Index (t.val+1) (8-t.val) 17) :
    R1NestedThirdAligned W (.inr (.inr t)) (axes13 t j)
      (Sum.elim (fun _ => r1NestedEval (.inr (.inr t))) (reg13 t).completion j) := by
  apply r1_aligned_nested_mark
  exact nested_third_13_columns t j

/-- Typed split views keep earlier delivered units away from the final
ordinary evaluation index. No assumption on killed-only earlier labels
is used: the exceptional ticket delivers six units but kills nine. -/
theorem r1_regular14_types_third (W : R1Data) (t : Fin 6) :
    (∀ k : Fin t.val,
      R1NestedThirdAligned W (.inl t)
        (axes14 t (.inl (.inl (Fin.castSucc k)))) (r1NestedEval (.inl t))) ∧
    R1NestedThirdAligned W (.inl t)
      (axes14 t (.inl (.inl (Fin.last t.val)))) (r1NestedEval (.inl t)) ∧
    (∀ k : Fin (13-t.val),
      R1NestedThirdAligned W (.inl t) (axes14 t (.inl (.inr k))) (r1NestedEval (.inl t))) ∧
    ∀ k : Fin 12,
      R1NestedThirdAligned W (.inl t) (axes14 t (.inr k)) ((reg14 t).completion k) :=
  ⟨fun k => r1_regular14_row_third W t (.inl (.inl (Fin.castSucc k))),
    r1_regular14_row_third W t (.inl (.inl (Fin.last t.val))),
    fun k => r1_regular14_row_third W t (.inl (.inr k)),
    fun k => r1_regular14_row_third W t (.inr k)⟩

theorem r1_exception14_types_third (W : R1Data) :
    (∀ k : Fin 6,
      R1NestedThirdAligned W (.inr (.inl ()))
        (axes14Exc (.inl (.inl (Fin.castSucc k)))) (r1NestedEval (.inr (.inl ())))) ∧
    R1NestedThirdAligned W (.inr (.inl ()))
      (axes14Exc (.inl (.inl (Fin.last 6)))) (r1NestedEval (.inr (.inl ()))) ∧
    (∀ k : Fin 4,
      R1NestedThirdAligned W (.inr (.inl ())) (axes14Exc (.inl (.inr k))) (r1NestedEval (.inr (.inl ())))) ∧
    ∀ k : Fin 15,
      R1NestedThirdAligned W (.inr (.inl ())) (axes14Exc (.inr k)) (exc14.completion k) :=
  ⟨fun k => r1_exception14_row_third W (.inl (.inl (Fin.castSucc k))),
    r1_exception14_row_third W (.inl (.inl (Fin.last 6))),
    fun k => r1_exception14_row_third W (.inl (.inr k)),
    fun k => r1_exception14_row_third W (.inr k)⟩

theorem r1_regular13_types_third (W : R1Data) (t : Fin 4) :
    (∀ k : Fin t.val,
      R1NestedThirdAligned W (.inr (.inr t))
        (axes13 t (.inl (.inl (Fin.castSucc k)))) (r1NestedEval (.inr (.inr t)))) ∧
    R1NestedThirdAligned W (.inr (.inr t))
      (axes13 t (.inl (.inl (Fin.last t.val)))) (r1NestedEval (.inr (.inr t))) ∧
    (∀ k : Fin (8-t.val),
      R1NestedThirdAligned W (.inr (.inr t)) (axes13 t (.inl (.inr k))) (r1NestedEval (.inr (.inr t)))) ∧
    ∀ k : Fin 17,
      R1NestedThirdAligned W (.inr (.inr t)) (axes13 t (.inr k)) ((reg13 t).completion k) :=
  ⟨fun k => r1_regular13_row_third W t (.inl (.inl (Fin.castSucc k))),
    r1_regular13_row_third W t (.inl (.inl (Fin.last t.val))),
    fun k => r1_regular13_row_third W t (.inl (.inr k)),
    fun k => r1_regular13_row_third W t (.inr k)⟩

#print axioms r1_nested_third_proj
#print axioms r1_regular14_types_third
#print axioms r1_exception14_types_third
#print axioms r1_regular13_types_third
end
end RectangularH3.SmallWide.Split168

