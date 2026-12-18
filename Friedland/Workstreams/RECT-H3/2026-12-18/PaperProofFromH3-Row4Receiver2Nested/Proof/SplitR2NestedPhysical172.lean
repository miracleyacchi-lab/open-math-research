import SplitR2NestedCoreTable172
import SplitReceiverClosed165

namespace RectangularH3.SmallWide.Split171
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split167
open RectangularH3.SmallWide.Split169
noncomputable section

private theorem present (s : Fin 12) :
    ∀ j, ((r2NestedUnitLabel s j).isSome || (r2CoreLabel s j).isSome) = true := by
  fin_cases s <;> decide +kernel

/-- The literal physical middle vector in every receipt column. -/
def r2NestedLiteralMid (E0 : D0) (E14 : D14) (F : Frames) (x : Params → ℂ)
    (s : Fin 12) (j : Fin 27) : Coords 66 :=
  match hu : r2NestedUnitLabel s j with
  | some n => midRaw x ⟨n,(r2_nested_unit_ok s j n hu).1⟩
  | none =>
    match hc : r2CoreLabel s j with
    | some (i,t,k) =>
      let k' : Fin 13 := ⟨k,(r2_core_only s j i t k hc).2.1⟩
      if i=0 then r2_core0 E0 (midRaw x) (Hc F x 1) k'
      else r2_core14 E14 (midRaw x) (Hc F x 0) k'
    | none => 0

/-- All 324 exact receipt-order rows, with the actual common third
factor, originate in the physical split tangent-limit space. -/
theorem r2_nested_literal_origin
    (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
        (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E0 : D0) (E14 : D14)
    (hE0 : ∀ j,outPart E0 j=free0 j) (hE14 : ∀ j,outPart E14 j=free14 j)
    (s : Fin 12) (j : Fin 27) :
    box (axis (2 : Fin 15)) (r2NestedLiteralMid E0 E14 F x s j) (z (r2NestedThird s j))
      ∈ sameRaw roster next address (midRaw x) z := by
  unfold r2NestedLiteralMid
  split
  · rename_i n hn
    exact r2_nested_unit_origin F x z hF hP s j n hn
  · rename_i hu
    split
    · rename_i i t k hc
      exact r2_core_row_origin (midRaw x) z (Hc F x 1) (Hc F x 0) (hF 1) (hF 0)
        E0 E14 hE0 hE14 s j i t k hc (r2_core_only s j i t k hc).2.1
    · rename_i hc
      have hh := present s j
      simp [hu,hc] at hh

#print axioms r2_nested_literal_origin
end
end RectangularH3.SmallWide.Split171
