import SplitR2NestedCommon172
import SplitR2NestedPhysical172
import SplitReceiverSlice166
import SplitR2UnitOrigin171

namespace RectangularH3.SmallWide.Split171
open Matrix Submodule MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split166 RectangularH3.SmallWide.Split167
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

def r2RecvF (D : R2FrozenReceiverFrame) (x : Params → ℂ) : Matrix (Fin 66) (Fin 27) ℂ :=
  (polyHead (b:=66) (s:=39) D (markRows own2)).map (eval x)

theorem r2RecvF_exact (F : Frames) (D : R2FrozenReceiverFrame)
    (hD : F 2=D) (x : Params → ℂ) : Hc F x 2 = r2RecvF D x := by
  exact congrArg (fun T : R2FrozenReceiverFrame =>
    (polyHead (b:=66) (s:=39) T (markRows own2)).map (eval x)) hD

def r2MidRow (E0 : D0) (E14 : D14) (F : Frames) (x : Params → ℂ) :
    R2Seat → Fin 27 → Coords 66 :=
  Sum.elim (fun s j => midRaw x (r2Block.labels s j)) (r2NestedLiteralMid E0 E14 F x)

def r2ThirdRow (z : ListOf 593 118) : R2Seat → Fin 27 → Coords 118 :=
  Sum.elim (fun s j => z (unit2Third s j)) (fun s j => z (r2NestedThird s j))

theorem r2_middle_incoming (F : Frames) (x : Params → ℂ)
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0) :
    Function.Surjective (fun X : Fin 40 → ℂ =>
      vecMul X (labels (midRaw x) (lab roster 1) * Hc F x 2)) := by
  let j : Pick 1 := Fin.castLEEmb (by decide)
  exact incoming_of_selected (b:=66) (s:=39) (n:=40) _ j (hP 1 j)

theorem r2_rows_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E0 : D0) (E14 : D14)
    (hE0 : ∀ j,outPart E0 j=free0 j) (hE14 : ∀ j,outPart E14 j=free14 j)
    (s : R2Seat) (j : Fin 27) :
    box (axis (2 : Fin 15)) (r2MidRow E0 E14 F x s j) (r2ThirdRow z s j) ∈
      sameRaw roster next address (midRaw x) z := by
  rcases s with s|s
  · exact r2_unit_origin F x z hF hP s j
  · exact r2_nested_literal_origin F x z hF hP E0 E14 hE0 hE14 s j

theorem r2_third_projection (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hZ : ∀ t : Exterior roster next 2,vecMul (z t.val) G=axis (thirdAssigned 2 t.val))
    (s : R2Seat) (j : Fin 27) :
    vecMul (r2ThirdRow z s j) G=axis (r2SlotsEquiv s) := by
  rcases s with s|s
  · exact r2_unit_third_of_full z G hZ s j
  · exact r2_nested_third_of_full z G hZ s j

theorem r2_middle_projection
    (F : Frames) (D : R2FrozenReceiverFrame) (x : Params → ℂ) (hD : F 2=D)
    (E0 : D0) (E14 : D14)
    (S : ∀ j,R2FrozenSuccessorFrame j) (E : ∀ j,R2FrozenDonorFrame j)
    (hN : ∀ s j,vecMul (r2NestedLiteralMid E0 E14 F x s j) (r2RecvF D x) =
      ((r2NestedLiteral s (S s) D (E s)).map (eval x)).col j)
    (s : R2Seat) (j : Fin 27) :
    vecMul (r2MidRow E0 E14 F x s j) (Hc F x 2) =
      ((r2AllMiddle D S E s).map (eval x)).col j := by
  rw [r2RecvF_exact F D hD x]
  rcases s with s|s
  · exact (unitPoly_col r2Block D s x j).symm
  · exact hN s j

/-- Physical assembly, with no assumption that the third quotient vectors
are coordinate axes. This is the form for a later common-point readback. -/
def r2_ready_at_span
    (F : Frames) (x : Params → ℂ)
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (hG : QuotientSplit (Centered.AmbientCharge.labelRows z (segmentedHead 2)) G)
    (E0 : D0) (E14 : D14)
    (hE0 : ∀ j,outPart E0 j=free0 j) (hE14 : ∀ j,outPart E14 j=free14 j)
    (hs : span ℂ (Set.range (fun j : R2Seat × Fin 27 => pair
      (vecMul (r2MidRow E0 E14 F x j.1 j.2) (Hc F x 2))
      (vecMul (r2ThirdRow z j.1 j.2) G)))=⊤) :
    @ReceiverReady 15 66 118 593 m roster next address (midRaw x) z 2 where
  F := Hc F x 2
  G := G
  middle := hF 2
  third := hG
  incoming := r2_middle_incoming F x hP
  T := R2Seat × Fin 27
  Y := fun j => r2MidRow E0 E14 F x j.1 j.2
  Z := fun j => r2ThirdRow z j.1 j.2
  origins := fun j => r2_rows_origin F x z hF hP E0 E14 hE0 hE14 j.1 j.2
  projected := hs

/-- Converts a common middle and third rank certificate into the actual
receiver-ready certificate, with only the nested column identity as
an outstanding readback premise. All raw origins are checked here. -/
def r2_ready_of_literal
    (F : Frames) (D : R2FrozenReceiverFrame) (x : Params → ℂ) (hD : F 2=D)
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (hG : QuotientSplit (Centered.AmbientCharge.labelRows z (segmentedHead 2)) G)
    (hZ : ∀ t : Exterior roster next 2,vecMul (z t.val) G=axis (thirdAssigned 2 t.val))
    (E0 : D0) (E14 : D14)
    (hE0 : ∀ j,outPart E0 j=free0 j) (hE14 : ∀ j,outPart E14 j=free14 j)
    (S : ∀ j,R2FrozenSuccessorFrame j) (E : ∀ j,R2FrozenDonorFrame j)
    (hr : ∀ s,Function.Surjective (((r2AllMiddle D S E s).map (eval x)).mulVec))
    (hN : ∀ s j,vecMul (r2NestedLiteralMid E0 E14 F x s j) (r2RecvF D x) =
      ((r2NestedLiteral s (S s) D (E s)).map (eval x)).col j) :
    @ReceiverReady 15 66 118 593 m roster next address (midRaw x) z 2 := by
    apply r2_ready_at_span F x z G hF hP hG E0 E14 hE0 hE14
    have he : (fun j : R2Seat × Fin 27 => pair
        (vecMul (r2MidRow E0 E14 F x j.1 j.2) (Hc F x 2))
        (vecMul (r2ThirdRow z j.1 j.2) G)) =
      (fun j : R2Seat × Fin 27 => pair
        (((r2AllMiddle D S E j.1).map (eval x)).col j.2) (axis (r2SlotsEquiv j.1))) :=
      funext fun j => congrArg₂ pair
        (r2_middle_projection F D x hD E0 E14 S E hN j.1 j.2)
        (r2_third_projection z G hZ j.1 j.2)
    rw [he]
    exact r2_projected_full (fun s => (r2AllMiddle D S E s).map (eval x)) hr

#print axioms r2_ready_of_literal
end
end RectangularH3.SmallWide.Split171
