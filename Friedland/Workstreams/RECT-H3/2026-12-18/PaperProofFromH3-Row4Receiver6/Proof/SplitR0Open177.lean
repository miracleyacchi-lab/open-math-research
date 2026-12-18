import SplitReceiverOpen176
import SplitReceiverClosed165
import SplitSeatLabel39_164

namespace RectangularH3.SmallWide.Split177
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split162.Pilot RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split164 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split174 RectangularH3.SmallWide.Split175 RectangularH3.SmallWide.Split176
noncomputable section

abbrev R0A := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R0E := Fin 26 ⊕ Fin 14 ≃ Fin 40

def r0Label : Seat39 → Fin 27 → Fin 593
  | .inl s => nestedPhys (.inl s)
  | .inr (.inl s) => nestedPhys (.inr s)
  | .inr (.inr s) => unitThirdMark s

def r0Middle (A : R0A) (B : RecFrame) (E : R0E) (D : DonorFrame) (x : Params → ℂ) :
    Seat39 → Fin 27 → Coords 66
  | .inl s => nestedMiddle A B E D (midRaw x) (.inl s)
  | .inr (.inl s) => nestedMiddle A B E D (midRaw x) (.inr s)
  | .inr (.inr s) => fun j => midRaw x (unitMarks s j)

set_option maxHeartbeats 1000000 in
theorem r0_nested_origin (A : R0A) (B : RecFrame) (E : R0E) (D : DonorFrame)
    (hE : ∀ j, outPart E j=Split160.Pilot09.fixed j)
    (hD : ∀ j, outPart D j=Pilot2527.fixed j)
    (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (frames A B) x g))
    (hP : ∀ i (j : Pick i), (((labels (midRaw x) (lab roster i))*
      Hc (frames A B) x (next i)).submatrix j id).det≠0)
    (s : NestedSeat) (j : Fin 27) :
    box (axis 0) (nestedMiddle A B E D (midRaw x) s j) (commonThirdRaw q (nestedPhys s j))
      ∈ sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  let F := frames A B
  let y := midRaw x
  have L13 : Hc F x 13 = literalHeadQuotient (s:=40) (b:=66) (Pilot2527.succFrame B) (labels y (lab roster 13)) :=
    (Hc_read F x 13).trans (congrArg (fun E : Fin 40 ⊕ Fin 26 ≃ Fin 66 =>
      literalHeadQuotient (s:=40) (b:=66) E (labels y (lab roster 13))) (frames13 A B))
  have L14 : Hc F x 14 = literalHeadQuotient (s:=40) (b:=66) A (labels y (lab roster 14)) :=
    (Hc_read F x 14).trans (congrArg (fun E : Fin 40 ⊕ Fin 26 ≃ Fin 66 =>
      literalHeadQuotient (s:=40) (b:=66) E (labels y (lab roster 14))) (frames14 A B))
  have h13 := (congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
    QuotientSplit (labels y (lab roster 13)) A) L13).mp (hF 13)
  have h14 := (congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
    QuotientSplit (labels y (lab roster 14)) A) L14).mp (hF 14)
  have hg12 (k : Fin 26 ↪ Fin 39) :
      ((labels y (lab roster 12)*literalHeadQuotient (s:=40) (b:=66) (Pilot2527.succFrame B)
        (labels y (lab roster 13))).submatrix k id).det≠0 :=
    (congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
       ((labels y (lab roster 12)*A).submatrix k id).det≠0) L13).mp (hP 12 k)
  have hg13 (k : Fin 26 ↪ Fin 40) :
      ((labels y (lab roster 13)*literalHeadQuotient (s:=40) (b:=66) A
        (labels y (lab roster 14))).submatrix k id).det≠0 :=
    (congrArg (fun A : Matrix (Fin 66) (Fin 26) ℂ =>
       ((labels y (lab roster 13)*A).submatrix k id).det≠0) L14).mp (hP 13 k)
  exact nested_row_origin A B E D hE hD y (commonThirdRaw q) h13 h14 hg12 hg13 s j

theorem r0_origin (A : R0A) (B : RecFrame) (E : R0E) (D : DonorFrame)
    (hE : ∀ j, outPart E j=Split160.Pilot09.fixed j)
    (hD : ∀ j, outPart D j=Pilot2527.fixed j)
    (x : Params → ℂ) (q : ThirdParams → ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (frames A B) x g))
    (hP : ∀ i (j : Pick i), (((labels (midRaw x) (lab roster i))*
      Hc (frames A B) x (next i)).submatrix j id).det≠0)
    (s : Seat39) (j : Fin 27) :
    box (axis 0) (r0Middle A B E D x s j) (commonThirdRaw q (r0Label s j))
      ∈ sameRaw roster next address (midRaw x) (commonThirdRaw q) := by
  rcases s with s|(s|s)
  · exact r0_nested_origin A B E D hE hD x q hF hP (.inl s) j
  · exact r0_nested_origin A B E D hE hD x q hF hP (.inr s) j
  · exact verified_unit_origin (frames A B) x (commonThirdRaw q) hF hP s j

theorem r0_projection (A : R0A) (B : RecFrame) (E : R0E) (D : DonorFrame)
    (x : Params → ℂ) (s : Seat39) (j : Fin 27) :
    vecMul (r0Middle A B E D x s j) (Hc (frames A B) x 0) =
      ((receiver39 A B E D s).map (eval x)).col j := by
  rcases s with s|(s|s)
  · rw [Hc_read,frames0]
    exact nested_middle_column A B E D x (.inl s) j
  · rw [Hc_read,frames0]
    exact nested_middle_column A B E D x (.inr s) j
  · unfold Hc Hp
    rw [frames0]
    have he : lab roster (0:Fin 15) = Split162.Pilot.own := by
      apply Function.Embedding.ext
      intro i
      apply Fin.ext
      change (roster ⟨0,(i : Fin (m 0))⟩).val=i.val
      simpa only [show RectangularH3.SmallWide.Split158.Pilot.p 0=0 by decide,zero_add] using
        (roster_number 0 i)
    rw [he]
    exact (unitMatrix_col B s x j).symm

theorem r0_third_axis (T : ThirdFrame 0) (q : ThirdParams → ℂ)
    (hq : ∀ t : Exterior roster next 0,
      vecMul (commonThirdRaw q t.val) ((commonThirdPoly 0 T).map (eval q)) =
        axis (thirdAssigned 0 t.val)) (s : Seat39) (j : Fin 27) :
    vecMul (commonThirdRaw q (r0Label s j)) ((commonThirdPoly 0 T).map (eval q)) =
      axis (seatEquiv39 s) := by
  rcases s with s|(s|s)
  · exact nestedPhys_third _ _ hq (.inl s) j
  · exact nestedPhys_third _ _ hq (.inr s) j
  · exact unit_third_factor_of_full _ _ hq s j

theorem receiver0_open : ReceiverOpen 0 := by
  obtain ⟨A,B,E,D,hE,hD,hw⟩ := receiver39_aligned_middle
  obtain ⟨x,_,hx⟩ := hw 1 one_ne_zero
  let T : ThirdFrame 0 := finSumFinEquiv
  obtain ⟨q,_,hq⟩ := full_segmented_third 0 T
  apply receiver_open_of_export
    (common_receiver_export 0 (frames A B) T (receiver39 A B E D) r0Label (r0Middle A B E D)
      ⟨Sum.elim x q,common_joint_surj 0 T (receiver39 A B E D) r0Label seatEquiv39 x q hx
        (r0_third_axis T q hq)⟩
      (r0_origin A B E D hE hD) (r0_projection A B E D))

#print axioms receiver0_open
end
end RectangularH3.SmallWide.Split177
