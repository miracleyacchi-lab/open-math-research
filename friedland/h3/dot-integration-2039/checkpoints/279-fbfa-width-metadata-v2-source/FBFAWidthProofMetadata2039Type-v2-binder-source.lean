import FBFAWidthProofMetadata2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

example {B : Scope} (proofs : List (WidthBoxProof2039 B)) (aLo aHi : Nat)
    (bCap : Nat → Nat)
    (covered : widthBoxProofMetadata2039 proofs aLo aHi bCap=true)
    (bounds : ∀ {a b r : Nat}, B a b r → literalFiniteWindow0031 a b r →
      aLo≤a ∧ a≤aHi ∧ a≤b ∧ b≤bCap a) : Box193 B :=
  box193_from_widthBoxProofMetadata2039 proofs aLo aHi bCap covered bounds

example (fa : List (WidthBoxProof2039 PostDPFA2039))
    (fb : List (WidthBoxProof2039 PostDPFB2039))
    (ma : widthBoxProofMetadata2039 fa 13 24 (fun _=>64)=true)
    (mb : widthBoxProofMetadata2039 fb 25 47 (fun a=>min 187 (4*a-1))=true) :
    finite1275 :=
  finite1275_from_widthBoxProofMetadata2039 fa fb ma mb

#check @RectangularH3.DotFiniteNarrow2039.WidthBoxProof2039.proof
#check @RectangularH3.DotFiniteNarrow2039.widthBoxProofMetadata_sound2039
#check @RectangularH3.DotFiniteNarrow2039.box193_from_widthBoxProofMetadata2039
#check @RectangularH3.DotFiniteNarrow2039.postFA_box_from_widthBoxProofMetadata2039
#check @RectangularH3.DotFiniteNarrow2039.postFB_box_from_widthBoxProofMetadata2039
#check @RectangularH3.DotFiniteNarrow2039.finite1275_from_widthBoxProofMetadata2039
#print axioms RectangularH3.DotFiniteNarrow2039.widthBoxProofMetadata_sound2039
#print axioms RectangularH3.DotFiniteNarrow2039.box193_from_widthBoxProofMetadata2039
#print axioms RectangularH3.DotFiniteNarrow2039.postFA_box_from_widthBoxProofMetadata2039
#print axioms RectangularH3.DotFiniteNarrow2039.postFB_box_from_widthBoxProofMetadata2039
#print axioms RectangularH3.DotFiniteNarrow2039.finite1275_from_widthBoxProofMetadata2039
