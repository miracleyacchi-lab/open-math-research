import FinitePostDPOneWidthChunk2039

/-! SOURCE-ONLY proof-level aggregation of exact local Box193 proofs.
    Different widths may use different old/paid/DP functions. No common
    checker parameter is imposed, and no already proved local .all
    equality is evaluated again. Metadata only, exact original guards. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Exact local width theorem. The proof field is the original Box193
    with only the two width equalities added by original AtWidth2039. -/
structure WidthBoxProof2039 (B : Scope) where
  a : Nat
  b : Nat
  proof : Box193 (AtWidth2039 B a b)

/-- Metadata only. Each entry carries actual local Box193 proof.
    Overlap/redundancy harmless. No checker or numerical rank evaluated. -/
def widthBoxProofMetadata2039 {B : Scope} (proofs : List (WidthBoxProof2039 B))
    (aLo aHi : Nat) (bCap : Nat → Nat) : Bool :=
  (closedRange2039 aLo aHi).all fun a =>
    (closedRange2039 a (bCap a)).all fun b =>
      proofs.any fun p => decide (p.a=a ∧ p.b=b)

theorem widthBoxProofMetadata_sound2039 {B : Scope}
    {proofs : List (WidthBoxProof2039 B)}
    {aLo aHi a b : Nat} {bCap : Nat → Nat}
    (covered : widthBoxProofMetadata2039 proofs aLo aHi bCap=true)
    (ha : aLo≤a) (na : a≤aHi) (ab : a≤b) (hb : b≤bCap a) :
    ∃ p ∈ proofs, p.a=a ∧ p.b=b := by
  unfold widthBoxProofMetadata2039 at covered
  have row := List.all_eq_true.mp covered a (mem_closedRange2039.mpr ⟨ha,na⟩)
  have col := List.all_eq_true.mp row b (mem_closedRange2039.mpr ⟨ab,hb⟩)
  obtain ⟨p,mem,eq⟩ := List.any_eq_true.mp col
  exact ⟨p,mem,of_decide_eq_true eq⟩

/-- Original Box193 proof via local width records. The only extra
    hypothesis is a necessary genuine width bound on actual scope and
    literal window. All original seven guard fields passed unchanged. -/
theorem box193_from_widthBoxProofMetadata2039 {B : Scope}
    (proofs : List (WidthBoxProof2039 B)) (aLo aHi : Nat) (bCap : Nat → Nat)
    (covered : widthBoxProofMetadata2039 proofs aLo aHi bCap=true)
    (bounds : ∀ {a b r : Nat}, B a b r → literalFiniteWindow0031 a b r →
      aLo≤a ∧ a≤aHi ∧ a≤b ∧ b≤bCap a) : Box193 B := by
  intro a b r raw w q mixed one either any
  obtain ⟨ha,na,ab,hb⟩ := bounds raw w
  obtain ⟨p,_,ea,eb⟩ := widthBoxProofMetadata_sound2039 covered ha na ab hb
  exact p.proof a b r ⟨raw,ea.symm,eb.symm⟩ w q mixed one either any

theorem postFA_box_from_widthBoxProofMetadata2039
    (proofs : List (WidthBoxProof2039 PostDPFA2039))
    (covered : widthBoxProofMetadata2039 proofs 13 24 (fun _=>64)=true) :
    Box193 PostDPFA2039 := by
  apply box193_from_widthBoxProofMetadata2039 proofs 13 24 (fun _=>64) covered
  intro a b r p w
  obtain ⟨ha,na,hb,_⟩ := fa_width2039 p.1
  exact ⟨ha,na,w.2.1,hb⟩

theorem postFB_box_from_widthBoxProofMetadata2039
    (proofs : List (WidthBoxProof2039 PostDPFB2039))
    (covered : widthBoxProofMetadata2039 proofs 25 47 (fun a=>min 187 (4*a-1))=true) :
    Box193 PostDPFB2039 := by
  apply box193_from_widthBoxProofMetadata2039 proofs 25 47 (fun a=>min 187 (4*a-1)) covered
  intro a b r p w
  obtain ⟨ha,na,ratio,hb,_⟩ := fb_width_postDP2039 p
  exact ⟨ha,na,w.2.1,Nat.le_min.mpr ⟨hb,by omega⟩⟩

/-- Original official finite1275 recovery from independently proved
    local widths. This needs real complete metadata, not a candidate count.
    Does not re-evaluate any local .all or demand identical checkers. -/
theorem finite1275_from_widthBoxProofMetadata2039
    (fa : List (WidthBoxProof2039 PostDPFA2039))
    (fb : List (WidthBoxProof2039 PostDPFB2039))
    (ma : widthBoxProofMetadata2039 fa 13 24 (fun _=>64)=true)
    (mb : widthBoxProofMetadata2039 fb 25 47 (fun a=>min 187 (4*a-1))=true) :
    finite1275 :=
  trimFinite1275_BothDP29.mpr
    ⟨postFA_box_from_widthBoxProofMetadata2039 fa ma,
     postFB_box_from_widthBoxProofMetadata2039 fb mb⟩

#print axioms widthBoxProofMetadata_sound2039
#print axioms box193_from_widthBoxProofMetadata2039
#print axioms postFA_box_from_widthBoxProofMetadata2039
#print axioms postFB_box_from_widthBoxProofMetadata2039
#print axioms finite1275_from_widthBoxProofMetadata2039
end RectangularH3.DotFiniteNarrow2039
