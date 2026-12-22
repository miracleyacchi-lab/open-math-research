import X2CotypeFixedMarkedSource1616
import X2CotypeFullOutOrbit1444

namespace RectangularH3.X2
open Matrix

variable {K B T A D : Type} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype A] [Fintype D]
local notation "F" => (B ⊕ T)

set_option maxHeartbeats 90000 in
/-- The literal head and Out membership of the actual fixed-basis
construction, before encoding in the raw donor slot type. -/
theorem x2_cotype_marked_source_blocks1741
    (s : F → K) (star : T)
    (WB : Matrix B A K) (WP : Matrix A D K)
    (W O : Submodule K (F → K))
    (hs : ∀ i : B,s (.inl i) ≠ s (.inr star))
    (hW : ∀ i,(cotypeBasicLift1444 (T:=T) WB).col i ∈ W)
    (hO : ∀ i, markedPhysicalDiagonal1352 s (s (.inr star))
      ((cotypeBasicLift1444 (T:=T) WB * WP).col i) ∈ O)
    (hw : LinearIndependent K (cotypeBasicLift1444 (T:=T) WB).col)
    (hwp : LinearIndependent K (cotypeBasicLift1444 (T:=T) WB * WP).col)
    (hDis : Disjoint W O)
    {U E : Type} [Fintype U] [Fintype E]
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (hOut : Fintype.card D + Fintype.card U = Module.finrank K O) :
    ∃ (RO : Matrix F U K) (RR : Matrix F E K),
      let Src := (cotypeFullOutSource1444 (cotypeBasicLift1444 (T:=T) WB) WP
        (cotypeBasicCleared1419 (s ∘ Sum.inl) (s (.inr star))) RO RR).submatrix id e
      Src.det ≠ 0 ∧
      (∀ i : A,Src.col (e.symm (.inl i)) ∈ W) ∧
      (∀ i : D ⊕ U,Src.col (e.symm (.inr (.inl i))) ∈ O) := by
  let W₀ : Matrix F A K := cotypeBasicLift1444 (T:=T) WB
  obtain ⟨RO,RR,hDet,hRO,hCleared⟩ :=
    x2_cotype_fixed_marked_source1616 (K:=K) (B:=B) (T:=T) (A:=A) (D:=D)
      s star hs W₀ WP W O hW hO hw hwp hDis e hOut
  let dc : F → K := cotypeBasicCleared1419 (s ∘ Sum.inl) (s (.inr star))
  let Src : Matrix F (A ⊕ (D ⊕ U) ⊕ E) K := cotypeFullOutSource1444 W₀ WP dc RO RR
  have hcol (j : A ⊕ (D ⊕ U) ⊕ E) : (Src.submatrix id e).col (e.symm j) = Src.col j :=
    funext fun i => congrArg (Src i) (e.apply_symm_apply j)
  have hHead (i : A) : Src.col (.inl i) ∈ W := hW i
  have hTail (i : D ⊕ U) : Src.col (.inr (.inl i)) ∈ O := by
    rcases i with i | i
    · exact hCleared i
    · exact hRO i
  exact ⟨RO,RR,hDet,fun i => (hcol (.inl i)).symm ▸ hHead i,
    fun i => (hcol (.inr (.inl i))).symm ▸ hTail i⟩

#print axioms x2_cotype_marked_source_blocks1741
end RectangularH3.X2
