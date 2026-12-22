import X2CotypeMarkedSourceBlocks1741
import X2CotypeLiteralSourceSlots1741

namespace RectangularH3.X2
open Matrix

variable {K B T J A D H VN VO VV : Type} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype A] [Fintype D]
local notation "F" => (B ⊕ T)

/-- Construct the literal source slot assignment before any ambient
target interpolation. Both incoming and Out columns are certified
against that very assignment, while physical mark coordinates survive. -/
theorem x2_cotype_fixed_source_slots1702
    (s d : F → K) (z : F → J → K) (anchor : K) (star : T)
    (WB : Matrix B A K) (WP : Matrix A D K) (WC : Matrix A H K)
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
    ∃ (t : CotypeOwnerSlot1444 B T J A D U E H VN VO VV → K),
      (cotypeOwnerSource1444 t star e).det ≠ 0 ∧
      (∀ i : A,(cotypeOwnerSource1444 t star e).col (e.symm (.inl i)) ∈ W) ∧
      (∀ i : D ⊕ U,(cotypeOwnerSource1444 t star e).col (e.symm (.inr (.inl i))) ∈ O) ∧
      (∀ i,t (.slope i)=s i) ∧ (∀ i,t (.speed i)=d i) ∧ (∀ i j,t (.third i j)=z i j) ∧
      (∀ i j,t (.w i j)=WB i j) ∧ (∀ i j,t (.wp i j)=WP i j) ∧
      (∀ i j,t (.wc i j)=WC i j) ∧ t .anchor = anchor := by
  obtain ⟨RO,RR,hS,hHead,hTail⟩ :=
    x2_cotype_marked_source_blocks1741 s star WB WP W O hs hW hO hw hwp hDis e hOut
  let t : CotypeOwnerSlot1444 B T J A D U E H VN VO VV → K :=
    x2CotypeLiteralSourceSlots1741 s d z anchor WB WP WC RO RR
  have he := x2_cotype_literal_source_slots1741 (VN:=VN) (VO:=VO) (VV:=VV)
    s d z anchor WB WP WC RO RR star e
  refine ⟨t,?_,?_,?_,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  · simpa only [t,he] using hS
  · simpa only [t,he] using hHead
  · simpa only [t,he] using hTail

#print axioms x2_cotype_fixed_source_slots1702
end RectangularH3.X2
