import X2MixedSource77AugRead0450
import X2MixedSource77Dims0450
namespace RectangularH3.X2
open Matrix LinearMap Module Submodule
variable {K B T Z A D U E H V₁ V₂ V₃ : Type*} [Field K]
 [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
 [Fintype D] [Fintype U]
local notation "F" => (B⊕T)
local notation "Slot" => CotypeOwnerSlot1444 B T Z A D U E H V₁ V₂ V₃

/-- The precise polynomial augmentation rank tests are equivalent to
the original source-incidence requirements (77) on the nonzero source
and slope chart. In particular the D-star intersection is exactly the
marked shifted part, rather than a larger accidental intersection. -/
theorem x2_mixed_source_77_rank_iff0450 (t : Slot→K) (star : Option T)
    (e : F≃A⊕(D⊕U)⊕E)
    (hS : (x2MixedOwnerSource0338 t star e).det≠0)
    (hZero : ∀b,t (.slope (.inl b))≠t .anchor)
    (hStar : ∀b,t (.slope (.inl b))≠star.elim (t .anchor) (fun z=>t (.slope (.inr z)))) :
    let S := x2MixedOwnerSource0338 t star e
    let L := cotypeBasicLift1444 (T:=T) (fun b j=>t (.w b j))
    let WP : Matrix A D K := fun a d=>t (.wp a d)
    let W := span K (Set.range L.col)
    let Wp := span K (Set.range (L*WP).col)
    let O := span K (Set.range fun j : D⊕U=>S.col (e.symm (.inr (.inl j))))
    let c := star.elim (t .anchor) (fun z=>t (.slope (.inr z)))
    let D0 := markedPhysicalDiagonal1352 (fun l=>t (.slope l)) (t .anchor)
    let P := markedPhysicalDiagonal1352 (fun l=>t (.slope l)) c
    (Fintype.card A+Fintype.card (D⊕U)≤(x2MixedSource77Aug0450 t star e (t .anchor)).rank ∧
      Fintype.card A+Fintype.card U≤(x2MixedSource77Aug0450 t star e c).rank) ↔
      Disjoint O (W.map D0) ∧ O⊓W.map P=Wp.map P := by
  classical
  intro S L WP W Wp O c D0 P
  obtain ⟨_,hdW,hdO,hWp,hPO,hdP⟩ := x2_mixed_source_77_dims0450 t star e hS hStar
  have hI0 := (marked_physical_diagonal_read1352 (fun l=>t (.slope l)) (t .anchor) hZero).1
  have hIs := (marked_physical_diagonal_read1352 (fun l=>t (.slope l)) c hStar).1
  have hd0 : finrank K (W.map D0)=Fintype.card A :=
    (Submodule.equivMapOfInjective D0 hI0 W).finrank_eq.symm.trans hdW
  have hds : finrank K (W.map P)=Fintype.card A :=
    (Submodule.equivMapOfInjective P hIs W).finrank_eq.symm.trans hdW
  have hM0 := x2_mixed_source_77_aug_rank0450 t star e (t .anchor) hZero
  have hMs := x2_mixed_source_77_aug_rank0450 t star e c hStar
  change (x2MixedSource77Aug0450 t star e (t .anchor)).rank=finrank K (O⊔W.map D0 : Submodule K (F→K)) at hM0
  change (x2MixedSource77Aug0450 t star e c).rank=finrank K (O⊔W.map P : Submodule K (F→K)) at hMs
  rw [hM0,hMs]
  have h0 := Submodule.finrank_sup_add_finrank_inf_eq O (W.map D0)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq O (W.map P)
  rw [hdO,hd0] at h0
  rw [hdO,hds,Fintype.card_sum] at hs
  have hLow : Wp.map P≤O⊓W.map P := le_inf hPO (Submodule.map_mono hWp)
  constructor
  · rintro ⟨h0',hs'⟩
    have hz : finrank K (O⊓W.map D0 : Submodule K (F→K))=0 := by omega
    have hInf : O⊓W.map D0=⊥ := Submodule.finrank_eq_zero.mp hz
    refine ⟨disjoint_iff.mpr hInf,?_⟩
    symm
    apply Submodule.eq_of_le_of_finrank_le hLow
    rw [hdP]
    omega
  · rintro ⟨h0',hs'⟩
    rw [h0'.eq_bot,finrank_bot,add_zero] at h0
    rw [hs',hdP] at hs
    exact ⟨by omega,by omega⟩
#print axioms x2_mixed_source_77_rank_iff0450
end RectangularH3.X2
