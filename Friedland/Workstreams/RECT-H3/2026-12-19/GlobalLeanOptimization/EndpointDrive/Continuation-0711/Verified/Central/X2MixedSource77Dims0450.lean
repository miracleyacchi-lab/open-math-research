import X2MixedNativeOrbit0338
import X2MarkedDiagonal1352
namespace RectangularH3.X2
open Matrix LinearMap Module Submodule
variable {K B T Z A D U E H V₁ V₂ V₃ : Type*} [Field K]
 [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
 [Fintype D] [Fintype U]
local notation "F" => (B⊕T)
local notation "Slot" => CotypeOwnerSlot1444 B T Z A D U E H V₁ V₂ V₃

/-- All dimensions of original W, Out, and the marked shifted wave
are read from the actual source cofactor. No new choice of plane
or diagonal occurs. -/
theorem x2_mixed_source_77_dims0450 (t : Slot→K) (star : Option T)
    (e : F≃A⊕(D⊕U)⊕E)
    (hS : (x2MixedOwnerSource0338 t star e).det≠0)
    (hSlope : ∀b,t (.slope (.inl b))≠star.elim (t .anchor) (fun z=>t (.slope (.inr z)))) :
    let S := x2MixedOwnerSource0338 t star e
    let L := cotypeBasicLift1444 (T:=T) (fun b j=>t (.w b j))
    let WP : Matrix A D K := fun a d=>t (.wp a d)
    let W := span K (Set.range L.col)
    let Wp := span K (Set.range (L*WP).col)
    let O := span K (Set.range fun j : D⊕U=>S.col (e.symm (.inr (.inl j))))
    let c := star.elim (t .anchor) (fun z=>t (.slope (.inr z)))
    let P := markedPhysicalDiagonal1352 (fun l=>t (.slope l)) c
    LinearIndependent K L.col ∧ finrank K W=Fintype.card A ∧
    finrank K O=Fintype.card (D⊕U) ∧ Wp≤W ∧
    Wp.map P ≤ O ∧ finrank K (Wp.map P)=Fintype.card D := by
  classical
  intro S L WP W Wp O c P
  have hLin : LinearIndependent K S.col :=
    Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS)))
  have hW (j : A) : S.col (e.symm (.inl j))=L.col j := by
    funext i
    change (cotypeFullOutSource1444 _ _ _ _ _) i (e (e.symm (.inl j)))=_
    rw [e.apply_symm_apply]
    rfl
  have hw : LinearIndependent K L.col := by
    have hh := hLin.comp (fun j : A=>e.symm (.inl j)) (e.symm.injective.comp Sum.inl_injective)
    have he : S.col ∘ (fun j : A=>e.symm (.inl j)) = L.col := funext hW
    rwa [he] at hh
  have hO := hLin.comp (fun j : D⊕U=>e.symm (.inr (.inl j)))
    (e.symm.injective.comp (Sum.inr_injective.comp Sum.inl_injective))
  have hWp : Wp≤W := by
    change span K (Set.range (L*WP).col) ≤ span K (Set.range L.col)
    rw [←Matrix.range_mulVecLin,←Matrix.range_mulVecLin]
    rintro _ ⟨x,rfl⟩
    refine ⟨WP.mulVec x,?_⟩
    change L.mulVec (WP.mulVec x)=(L*WP).mulVec x
    rw [Matrix.mulVec_mulVec]
  let Δ := cotypeBasicDelta1419 (fun b=>t (.slope (.inl b))) c
  obtain ⟨hΔ,hDiag⟩ := x2_cotype_basic_cleared_exact1419 (T:=T)
    (fun b=>t (.slope (.inl b))) c hSlope
  have hMarked (d : D) : S.col (e.symm (.inr (.inl (.inl d))))=Δ • P ((L*WP).col d) := by
    funext i
    change (cotypeFullOutSource1444 L WP _ _ _) i (e (e.symm (.inr (.inl (.inl d)))))=_
    rw [e.apply_symm_apply]
    change (Matrix.diagonal (cotypeBasicCleared1419 (fun b=>t (.slope (.inl b))) c) * (L*WP) : Matrix F D K) i d = _
    rw [Matrix.diagonal_mul,hDiag i]
    cases i with
    | inl i =>
      change (Δ*(t (.slope (.inl i))-c)⁻¹)*(L*WP) (.inl i) d =
        Δ*((t (.slope (.inl i))-c)⁻¹*(L*WP) (.inl i) d)
      rw [mul_assoc]
    | inr i =>
      change (Δ*1)*(L*WP) (.inr i) d=Δ*(1*(L*WP) (.inr i) d)
      rw [mul_assoc]
  let C := span K (Set.range fun d : D=>S.col (e.symm (.inr (.inl (.inl d)))))
  have hC : C=Wp.map P := by
    rw [show Wp.map P = span K (P '' Set.range (L*WP).col) from Submodule.map_span _ _]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨d,rfl⟩
      change S.col (e.symm (.inr (.inl (.inl d)))) ∈ _
      rw [hMarked]
      exact (span K (P '' Set.range (L*WP).col)).smul_mem _ (Submodule.subset_span ⟨_,⟨d,rfl⟩,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨d,rfl⟩,rfl⟩
      have hd : Δ • P ((L*WP).col d) ∈ C := hMarked d ▸ (Submodule.subset_span ⟨d,rfl⟩)
      have hh := C.smul_mem Δ⁻¹ hd
      rwa [smul_smul,inv_mul_cancel₀ hΔ,one_smul] at hh
  have hCd : finrank K C=Fintype.card D :=
    finrank_span_eq_card (hLin.comp (fun d : D=>e.symm (.inr (.inl (.inl d))))
      (e.symm.injective.comp (Sum.inr_injective.comp (Sum.inl_injective.comp Sum.inl_injective))))
  have hCO : C≤O := Submodule.span_le.mpr (by rintro _ ⟨d,rfl⟩;exact Submodule.subset_span ⟨.inl d,rfl⟩)
  refine ⟨hw,finrank_span_eq_card hw,finrank_span_eq_card hO,hWp,?_,?_⟩
  · rw [←hC]; exact hCO
  · rw [←hC];exact hCd
#print axioms x2_mixed_source_77_dims0450
end RectangularH3.X2
