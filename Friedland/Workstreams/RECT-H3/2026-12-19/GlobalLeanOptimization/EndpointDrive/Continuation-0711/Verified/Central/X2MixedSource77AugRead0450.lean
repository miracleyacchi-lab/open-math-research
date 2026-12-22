import X2MixedOwnerSourcePoly0338
import X2CotypeRawOpen1352
import X2MarkedDiagonal1352
namespace RectangularH3.X2
open Matrix MvPolynomial Module Submodule RectangularH3.Contact
variable {K σ B T Z A D U E H V₁ V₂ V₃ : Type*} [Field K]
 [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
 [Fintype D] [Fintype U] [Fintype E]
local notation "F" => (B⊕T)
local notation "Slot" => CotypeOwnerSlot1444 B T Z A D U E H V₁ V₂ V₃
local notation "R" => MvPolynomial σ K

/-- Augment the actual outgoing source columns by the fraction-free
D0 or D_star transform of the *same* W bank. These are the precise
polynomial rank tests for original (77). -/
noncomputable def x2MixedSource77AugPoly0450 (v : Slot→R) (star : Option T)
    (e : F≃A⊕(D⊕U)⊕E) (c : R) : Matrix F ((D⊕U)⊕A) R :=
  let S := x2MixedOwnerSourcePoly0338 v star e
  let O := S.submatrix _root_.id (fun j=>e.symm (.inr (.inl j)))
  let W : Matrix F A R := Matrix.of (fun i j=>Sum.elim (fun b=>v (.w b j)) (fun _=>0) i)
  Matrix.fromCols O (Matrix.diagonal (cotypeBasicCleared1419 (fun b=>v (.slope (.inl b))) c) * W)

def x2MixedSource77Aug0450 (v : Slot→K) (star : Option T)
    (e : F≃A⊕(D⊕U)⊕E) (c : K) : Matrix F ((D⊕U)⊕A) K :=
  let S := x2MixedOwnerSource0338 v star e
  let O := S.submatrix _root_.id (fun j=>e.symm (.inr (.inl j)))
  let W := cotypeBasicLift1444 (fun b j=>v (.w b j))
  Matrix.fromCols O (Matrix.diagonal (cotypeBasicCleared1419 (fun b=>v (.slope (.inl b))) c) * W)

omit [Fintype D] [Fintype U] [Fintype E] in
theorem x2_mixed_source_77_aug_poly_read0450 (v : Slot→R) (star : Option T)
    (e : F≃A⊕(D⊕U)⊕E) (c : R) (t : σ→K) :
    (x2MixedSource77AugPoly0450 v star e c).map (eval t)=
      x2MixedSource77Aug0450 (eval t∘v) star e (eval t c) := by
  unfold x2MixedSource77AugPoly0450 x2MixedSource77Aug0450
  dsimp only
  rw [Matrix.fromCols_map]
  congr 1
  · change ((x2MixedOwnerSourcePoly0338 v star e).map (eval t)).submatrix _root_.id _=_
    rw [x2_mixed_owner_source_poly_read0338]
  · rw [Matrix.map_mul]
    congr 1
    · rw [Matrix.diagonal_map (map_zero (eval t))]
      exact congrArg Matrix.diagonal (funext (x2_cotype_basic_cleared_eval1444
        (fun b=>v (.slope (.inl b))) c t))
    · ext i j
      cases i
      · rfl
      · exact map_zero (eval t)

/- The source augmentation really measures span(O + D W), not an
arbitrary selected minor or a new outgoing source. -/
omit [Fintype E] in
theorem x2_mixed_source_77_aug_rank0450 (v : Slot→K) (star : Option T)
    (e : F≃A⊕(D⊕U)⊕E) (c : K) (hc : ∀ b,v (.slope (.inl b))≠c) :
    let S := x2MixedOwnerSource0338 v star e
    let O := span K (Set.range fun j : D⊕U => S.col (e.symm (.inr (.inl j))))
    let W := span K (Set.range (cotypeBasicLift1444 (T:=T) (fun b j=>v (.w b j))).col)
    let P := markedPhysicalDiagonal1352 (fun i=>v (.slope i)) c
    (x2MixedSource77Aug0450 v star e c).rank=finrank K (O⊔W.map P : Submodule K (F→K)) := by
  classical
  intro S O W P
  let L := cotypeBasicLift1444 (T:=T) (fun b j=>v (.w b j))
  let Δ := cotypeBasicDelta1419 (fun b=>v (.slope (.inl b))) c
  obtain ⟨hΔ,hRead⟩ := x2_cotype_basic_cleared_exact1419 (T:=T)
    (fun b=>v (.slope (.inl b))) c hc
  have hDiag (j : A) : (Matrix.diagonal (cotypeBasicCleared1419
        (fun b=>v (.slope (.inl b))) c) * L).col j = Δ • P (L.col j) := by
    funext i
    change (Matrix.diagonal (cotypeBasicCleared1419 (fun b=>v (.slope (.inl b))) c) * L : Matrix F A K) i j = _
    rw [Matrix.diagonal_mul,hRead i]
    cases i with
    | inl i =>
      change (Δ*(v (.slope (.inl i))-c)⁻¹)*L (.inl i) j =
        Δ*((v (.slope (.inl i))-c)⁻¹*L (.inl i) j)
      rw [mul_assoc]
    | inr i =>
      change (Δ*1)*L (.inr i) j=Δ*(1*L (.inr i) j)
      rw [mul_assoc]
  rw [Matrix.rank_eq_finrank_span_cols]
  apply congrArg (fun V : Submodule K (F→K)=>finrank K V)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | inl j => exact (show O ≤ O⊔W.map P from le_sup_left) (Submodule.subset_span ⟨j,rfl⟩)
    | inr j =>
      change (Matrix.diagonal _ * L).col j ∈ O⊔W.map P
      rw [hDiag]
      exact (show W.map P ≤ O⊔W.map P from le_sup_right) ((W.map P).smul_mem _ ⟨_,Submodule.subset_span ⟨j,rfl⟩,rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨.inl j,rfl⟩
    · rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      have h : (x2MixedSource77Aug0450 v star e c).col (.inr j) ∈
          span K (Set.range (x2MixedSource77Aug0450 v star e c).col) := Submodule.subset_span ⟨_,rfl⟩
      change (Matrix.diagonal _*L).col j ∈ _ at h
      rw [hDiag] at h
      have hh := (span K (Set.range (x2MixedSource77Aug0450 v star e c).col)).smul_mem Δ⁻¹ h
      rwa [smul_smul,inv_mul_cancel₀ hΔ,one_smul] at hh
#print axioms x2_mixed_source_77_aug_poly_read0450
#print axioms x2_mixed_source_77_aug_rank0450
end RectangularH3.X2
