import X2MixedOwnerKernel0338
import X2CotypeActualBanks1949
import X2OrdinaryMixedBlockOpen0258
namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule
variable {G J₀ I J S : Type} [Fintype S] [DecidableEq S]
variable {B Q T A D OC EC C : G → Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (A u)]
variable {b : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "Ω" => CotypeCoord1352 G b m
local notation "UType[" u "," v "]" => ((Fin b ↪ (Fin (m u) ⊕ Fin (m v))) × (Fin (m u) ⊕ Fin (m v)))

/-- Consume exactly the physical block determinant on the same mixed
raw point. The quotient kernel is the actual g-frame range, which is
forced to be the g ambient owner plane. No unrelated complement. -/
theorem x2_mixed_selected_projection0411
    (next out : G → G) (star : ∀u,Option (Q u ⊕ T u))
    (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
    (hc : ∀u,Fintype.card (F u) = m u) (g p u : G)
    (SY : YTopSplit0203 ℂ B Q T g (Fin b) I)
    (SZ : ZTopSplit0203 ℂ B Q T g p J₀ J)
    (pick : S↪B u) (ρ : Fin b ≃ Fin (m g) ⊕ S)
    (t : Ω ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u ⊕ T u) J₀
      (A u) (D u) (OC u) (EC u) (C u) UType[u,next u] UType[u,out u] (Fin (m u))) → ℂ) :
    let x := t ∘ Sum.inl
    let O := fun u => cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) u
    let N := fun u => cotypeUniversalIntersection1352 (O u) (O (next u))
    let D' := fun u => cotypeUniversalIntersection1352 (O u) (O (out u))
    let NB := fun (x : Ω → ℂ) u => (N u).map (eval x)
    let OB := fun (x : Ω → ℂ) u => (D' u).map (eval x)
    let MB := fun (x : Ω → ℂ) u => (O u).map (eval x)
    let Rec := decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    let U := fun u => (cotypeOwnerEval1352 x u).mulVecLin.range
    let orig := x2CotypeMixedNativeOrigin2253 (WC:=C) (J₀:=J₀) star e N D' O
    let Y : Matrix (Fin b) S (MvPolynomial _ ℂ) := fun i l => orig (.y u (.inl (pick l)) i)
    let Ug := (O g).map (rename Sum.inl)
    (∀u,Function.Injective (cotypeOwnerEval1352 x u).mulVec) →
    U g ⊔ U (next g) = ⊤ → U g ⊔ U (out g) = ⊤ →
    ∀ hp : NativePivotGuard0203 Rec g p SY SZ,
    eval t (((Matrix.fromCols Ug Y).submatrix ρ.symm _root_.id).det) ≠ 0 →
    Function.Surjective (Fintype.linearCombination ℂ (fun l : S =>
      ((normalizedPhysicalRow0203 Rec g p SY SZ hp).donor u).y (.inl (pick l)))) := by
  classical
  intro x O N D' NB OB MB Rec U orig Y Ug hi hn ho hp hdet
  obtain ⟨hm,hU,hNext,hOut,_⟩ := x2_cotype_actual_banks1949 x g (next g) (out g) hi hn ho
  have hrN : (NB x g).mulVecLin.range ≤ (MB x g).mulVecLin.range := by
    rw [hNext,hm]
    exact inf_le_left
  have hrO : (OB x g).mulVecLin.range ≤ (MB x g).mulVecLin.range := by
    rw [hOut,hm]
    exact inf_le_left
  let P := actualNormalizedQuot0203 SY (nativeYMarked0203 Rec g) hp.yTop
  have hTopI : Function.Injective (nativeYMarked0203 Rec g) := fun a b h =>
    hp.yTop.injective (congrArg (fun z => (SY z).1) h)
  have hFull : nativeYMarked0203 Rec g = nativeFullY0203 (Rec.donor g) := by
    apply LinearMap.ext
    intro v
    funext r
    simp only [nativeYMarked0203,nativeFullY0203,Fintype.linearCombination_apply,
      Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm]
  let v := fun j => t (.inr ⟨g,j⟩)
  have hR : (nativeYMarked0203 Rec g).range ≤ (MB x g).mulVecLin.range := by
    rw [hFull]
    exact x2_mixed_owner_frame_range0338 v (star g) (e g)
      (NB x g) (OB x g) (MB x g) hrN hrO
  have hRange : (nativeYMarked0203 Rec g).range=(MB x g).mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le hR
    rw [hm,hU,LinearMap.finrank_range_of_inj hTopI,
      Module.finrank_fintype_fun_eq_card,hc g]
  have hKer : P.ker = (MB x g).mulVecLin.range :=
    (actual_normalized_quot_ker0203 _ _ _).trans hRange
  let C : Matrix (Fin b) S ℂ := Matrix.of (fun i l => (Rec.donor u).y (.inl (pick l)) i)
  have hC : Y.map (eval t)=C := by
    ext i l
    change eval t (orig (.y u (.inl (pick l)) i))=_
    exact congrFun (x2_cotype_mixed_native_origin_read2253 star e N D' O t) _
  have hG : Ug.map (eval t)=MB x g := by
    ext i l
    change eval t (rename Sum.inl ((O g) i l))=eval x ((O g) i l)
    rw [eval_rename]
  have hLit : eval t (((Matrix.fromCols Ug Y).submatrix ρ.symm _root_.id).det)=
      ((Matrix.fromCols (MB x g) C).submatrix ρ.symm _root_.id).det := by
    rw [(eval t).map_det]
    congr 1
    have he : (Matrix.fromCols Ug Y).map (eval t)=
        Matrix.fromCols (Ug.map (eval t)) (Y.map (eval t)) := by
      ext i l
      cases l <;> rfl
    change ((Matrix.fromCols Ug Y).map (eval t)).submatrix ρ.symm _root_.id=_
    rw [he,hG,hC]
  rw [hLit] at hdet
  have hOnto := x2_ordinary_block_projection0258 (MB x g) C ρ P
    (actual_normalized_quot_onto0203 _ _ _) hKer hdet
  have hEq : Fintype.linearCombination ℂ (fun l : S =>
      ((normalizedPhysicalRow0203 Rec g p SY SZ hp).donor u).y (.inl (pick l))) =
      P.comp C.mulVecLin := by
    apply LinearMap.ext
    intro w
    change (∑ l : S,w l • P ((Rec.donor u).y (.inl (pick l))))=P (C.mulVecLin w)
    have hLin : C.mulVecLin w = ∑ l : S,w l • (Rec.donor u).y (.inl (pick l)) := by
      funext r
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,C,Matrix.of_apply,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [hLin,map_sum]
    simp only [map_smul]
  rwa [hEq]
#print axioms x2_mixed_selected_projection0411
end RectangularH3.X2
