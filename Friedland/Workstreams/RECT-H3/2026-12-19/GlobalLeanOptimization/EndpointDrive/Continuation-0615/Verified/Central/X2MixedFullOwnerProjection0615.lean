import X2MixedOwnerKernel0338
import X2CotypeActualBanks1949
import X2ActualNormalizedReceiver0203
namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule
variable {G J₀ I J : Type}
variable {B Q T A D OC EC C : G → Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (A u)]
variable {b : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "Ω" => CotypeCoord1352 G b m
local notation "UType[" u "," v "]" => ((Fin b ↪ (Fin (m u) ⊕ Fin (m v))) × (Fin (m u) ⊕ Fin (m v)))


/-- All full owner frames on this very actual mixed raw are the actual
ambient owner banks. Hence every owner other than g projects onto the
receiver quotient, including primary i when its BASIC image is not
onto. No ordinary/basic determinant or arbitrary extra image required. -/
theorem x2_mixed_full_owner_projection0615
    (next out : G → G) (star : ∀u,Option (Q u ⊕ T u))
    (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
    (hc : ∀u,Fintype.card (F u) = m u) (g p : G)
    (SY : YTopSplit0203 ℂ B Q T g (Fin b) I)
    (SZ : ZTopSplit0203 ℂ B Q T g p J₀ J)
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
    (∀u,Function.Injective (cotypeOwnerEval1352 x u).mulVec) →
    (∀u,U u ⊔ U (next u)=⊤) →
    (∀u,U u ⊔ U (out u)=⊤) →
    (∀u,Function.Injective (nativeFullY0203 (Rec.donor u))) →
    (∀u,u≠g→U u ⊔ U g=⊤) →
    ∀ hp : NativePivotGuard0203 Rec g p SY SZ,
      ∀u,u≠g→ Function.Surjective ((actualNormalizedQuot0203 SY
        (nativeYMarked0203 Rec g) hp.yTop).comp (nativeFullY0203 (Rec.donor u))) := by
  classical
  intro x O N D' NB OB MB Rec U hi hn ho hy hpairs hp
  have hRange (u : G) : (nativeFullY0203 (Rec.donor u)).range=U u := by
    obtain ⟨hm,hU,hNext,hOut,_⟩ := x2_cotype_actual_banks1949 x u (next u) (out u) hi (hn u) (ho u)
    have hrN : (NB x u).mulVecLin.range ≤ (MB x u).mulVecLin.range := by
      rw [hNext,hm]
      exact inf_le_left
    have hrO : (OB x u).mulVecLin.range ≤ (MB x u).mulVecLin.range := by
      rw [hOut,hm]
      exact inf_le_left
    let v := fun j => t (.inr ⟨u,j⟩)
    have hR : (nativeFullY0203 (Rec.donor u)).range ≤ (MB x u).mulVecLin.range :=
      x2_mixed_owner_frame_range0338 v (star u) (e u) (NB x u) (OB x u) (MB x u) hrN hrO
    rw [hm] at hR
    apply Submodule.eq_of_le_of_finrank_le hR
    rw [hU,LinearMap.finrank_range_of_inj (hy u),Module.finrank_fintype_fun_eq_card,hc u]
  let P := actualNormalizedQuot0203 SY (nativeYMarked0203 Rec g) hp.yTop
  have hFull : nativeYMarked0203 Rec g = nativeFullY0203 (Rec.donor g) := by
    apply LinearMap.ext
    intro v
    funext r
    simp only [nativeYMarked0203,nativeFullY0203,Fintype.linearCombination_apply,
      Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm]
  have hKer : P.ker=U g := by
    change (actualNormalizedQuot0203 SY (nativeYMarked0203 Rec g) hp.yTop).ker=U g
    rw [actual_normalized_quot_ker0203,hFull,hRange]
  intro u hu z
  obtain ⟨w,hw⟩ := actual_normalized_quot_onto0203 SY (nativeYMarked0203 Rec g) hp.yTop z
  have hMem : w ∈ U u ⊔ U g := by rw [hpairs u hu]; exact Submodule.mem_top
  obtain ⟨v,hv,r,hr,hvr⟩ := Submodule.mem_sup.mp hMem
  rw [←hRange u] at hv
  obtain ⟨f,hf⟩ := hv
  have hr0 : P r=0 := by
    rw [←hKer] at hr
    exact hr
  refine ⟨f,?_⟩
  change P (nativeFullY0203 (Rec.donor u) f)=z
  rw [hf,←hw,←hvr,map_add,hr0,add_zero]
#print axioms x2_mixed_full_owner_projection0615
end RectangularH3.X2
