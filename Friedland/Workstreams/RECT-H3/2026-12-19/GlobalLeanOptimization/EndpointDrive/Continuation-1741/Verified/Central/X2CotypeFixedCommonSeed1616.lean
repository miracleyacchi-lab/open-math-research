import X2CotypeFixedPhysicalOwner1616
import X2CotypeFixedMarkCoordinates1741
import X2CotypeNativeGuard1444
import X2NativePolyReceiver0245

namespace RectangularH3.X2
open Matrix MvPolynomial
open scoped BigOperators

variable {K G N J₀ I J Ω : Type} [Field K] [Fintype N] [DecidableEq N]
variable {B Q T W WP WC V₁ V₂ V₃ V OC EC : G → Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)]
variable [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
variable [∀u,Fintype (V₁ u)] [∀u,Fintype (V₂ u)] [∀u,Fintype (V₃ u)]
variable [∀u,DecidableEq (V₁ u)] [∀u,DecidableEq (V₂ u)] [∀u,DecidableEq (V₃ u)]

local notation "F" => Site0203 B Q T
local notation "CNext" => (fun u => ((N ↪ (V₃ u ⊕ V₁ u)) × (V₃ u ⊕ V₁ u)))
local notation "COut" => (fun u => ((N ↪ (V₃ u ⊕ V₂ u)) × (V₃ u ⊕ V₂ u)))

set_option maxHeartbeats 90000 in
/-- Assemble the original physical seed on one raw point. Adjacent ambient
banks are evaluated at the same actual ambient x for every owner. The
only newly constructed entries are source completions and target
coordinates. The marked record, slopes/speeds and third factors are not
replaced with free witnesses. -/
theorem x2_cotype_fixed_common_seed1616
    (Own : ∀u, Matrix N (V₃ u) (MvPolynomial Ω K))
    (Next : ∀u, Matrix N (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u, Matrix N (V₂ u) (MvPolynomial Ω K))
    (Pnext : (Ω → K) → ∀u,(N → K) →ₗ[K] (V u → K))
    (x : Ω → K)
    (A : X2RawReceiver0134 K G N J₀ B Q T W WP WC)
    (star : ∀u, Q u ⊕ T u)
    (Wspace Ospace : ∀u, Submodule K (F u → K))
    (g p : G) (SY : YTopSplit0203 K B Q T g N I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (hp : NativePivotGuard0203 A g p SY SZ)
    (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (hOut : ∀u,Fintype.card (WP u) + Fintype.card (OC u) = Module.finrank K (Ospace u))
    (hs : ∀u (i : B u), (A.donor u).slope (.inl i) ≠ (A.donor u).slope (.inr (star u))) :
    let WB : ∀u, Matrix (B u) (W u) K := fun u i j => A.w u j i
    let Y : ∀u, Matrix N (F u) K := fun u i j => (A.donor u).y j i
    let U₀ := fun u => LinearMap.range ((Own u).map (eval x)).mulVecLin
    let UN := fun u => LinearMap.range ((Next u).map (eval x)).mulVecLin
    let UO := fun u => LinearMap.range ((Out u).map (eval x)).mulVecLin
    (∀u,(Pnext x u).ker = UN u) →
    (∀u,Wspace u = (Submodule.span K (Set.range (A.w u))).map (nativeBasicLift0203 (E:=Q u ⊕ T u))) →
    (∀u,U₀ u ⊔ UN u = ⊤) →
    (∀u,U₀ u ⊔ UO u = ⊤) →
    (∀u,LinearMap.range (Y u).mulVecLin ≤ U₀ u) →
    (∀u,((UN u).mkQ.comp (Y u).mulVecLin).ker = Wspace u) →
    (∀u,((UO u).mkQ.comp (Y u).mulVecLin).ker = Ospace u) →
    (∀u i,(cotypeBasicLift1444 (T:=Q u ⊕ T u) (WB u)).col i ∈ Wspace u) →
    (∀u i, markedPhysicalDiagonal1352 (A.donor u).slope ((A.donor u).slope (.inr (star u)))
      (nativeBasicLift0203 (E:=Q u ⊕ T u) (A.wp u i)) ∈ Ospace u) →
    (∀u,LinearIndependent K (cotypeBasicLift1444 (T:=Q u ⊕ T u) (WB u)).col) →
    (∀u,LinearIndependent K (fun i => nativeBasicLift0203 (E:=Q u ⊕ T u) (A.wp u i))) →
    (∀u,Disjoint (Wspace u) (Ospace u)) →
    (∀u j,A.wp u j ∈ Submodule.span K (Set.range (A.w u))) →
    (∀u j,A.wc u j ∈ Submodule.span K (Set.range (A.w u))) →
    let Raw := Ω ⊕ (Σ u, CotypeOwnerSlot1444 (B u) (Q u ⊕ T u) J₀ (W u) (WP u) (OC u) (EC u)
        (WC u) (CNext u) (COut u) (V₃ u))
    let Nxt := fun (x' : Ω → K) u => (cotypeUniversalIntersection1352 (Own u) (Next u)).map (eval x')
    let O := fun (x' : Ω → K) u => (cotypeUniversalIntersection1352 (Own u) (Out u)).map (eval x')
    let M := fun (x' : Ω → K) u => (Own u).map (eval x')
    ∃ t : Raw → K, t ∘ Sum.inl = x ∧
      x2CotypeNativeChart1444 star e Nxt O M t = encodeNative0245 A ∧
      cotypeNativeGuard1444 star e Nxt O M g p SY SZ Pnext t := by
  intro WB Y U₀ UN UO hP hSpan hpN hpO hR hKW hKO hW hO hw hwp hDis hWPmem hWCmem
  have hc (u : G) := x2_cotype_fixed_mark_coordinates1741 (T:=Q u ⊕ T u)
    (A.w u) (A.wp u) (A.wc u) (hWPmem u) (hWCmem u)
  choose W₁ W₂ hWP hWC hW₁ using hc
  have hLI (u : G) : LinearIndependent K (cotypeBasicLift1444 (T:=Q u ⊕ T u) (WB u) * W₁ u).col := by
    have he : (cotypeBasicLift1444 (T:=Q u ⊕ T u) (WB u) * W₁ u).col =
        (fun i => nativeBasicLift0203 (E:=Q u ⊕ T u) (A.wp u i)) := funext (hW₁ u)
    rw [he]
    exact hwp u
  have hk : NativeKernelCondition0203 A (Pnext x) := by
    intro u
    change ((Pnext x u).comp (Y u).mulVecLin).ker = _
    rw [← hSpan u, ← hKW u]
    ext v
    change (Y u).mulVecLin v ∈ (Pnext x u).ker ↔
      (UN u).mkQ ((Y u).mulVecLin v) = 0
    rw [hP u]
    exact (Submodule.Quotient.mk_eq_zero (UN u)).symm
  have hseed (u : G) := x2_cotype_fixed_physical_owner1616 (Own u) (Next u) (Out u) x (Y u)
    (A.donor u).slope (A.donor u).speed (A.donor u).z (A.anchor u) (star u)
    (WB u) (W₁ u) (W₂ u) (Wspace u) (Ospace u) (hs u) (hW u) (fun i => by rw [hW₁]; exact hO u i)
    (hw u) (hLI u) (hDis u) (e u) (hOut u) (hpN u) (hpO u) (hR u) (hKW u) (hKO u)
  choose t hd ht hsl hsp hz hwa hwp' hwc' ha using hseed
  intro Raw Nxt O M
  let t' : Raw → K := Sum.elim x (fun q => t q.1 q.2)
  have hA :
      x2CotypeNativeChart1444 star e
        (fun x' u => (cotypeUniversalIntersection1352 (Own u) (Next u)).map (eval x'))
        (fun x' u => (cotypeUniversalIntersection1352 (Own u) (Out u)).map (eval x'))
        (fun x' u => (Own u).map (eval x')) t' = encodeNative0245 A := by
    funext i
    cases i with
    | slope u i => exact hsl u i
    | speed u i => exact hsp u i
    | y u j i => exact congrFun (congrFun (ht u) i) j
    | z u j i => exact hz u j i
    | w u j i => exact hwa u i j
    | wp u j i =>
      change (∑ l : W u, t u (.w i l) * t u (.wp l j)) = A.wp u j i
      rw [hWP]
      exact Finset.sum_congr rfl (fun l _ => by rw [hwa,hwp'])
    | wc u j i =>
      change (∑ l : W u, t u (.w i l) * t u (.wc l j)) = A.wc u j i
      rw [hWC]
      exact Finset.sum_congr rfl (fun l _ => by rw [hwa,hwc'])
    | anchor u => exact ha u
  refine ⟨t',rfl,hA,⟨fun u i => ?_,hd,?_⟩⟩
  · change t u (.slope _) ≠ t u (.slope _)
    rw [hsl,hsl]
    exact hs u i
  · rw [hA,decode_encode_native0245]
    exact ⟨hp,hk⟩

#print axioms x2_cotype_fixed_common_seed1616
end RectangularH3.X2
