import X2JointFrameAvoidance0245
import X2ExceptionalFrame0134
namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k E H V : Type*} [Field k] [Infinite k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem x2_starless_selected_basic_frame0258
    (Ui : Submodule k H) (P : H→ₗ[k] V) (W BK : Submodule k E)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hDim : finrank k (E ⧸ W)=finrank k (H ⧸ Ui))
    (hK : finrank k V≤finrank k E) (hW : finrank k W≤finrank k V)
    (hBK : finrank k BK=finrank k V) :
    ∃ F : E→ₗ[k] H, Function.Injective F ∧ Function.Surjective (P.comp F) ∧
      (Ui.mkQ.comp F).ker=W ∧ Disjoint (P.comp F).ker W ∧
      Function.Surjective ((P.comp F).comp BK.subtype) := by
  let tests (t : Bool) := if t then BK else W
  have hTest (t : Bool) : finrank k ↥((⊥ : Submodule k E) ⊔ tests t) +
      (finrank k E-finrank k V) ≤ finrank k E := by
    rw [bot_sup_eq]
    cases t
    · change finrank k W + (finrank k E-finrank k V) ≤ _
      omega
    · change finrank k BK + (finrank k E-finrank k V) ≤ _
      omega
  obtain ⟨N,_,hN,hInf⟩ := extend_prescribed_intersections_0245
    (⊥ : Submodule k E) tests (finrank k E-finrank k V) hTest
  have hNW : Disjoint N W := disjoint_iff.mpr ((hInf false).trans (bot_inf_eq _))
  have hNB : Disjoint N BK := disjoint_iff.mpr ((hInf true).trans (bot_inf_eq _))
  have hNV : finrank k (E ⧸ N)=finrank k V := by
    have h := N.finrank_quotient_add_finrank
    simp only [finrank_bot,zero_add] at hN
    omega
  let e := LinearEquiv.ofFinrankEq (E ⧸ N) V hNV
  let Y := e.toLinearMap.comp N.mkQ
  have hY : Function.Surjective Y := e.surjective.comp N.mkQ_surjective
  have hKY : Y.ker=N := by
    ext x
    change e (N.mkQ x)=0 ↔ x∈N
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero N
  have hYI (Z : Submodule k E) (hZ : Disjoint N Z) : Function.Injective (Y.comp Z.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxy : (x:E)∈Y.ker := hx
    exact Subtype.ext (Submodule.disjoint_def.mp hZ _ (hKY ▸ hxy) x.2)
  obtain ⟨l,hl⟩ := (P.comp Ui.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hP)
  let lift : W→ₗ[k] Ui := l.comp (Y.comp W.subtype)
  have hLift : (P.comp Ui.subtype).comp lift=Y.comp W.subtype := by
    ext x
    exact LinearMap.congr_fun hl (Y (x:E))
  obtain ⟨F,hFI,hFY,_,hFInt,_⟩ := exceptional_donor_frame_0134 Ui P Y W ⊥ lift
    hP hLift (hYI W hNW) hDim bot_le
  have hNext : (Ui.mkQ.comp F).ker=W := by
    ext x
    change (Submodule.Quotient.mk (F x) : H ⧸ Ui)=0 ↔ x∈W
    rw [Submodule.Quotient.mk_eq_zero Ui]
    constructor
    · intro hx
      have hx' : F x∈Ui⊓F.range := ⟨hx,⟨x,rfl⟩⟩
      rw [hFInt] at hx'
      obtain ⟨y,hy,hxy⟩ := hx'
      exact hFI hxy ▸ hy
    · intro hx
      have hx' : F x∈W.map F := ⟨x,hx,rfl⟩
      rw [← hFInt] at hx'
      exact hx'.1
  refine ⟨F,hFI,by rw [hFY]; exact hY,hNext,?_,?_⟩
  · rw [hFY,hKY]; exact hNW
  · rw [hFY]
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [LinearMap.finrank_range_of_inj (hYI BK hNB),finrank_top,hBK]
#print axioms x2_starless_selected_basic_frame0258
end RectangularH3.X2
