import X2FixedPairFrame1328
import X2CommonOutgoing77_0330

namespace RectangularH3.X2
open Submodule Module LinearMap
variable {K E H : Type*} [Field K] [Infinite K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup H] [Module K H]

omit [Infinite K] [FiniteDimensional K E] in
private theorem ownerKernelMap1328
    (Ui N : Submodule K H) (F : E ≃ₗ[K] Ui) :
    let J := Ui.subtype.comp F.toLinearMap
    (N.mkQ.comp J).ker.map J = Ui ⊓ N := by
  intro J
  ext h
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(F x).2,?_⟩
    rw [← N.ker_mkQ]
    exact hx
  · intro hh
    obtain ⟨x,hx⟩ := F.surjective ⟨h,hh.1⟩
    have he : J x = h := congrArg Subtype.val hx
    refine ⟨x,?_,he⟩
    change N.mkQ (J x) = 0
    rw [he]
    change h ∈ N.mkQ.ker
    rw [N.ker_mkQ]
    exact hh.2

/-- The exact W, D₀W, D*W and D*W′ incidences of (77) on the already
chosen physical owner, next owner and outgoing owner. Only the ordered
basis of Ui changes. In particular the next and outgoing planes are
not replaced by new existentially chosen planes. -/
theorem x2_original_fixed_owner_77_1328
    (Ui Next Out : Submodule K H) (F₀ : E ≃ₗ[K] Ui)
    (W W₀ Wstar S : Submodule K E)
    (hS : S ≤ Wstar) (hW : Disjoint S W) (h0 : Disjoint S W₀)
    (hPair : Disjoint (Ui ⊓ Next) (Ui ⊓ Out))
    (hN : finrank K (Ui ⊓ Next : Submodule K H) = finrank K W)
    (hWL : finrank K W + finrank K (Ui ⊓ Out : Submodule K H) ≤ finrank K E)
    (h0L : finrank K W₀ + finrank K (Ui ⊓ Out : Submodule K H) ≤ finrank K E)
    (hstarL : finrank K Wstar + finrank K (Ui ⊓ Out : Submodule K H) ≤ finrank K E)
    (hm : finrank K S ≤ finrank K (Ui ⊓ Out : Submodule K H)) :
    ∃ F : E ≃ₗ[K] Ui,
      let J := Ui.subtype.comp F.toLinearMap
      let Y := Out.mkQ.comp J
      (Next.mkQ.comp J).ker = W ∧ W.map J = Ui ⊓ Next ∧
      S.map J ≤ Ui ⊓ Out ∧
      (Y.ker ⊓ W₀ = ⊥) ∧ Y.ker ⊓ Wstar = S ∧
      finrank K (W₀.map Y) = finrank K W₀ ∧
      finrank K (Wstar.map Y) = finrank K Wstar - finrank K S := by
  let J₀ := Ui.subtype.comp F₀.toLinearMap
  let Nnext := (Next.mkQ.comp J₀).ker
  let Nout := (Out.mkQ.comp J₀).ker
  have hJN : Nnext.map J₀ = Ui ⊓ Next := ownerKernelMap1328 Ui Next F₀
  have hJB : Nout.map J₀ = Ui ⊓ Out := ownerKernelMap1328 Ui Out F₀
  have hi : Function.Injective J₀ := Subtype.val_injective.comp F₀.injective
  have hFin (S' : Submodule K E) : finrank K (S'.map J₀) = finrank K S' :=
    (Submodule.equivMapOfInjective J₀ hi S').finrank_eq.symm
  have hdN : finrank K W = finrank K Nnext := by rw [← hFin Nnext,hJN,hN]
  have hdO : finrank K (Ui ⊓ Out : Submodule K H) = finrank K Nout := by
    rw [← hJB,hFin]
  have hDis : Disjoint Nnext Nout := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    apply hi
    rw [map_zero]
    apply Submodule.disjoint_def.mp hPair (J₀ x)
    · rw [← hJN]
      exact ⟨x,hx,rfl⟩
    · rw [← hJB]
      exact ⟨x,hy,rfl⟩
  obtain ⟨D,hD,hSD,hDW,hD0,hDstar⟩ := select_outgoing_kernel_77_0245
    W W₀ Wstar S (finrank K (Ui ⊓ Out : Submodule K H)) hS hW h0 hWL h0L hstarL hm
  obtain ⟨F,hFW,hFD⟩ := x2_fixed_pair_frame1328 W D Nnext Nout
    hDW.symm hDis hdN (hD.trans hdO)
  refine ⟨F ≪≫ₗ F₀,?_⟩
  let J := Ui.subtype.comp (F ≪≫ₗ F₀).toLinearMap
  have hNextEq : (Next.mkQ.comp J).ker = W := by
    ext x
    change F x ∈ Nnext ↔ x ∈ W
    rw [← hFW]
    constructor
    · rintro ⟨z,hz,he⟩
      exact (F.injective he) ▸ hz
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hOutEq : (Out.mkQ.comp J).ker = D := by
    ext x
    change F x ∈ Nout ↔ x ∈ D
    rw [← hFD]
    constructor
    · rintro ⟨z,hz,he⟩
      exact (F.injective he) ▸ hz
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hn := ownerKernelMap1328 Ui Next (F ≪≫ₗ F₀)
  have hd := ownerKernelMap1328 Ui Out (F ≪≫ₗ F₀)
  change (Next.mkQ.comp J).ker.map J = _ at hn
  change (Out.mkQ.comp J).ker.map J = _ at hd
  rw [hNextEq] at hn
  rw [hOutEq] at hd
  have hSm : S.map J ≤ Ui ⊓ Out := by
    rw [← hd]
    exact Submodule.map_mono hSD
  obtain ⟨hR0,hRs⟩ := actual_77_rank_from_fixed_kernel_0245
    (Out.mkQ.comp J) D W₀ Wstar S hOutEq hD0 hDstar
  exact ⟨hNextEq,hn,hSm,by rw [hOutEq,hD0],by rw [hOutEq,hDstar],hR0,hRs⟩

#print axioms x2_original_fixed_owner_77_1328
end RectangularH3.X2
