import X2LongAlignedMarkedNumeric1550
import X2MarkedShortTops0411
import X2SelectOutgoingKernelGNext2033

namespace RectangularH3.X2
open scoped BigOperators
open Module Submodule LinearMap TensorProduct

/-- Choose the actual outgoing plane through the same long-primary
coefficient system N, without modifying either original donor or H0.
When the fixed Ug is one dimension smaller than Ui, select N away from
the very same projected Y kernel, then extend the actual Out by the
accepted concrete top theorem. This supplies the ambient raw admission. -/
theorem x2_long_aligned_marked_tops1550
    {p e l q K d r M u nNext nOut p' u' d' r' : ℕ}
    {H : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (Ui Ug : Submodule ℂ H) (Pg : H→ₗ[ℂ](Fin K→ℂ))
    (hPU : Pg.ker=Ug) (hGap : finrank ℂ Ui≤finrank ℂ Ug+1)
    (hPos : finrank ℂ Ug<finrank ℂ Ui→d-r<M) (hLeadRoom : d+1≤K)
    (hPg : Function.Surjective (Pg.comp Ui.subtype)) (hUi : finrank ℂ Ui=p+u+e)
    (hl : 0<l) (hq : 2≤q) (he : e≤1) (hP : p+e=q*l)
    (hpK : K+3≤p) (hbudget : (p+e)*(d+1)≤K*l)
    (hr : r≤d) (hstripe : 2*d-r≤p) (hgt : d<p)
    (hM : d-r≤M) (hCap : d+M≤p+u+e)
    (hNext : d≤nNext) (hOut : M≤nOut)
    (hRoomNext : nNext=d+(finrank ℂ H-finrank ℂ Ui))
    (hRoomOut : nOut=M+(finrank ℂ H-finrank ℂ Ui))
    (hr' : r'≤d') (hstripe' : 2*d'-r'≤p') (hgt' : d'<p')
    (hRoom' : d'+1≤K) (hK' : K≤p'+u'+1)
    (hSmall' : d'-r'≤p'+u'+1-K) (hDim' : p'+u'+1-d'=finrank ℂ (H⧸Ui)) :
    let J := Fin l⊕(Fin u'⊕Fin 1)
    let Fp := Fin p⊕(Fin u⊕Fin e)
    let Fq := Fin p'⊕(Fin u'⊕Fin 1)
    ∃ (Di : LiteralDonor0134 ℂ (Fin p) (Fin u⊕Fin e) (Fin K) J)
      (Dj : LiteralDonor0134 ℂ (Fin p') (Fin u'⊕Fin 1) (Fin K) J)
      (W : (Fin (d-r)⊕Fin r)→Fin p→ℂ)
      (v : (Fin (d'-r')⊕Fin r')→Fin p'→ℂ)
      (s₀ s₁ a₀ : ℂ) (Fi : (Fp→ℂ)≃ₗ[ℂ] Ui)
      (Next Out : Submodule ℂ H) (Fj : (Fq→ℂ)→ₗ[ℂ]H),
      let F := Ui.subtype.comp Fi.toLinearMap
      let L := nativeBasicLift0203 (K:=ℂ) (B:=Fin p) (E:=Fin u⊕Fin e)
      let U := span ℂ (Set.range (L ∘ W))
      let W0 := U.map (coordinateDiagonal (slopeDiagonal0113 Di.slope s₀))
      let Wstar := U.map (coordinateDiagonal (slopeDiagonal0113 Di.slope s₁))
      let S := (span ℂ (Set.range (L ∘ W ∘ (Sum.inl : Fin (d-r)→Fin (d-r)⊕Fin r)))).map
        (coordinateDiagonal (slopeDiagonal0113 Di.slope s₁))
      let N := LinearMap.ker (Out.mkQ.comp F)
      let Lq := nativeBasicLift0203 (K:=ℂ) (B:=Fin p') (E:=Fin u'⊕Fin 1)
      let Uj := span ℂ (Set.range (Lq ∘ v))
      let w0j := ownerWave0453 (Q:=Fin u') (S:=Fin 1) (fun l=>Dj.slope (.inl l)) a₀ ∘ v
      let wsj := ownerWave0453 (Q:=Fin u') (S:=Fin 1) (fun l=>Dj.slope (.inl l))
        (Dj.slope (.inr (.inr 0))) ∘ v
      let S_j := span ℂ (Set.range (wsj ∘ (Sum.inl : Fin (d'-r')→Fin (d'-r')⊕Fin r')))
      Function.Injective Di.slope ∧ (∀ h,Di.slope h≠0) ∧ s₀≠s₁ ∧
      (∀ h,Di.slope h≠s₀) ∧ (∀ t : Fin e,Di.slope (.inr (.inr t))=s₁) ∧
      (∀ a,∑ b,W a b=0) ∧ Function.Injective Dj.slope ∧ (∀ h,Dj.slope h≠a₀) ∧
      finrank ℂ Next=nNext ∧ finrank ℂ Out=nOut ∧
      Ui⊔Next=⊤ ∧ Out⊔Ui=⊤ ∧ Out⊔Ug=⊤ ∧ Fj.range⊔Ui=⊤ ∧ Fj.range⊔Ug=⊤ ∧
      finrank ℂ U=d ∧ finrank ℂ S=d-r ∧ finrank ℂ W0=d ∧ finrank ℂ Wstar=d ∧
      Di.y=(Pg.comp F) ∘ literalCoordinate0330 ∧
      Dj.y=(Pg.comp Fj) ∘ ownerCoordinate0453 ∧
      Function.Injective Fj ∧ Function.Surjective (Pg.comp Fj) ∧
      LinearMap.ker (Next.mkQ.comp F)=U ∧
      finrank ℂ N=M ∧ S≤N ∧ Disjoint N U ∧ N⊓W0=⊥ ∧ N⊓Wstar=S ∧
      (Ui.mkQ.comp Fj).ker=Uj ∧ Disjoint (Pg.comp Fj).ker Uj ∧
      Disjoint (Pg.comp Fj).ker (span ℂ (Set.range w0j)) ∧
      (Pg.comp Fj).ker⊓(span ℂ (Set.range wsj))=S_j ∧
      LinearIndependent ℂ v ∧ finrank ℂ Uj=d' ∧ finrank ℂ S_j=d'-r' ∧
      finrank ℂ (Lq.range.map (Pg.comp Fj)) = min K (p'-(d'-r')) ∧
      finrank ℂ (span ℂ (Set.range (literalCoreColumn0134 Di Dj W (W ∘ Sum.inl)
        a₀ v (v ∘ Sum.inr)))) =
        Fintype.card (PrimaryMark0134 (Fin p) (Fin e) (Fin (d-r)⊕Fin r) (Fin (d-r)))+
        Fintype.card (SecondaryMark0134 (Fin u') (Fin 1) (Fin (d'-r')⊕Fin r') (Fin r')) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro J Fp Fq
  have hRoomN : finrank ℂ Ui+(nNext-d)≤finrank ℂ H := by
    have hh := Submodule.finrank_le Ui
    rw [hRoomNext]
    omega
  have hRoomO : finrank ℂ Ui+(nOut-M)≤finrank ℂ H := by
    have hh := Submodule.finrank_le Ui
    rw [hRoomOut]
    omega
  obtain ⟨Di,Dj,W,v,s₀,s₁,a₀,Fi,Next,OldOut,Fj,hOld⟩:=
    x2_long_aligned_marked_numeric1550 Ui Pg hPg hUi hl hq he hP hpK hbudget
      hr hstripe hgt hM hCap hNext hOut hRoomN hRoomO
      hr' hstripe' hgt' hRoom' hK' hSmall' hDim'.le
  dsimp only at hOld
  obtain ⟨hi,hNZi,ha,hA0,hStar,hMass,hj,hA0j,hNextd,hOutd,hUd,hSd,hW0d,hWsd,
    hYi,hYj,hFj,hYjonto,hNextK,hOldNd,hOldSN,hOldNU,hOldN0,hOldNS,hQj,hNWj,hNW0j,hNstarj,
    hv,hUjd,hSjd,hBj,hH0⟩:=hOld
  let F := Ui.subtype.comp Fi.toLinearMap
  let L := nativeBasicLift0203 (K:=ℂ) (B:=Fin p) (E:=Fin u⊕Fin e)
  let U := span ℂ (Set.range (L ∘ W))
  let W0 := U.map (coordinateDiagonal (slopeDiagonal0113 Di.slope s₀))
  let Wstar := U.map (coordinateDiagonal (slopeDiagonal0113 Di.slope s₁))
  let S := (span ℂ (Set.range (L ∘ W ∘ (Sum.inl : Fin (d-r)→Fin (d-r)⊕Fin r)))).map
    (coordinateDiagonal (slopeDiagonal0113 Di.slope s₁))
  let OldN := LinearMap.ker (OldOut.mkQ.comp F)
  let Lq := nativeBasicLift0203 (K:=ℂ) (B:=Fin p') (E:=Fin u'⊕Fin 1)
  let Uj := span ℂ (Set.range (Lq ∘ v))
  have hFI : Function.Injective F := Subtype.val_injective.comp Fi.injective
  have hFR : F.range=Ui := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (Fi y).2
    · intro hx
      exact ⟨Fi.symm ⟨x,hx⟩,congrArg Subtype.val (Fi.apply_symm_apply ⟨x,hx⟩)⟩
  have hYonto : Function.Surjective (Pg.comp F) := hPg.comp Fi.surjective
  have hSW : S≤Wstar := by
    apply Submodule.map_mono
    apply span_mono
    rintro x ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩
  have hSU : Disjoint S U := hOldNU.mono_left hOldSN
  have hS0 : Disjoint S W0 := (disjoint_iff.mpr hOldN0 : Disjoint OldN W0).mono_left hOldSN
  have hRoom : d+M≤finrank ℂ (Fp→ℂ) := by
    simpa only [Fp,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin,add_assoc] using hCap
  have hSlt : finrank ℂ S<finrank ℂ (Fin K→ℂ) := by
    rw [hSd,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  have hNexist : ∃ N : Submodule ℂ (Fp→ℂ),
      finrank ℂ N=M ∧ S≤N ∧ Disjoint N U ∧ N⊓W0=⊥ ∧ N⊓Wstar=S ∧
      (finrank ℂ Ug<finrank ℂ Ui→∃ x∈N,Pg (F x)≠0) := by
    by_cases hg : finrank ℂ Ug<finrank ℂ Ui
    · obtain ⟨N,hNd,hSN,hNU,hN0,hNS,hNZ⟩ :=
        select_outgoing_kernel_77_gnext2033 U W0 Wstar S M (Pg.comp F)
          hYonto hSlt hSW hSU hS0
          (by rw [hUd]; exact hRoom) (by rw [hW0d]; exact hRoom)
          (by rw [hWsd]; exact hRoom) (by rw [hSd]; exact hPos hg)
      exact ⟨N,hNd,hSN,hNU,hN0,hNS,fun _=>hNZ⟩
    · exact ⟨OldN,hOldNd,hOldSN,hOldNU,hOldN0,hOldNS,fun h=>False.elim (hg h)⟩
  obtain ⟨N,hNd,hSN,hNU,hN0,hNS,hNZ⟩:=hNexist
  have hDimj : finrank ℂ (Fq→ℂ)-d'=finrank ℂ (H⧸Ui) := by
    simpa only [Fq,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin,add_assoc] using hDim'
  obtain ⟨hUiNext,hJUi,hJUg,Out,hOutd,hOutK,hOutUi,hOutUg⟩ :=
    x2_marked_short_tops0411 Ui Ug Next Pg F Fj U N Uj d M nNext nOut d'
      hPU hGap hFI hFR hNextK hUd hNd hNextd hRoomNext hRoomOut hNZ
      hFj hYjonto hQj hUjd hDimj
  refine ⟨Di,Dj,W,v,s₀,s₁,a₀,Fi,Next,Out,Fj,?_⟩
  dsimp only
  rw [hOutK]
  exact ⟨hi,hNZi,ha,hA0,hStar,hMass,hj,hA0j,hNextd,hOutd,hUiNext,hOutUi,hOutUg,hJUi,hJUg,
    hUd,hSd,hW0d,hWsd,hYi,hYj,hFj,hYjonto,hNextK,hNd,hSN,hNU,hN0,hNS,
    hQj,hNWj,hNW0j,hNstarj,hv,hUjd,hSjd,hBj,hH0⟩

#print axioms x2_long_aligned_marked_tops1550
end RectangularH3.X2
