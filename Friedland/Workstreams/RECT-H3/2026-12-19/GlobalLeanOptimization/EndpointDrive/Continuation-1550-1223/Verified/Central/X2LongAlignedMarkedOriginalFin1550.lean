import X2LongAlignedMarkedTops1550

namespace RectangularH3.X2
open scoped BigOperators
open Module Submodule LinearMap TensorProduct

/-- The actual long H0 is read in the canonical original third
coordinate type Fin ell and the actual Fin eps_j star label.
The only data change is a linear coordinate permutation, with the
same first/second labels, owner intersections and coefficient arrays. -/
theorem x2_long_aligned_marked_original_fin1550
    {p e l q K d r M u nNext nOut p' u' e' d' r' ell : ℕ}
    {H : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (he' : e'=1) (hEll : ell=l+u'+e') (starJ : Fin e')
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
    (hRoom' : d'+1≤K) (hK' : K≤p'+u'+e')
    (hSmall' : d'-r'≤p'+u'+e'-K) (hDim' : p'+u'+e'-d'=finrank ℂ (H⧸Ui)) :
    let J := Fin ell
    let Fp := Fin p⊕(Fin u⊕Fin e)
    let Fq := Fin p'⊕(Fin u'⊕Fin e')
    ∃ (Di : LiteralDonor0134 ℂ (Fin p) (Fin u⊕Fin e) (Fin K) J)
      (Dj : LiteralDonor0134 ℂ (Fin p') (Fin u'⊕Fin e') (Fin K) J)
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
      let Lq := nativeBasicLift0203 (K:=ℂ) (B:=Fin p') (E:=Fin u'⊕Fin e')
      let Uj := span ℂ (Set.range (Lq ∘ v))
      let w0j := ownerWave0453 (Q:=Fin u') (S:=Fin e') (fun l=>Dj.slope (.inl l)) a₀ ∘ v
      let wsj := ownerWave0453 (Q:=Fin u') (S:=Fin e') (fun l=>Dj.slope (.inl l))
        (Dj.slope (.inr (.inr starJ))) ∘ v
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
        Fintype.card (SecondaryMark0134 (Fin u') (Fin e') (Fin (d'-r')⊕Fin r') (Fin r')) := by
  subst e'
  subst ell
  classical
  intro J Fp Fq
  have hstar : starJ=(0:Fin 1) := Subsingleton.elim _ _
  obtain ⟨Di,Dj,W,v,s₀,s₁,a₀,Fi,Next,Out,Fj,hOld⟩ :=
    x2_long_aligned_marked_tops1550 Ui Ug Pg hPU hGap hPos hLeadRoom hPg hUi
      hl hq he hP hpK hbudget hr hstripe hgt hM hCap hNext hOut hRoomNext hRoomOut
      hr' hstripe' hgt' hRoom' hK' hSmall' hDim'
  dsimp only at hOld
  obtain ⟨hi,hNZi,ha,hA0,hStar,hMass,hj,hA0j,hNextd,hOutd,hUiNext,hOutUi,hOutUg,hJUi,hJUg,
    hUd,hSd,hW0d,hWsd,hYi,hYj,hFj,hYjonto,hNextK,hNd,hSN,hNU,hN0,hNS,
    hQj,hNWj,hNW0j,hNstarj,hv,hUjd,hSjd,hBj,hH0⟩:=hOld
  let J₀ := Fin l⊕(Fin u'⊕Fin 1)
  let ev : J₀≃J := ((Equiv.sumCongr (Equiv.refl (Fin l))
    (finSumFinEquiv (m:=u') (n:=1))).trans finSumFinEquiv).trans (finCongr (by omega))
  let reindex : (Fin K×J₀→ℂ)≃ₗ[ℂ](Fin K×J→ℂ) :=
    { toFun := fun f ij=>f (ij.1,ev.symm ij.2)
      invFun := fun f ij=>f (ij.1,ev ij.2)
      left_inv := by intro f;funext ij; simp
      right_inv := by intro f;funext ij; simp
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  let Di' : LiteralDonor0134 ℂ (Fin p) (Fin u⊕Fin e) (Fin K) J :=
    ⟨Di.slope,Di.speed,Di.y,fun h t=>Di.z h (ev.symm t)⟩
  let Dj' : LiteralDonor0134 ℂ (Fin p') (Fin u'⊕Fin 1) (Fin K) J :=
    ⟨Dj.slope,Dj.speed,Dj.y,fun h t=>Dj.z h (ev.symm t)⟩
  have hRead : reindex ∘ literalCoreColumn0134 Di Dj W (W ∘ Sum.inl) a₀ v (v ∘ Sum.inr)=
      literalCoreColumn0134 Di' Dj' W (W ∘ Sum.inl) a₀ v (v ∘ Sum.inr) := by
    funext a ij
    rcases a with a|a <;> cases a <;> rfl
  have hH0' : finrank ℂ (span ℂ (Set.range (literalCoreColumn0134 Di' Dj' W (W ∘ Sum.inl)
      a₀ v (v ∘ Sum.inr)))) =
      Fintype.card (PrimaryMark0134 (Fin p) (Fin e) (Fin (d-r)⊕Fin r) (Fin (d-r)))+
      Fintype.card (SecondaryMark0134 (Fin u') (Fin 1) (Fin (d'-r')⊕Fin r') (Fin r')) := by
    rw [←hRead,Set.range_comp]
    change finrank ℂ (span ℂ (reindex.toLinearMap '' Set.range
      (literalCoreColumn0134 Di Dj W (W ∘ Sum.inl) a₀ v (v ∘ Sum.inr)))) = _
    rw [←Submodule.map_span reindex.toLinearMap]
    exact (LinearEquiv.finrank_map_eq reindex _).trans hH0
  refine ⟨Di',Dj',W,v,s₀,s₁,a₀,Fi,Next,Out,Fj,?_⟩
  dsimp only
  rw [hstar]
  exact ⟨hi,hNZi,ha,hA0,hStar,hMass,hj,hA0j,hNextd,hOutd,hUiNext,hOutUi,hOutUg,hJUi,hJUg,
    hUd,hSd,hW0d,hWsd,hYi,hYj,hFj,hYjonto,hNextK,hNd,hSN,hNU,hN0,hNS,
    hQj,hNWj,hNW0j,hNstarj,hv,hUjd,hSjd,hBj,hH0'⟩

#print axioms x2_long_aligned_marked_original_fin1550
end RectangularH3.X2
