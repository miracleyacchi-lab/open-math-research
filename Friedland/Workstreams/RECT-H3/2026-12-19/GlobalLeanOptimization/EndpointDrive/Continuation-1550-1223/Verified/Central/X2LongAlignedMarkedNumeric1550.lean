import X2LongOriginalPrimary1520
import X2MarkedSecondaryH00338
import X2StarlessWave2253

namespace RectangularH3.X2
open scoped BigOperators
open Module Submodule LinearMap TensorProduct

/-- Actual aligned long (78), both primary and marked secondary in the
same receiver Ui/P, with the (77) primary intersections retained.
The deleted secondary directions are actual coordinate directions of
the same third space, not independent abstract quotient data. -/
theorem x2_long_aligned_marked_numeric1550
    {p e l q K d r M u nNext nOut p' u' d' r' : ℕ}
    {H : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (Ui : Submodule ℂ H) (Pg : H→ₗ[ℂ](Fin K→ℂ))
    (hPg : Function.Surjective (Pg.comp Ui.subtype)) (hUi : finrank ℂ Ui=p+u+e)
    (hl : 0<l) (hq : 2≤q) (he : e≤1) (hP : p+e=q*l)
    (hpK : K+3≤p) (hbudget : (p+e)*(d+1)≤K*l)
    (hr : r≤d) (hstripe : 2*d-r≤p) (hgt : d<p)
    (hM : d-r≤M) (hCap : d+M≤p+u+e)
    (hNext : d≤nNext) (hOut : M≤nOut)
    (hRoomNext : finrank ℂ Ui+(nNext-d)≤finrank ℂ H)
    (hRoomOut : finrank ℂ Ui+(nOut-M)≤finrank ℂ H)
    (hr' : r'≤d') (hstripe' : 2*d'-r'≤p') (hgt' : d'<p')
    (hRoom' : d'+1≤K) (hK' : K≤p'+u'+1)
    (hSmall' : d'-r'≤p'+u'+1-K) (hDim' : p'+u'+1-d'≤finrank ℂ (H⧸Ui)) :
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
  let cut : (J→ℂ)→ₗ[ℂ](Fin l→ℂ) :=
    { toFun := fun v j=>v (.inl j)
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have hc : Function.Surjective cut := fun y=>⟨Sum.elim y (fun _=>0),rfl⟩
  obtain ⟨Di,W,s₀,s₁,Fi,Next,Out,hPrimary⟩:=
    x2_long_aligned_original_primary1520 Ui Pg hPg hUi cut hc (fun (_ : Fin u) _=>0)
      hl hq he hP hpK hbudget hr hstripe hgt hM hCap hNext hOut hRoomNext hRoomOut
  dsimp only at hPrimary
  obtain ⟨hi,hNZi,hai,hA0i,hStari,hMassi,_,hNextd,hOutd,hNextK,hUd,hSd,hW0d,hWsd,hN,hSN,hNU,hN0,hNS,hYi,hLead⟩:=hPrimary
  let ev : Fq≃Fin (p'+(u'+1)) :=
    (Equiv.sumCongr (Equiv.refl (Fin p')) (finSumFinEquiv (m:=u') (n:=1))).trans finSumFinEquiv
  let slope : Fq→ℂ := fun a=>((ev a).val+1:ℕ)
  have hs : Function.Injective slope := by
    intro a b h
    have hh : (ev a).val + 1 = (ev b).val + 1 := by
      exact Nat.cast_injective (show (((ev a).val+1:ℕ):ℂ)=(((ev b).val+1:ℕ):ℂ) from h)
    exact ev.injective (Fin.ext (Nat.add_right_cancel hh))
  have hNZ (a : Fq) : slope a≠0 := by
    change (((ev a).val+1:ℕ):ℂ)≠0
    exact Nat.cast_ne_zero.mpr (by omega)
  let z : Fq→J→ℂ := Sum.elim (fun _=>0)
    (fun t=>Pi.basisFun ℂ J (.inr t))
  have hz : LinearIndependent ℂ (z ∘ (Sum.inr : Fin u'⊕Fin 1→Fq)) :=
    (Pi.basisFun ℂ J).linearIndependent.comp _ Sum.inr_injective
  have hkill (t : Fin u'⊕Fin 1) : cut (z (.inr t))=0 := by
    funext k
    simp [cut,z,Pi.basisFun_apply]
  obtain ⟨a,b,Fj,hJ⟩ :=
    x2_plain_marked_geometric_H00338 Di W (W ∘ Sum.inl) Ui Pg d' r'
      hr' (by simpa using hstripe') (by simpa using hgt') slope slope z 0 0
      hs (fun c=>hNZ (.inl c)) (Ne.symm (hNZ (.inr (.inr 0)))) hPg
      (by simpa [Module.finrank_fintype_fun_eq_card] using hRoom')
      (by simpa [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,add_assoc] using hK')
      (by simpa [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,add_assoc] using hSmall')
      (by simpa [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,add_assoc] using hDim')
      cut hz hkill hLead
  dsimp only at hJ
  obtain ⟨hb,_,hFj,hYj,hQj,hNWj,hNW0j,hNstarj,hBasicj,hH0⟩:=hJ
  let v := massStripeW1352 (k:=ℂ) a b
  let Dj : LiteralDonor0134 ℂ (Fin p') (Fin u'⊕Fin 1) (Fin K) J :=
    ⟨slope,slope,(Pg.comp Fj) ∘ ownerCoordinate0453,z⟩
  have hv : LinearIndependent ℂ v := mass_stripe_primary_independent1352 a b hb
  let Lq := nativeBasicLift0203 (K:=ℂ) (B:=Fin p') (E:=Fin u'⊕Fin 1)
  have hLq : Function.Injective Lq := fun x y h=>funext (fun b=>congrFun h (.inl b))
  have hUj : finrank ℂ (span ℂ (Set.range (Lq ∘ v)))=d' := by
    rw [finrank_span_eq_card (hv.map' Lq (LinearMap.ker_eq_bot.mpr hLq))]
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.sub_add_cancel hr']
  have hSep : ∀ l : Fin p',slope (.inl l)≠slope (.inr (.inr 0)) :=
    fun l h=>Sum.inl_ne_inr (hs h)
  have hSLI := x2_starless_wave_independent2253 slope (slope (.inr (.inr 0)))
    (v ∘ (Sum.inl : Fin (d'-r')→Fin (d'-r')⊕Fin r')) (hv.comp _ Sum.inl_injective) hSep
  have hSDim : finrank ℂ (span ℂ (Set.range ((ownerWave0453 (Q:=Fin u') (S:=Fin 1)
        (fun l=>slope (.inl l)) (slope (.inr (.inr 0))) ∘ v) ∘
          (Sum.inl : Fin (d'-r')→Fin (d'-r')⊕Fin r'))))=d'-r' := by
    change finrank ℂ (span ℂ (Set.range (ownerWave0453 (Q:=Fin u') (S:=Fin 1)
      (fun l=>slope (.inl l)) (slope (.inr (.inr 0))) ∘
      (v ∘ (Sum.inl : Fin (d'-r')→Fin (d'-r')⊕Fin r')))))=d'-r'
    rw [finrank_span_eq_card hSLI,Fintype.card_fin]
  have hLdim : finrank ℂ Lq.range=p' :=
    (LinearMap.finrank_range_of_inj hLq).trans (by simp [Module.finrank_fintype_fun_eq_card])
  have hB : finrank ℂ (Lq.range.map (Pg.comp Fj))=min K (p'-(d'-r')) := by
    change finrank ℂ (Lq.range.map (Pg.comp Fj)) =
      min (finrank ℂ (Fin K→ℂ)) (finrank ℂ Lq.range-finrank ℂ (span ℂ (Set.range
        ((ownerWave0453 (Q:=Fin u') (S:=Fin 1) (fun l=>slope (.inl l))
          (slope (.inr (.inr 0))) ∘ v) ∘ (Sum.inl : Fin (d'-r')→Fin (d'-r')⊕Fin r'))))) at hBasicj
    simpa only [hLdim,hSDim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hBasicj
  exact ⟨Di,Dj,W,v,s₀,s₁,0,Fi,Next,Out,Fj,hi,hNZi,hai,hA0i,hStari,hMassi,hs,hNZ,
    hNextd,hOutd,hUd,hSd,hW0d,hWsd,hYi,rfl,hFj,hYj,hNextK,hN,hSN,hNU,hN0,hNS,hQj,hNWj,hNW0j,hNstarj,hv,hUj,hSDim,hB,hH0⟩

#print axioms x2_long_aligned_marked_numeric1550
end RectangularH3.X2
