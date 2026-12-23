import X2LongCommonCoefficients1520
import X2LongPrimaryPhysical1520
import X2LongOutgoing771520
import X2PrimaryIncidence0857

namespace RectangularH3.X2
open scoped BigOperators
open Matrix Module Submodule LinearMap TensorProduct

/-- V24 §8.49–50 aligned long primary with its actual original Ui,
Next/Out frame, and the deleted third quotient. Same W, W′ and slopes
in the complete (77) outgoing kernel and the literal leading columns. -/
theorem x2_long_aligned_original_primary1520
    {p e l q K d r M u nNext nOut : ℕ}
    {J H : Type} [Fintype J] [DecidableEq J] [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H]
    (Ui : Submodule ℂ H) (Pg : H→ₗ[ℂ](Fin K→ℂ))
    (hPg : Function.Surjective (Pg.comp Ui.subtype))
    (hUi : finrank ℂ Ui=p+u+e)
    (cut : (J→ℂ)→ₗ[ℂ](Fin l→ℂ)) (hCut : Function.Surjective cut)
    (routine : Fin u→J→ℂ)
    (hl : 0<l) (hq : 2≤q) (he : e≤1) (hP : p+e=q*l)
    (hpK : K+3≤p) (hbudget : (p+e)*(d+1)≤K*l)
    (hr : r≤d) (hstripe : 2*d-r≤p) (hgt : d<p)
    (hM : d-r≤M) (hCap : d+M≤p+u+e)
    (hNext : d≤nNext) (hOut : M≤nOut)
    (hRoomNext : finrank ℂ Ui+(nNext-d)≤finrank ℂ H)
    (hRoomOut : finrank ℂ Ui+(nOut-M)≤finrank ℂ H) :
    ∃ (D : LiteralDonor0134 ℂ (Fin p) (Fin u⊕Fin e) (Fin K) J)
      (W : (Fin (d-r)⊕Fin r)→Fin p→ℂ) (s₀ s₁ : ℂ)
      (Fi : (Fin p⊕(Fin u⊕Fin e)→ℂ) ≃ₗ[ℂ] Ui)
      (Next Out : Submodule ℂ H),
      let F := Ui.subtype.comp Fi.toLinearMap
      let L := nativeBasicLift0203 (K:=ℂ) (B:=Fin p) (E:=Fin u⊕Fin e)
      let U := span ℂ (Set.range (L ∘ W))
      let W0 := U.map (coordinateDiagonal (slopeDiagonal0113 D.slope s₀))
      let Wstar := U.map (coordinateDiagonal (slopeDiagonal0113 D.slope s₁))
      let S := (span ℂ (Set.range (L ∘ W ∘ (Sum.inl : Fin (d-r)→Fin (d-r)⊕Fin r)))).map
        (coordinateDiagonal (slopeDiagonal0113 D.slope s₁))
      let N := LinearMap.ker (Out.mkQ.comp F)
      Function.Injective D.slope ∧ (∀ h,D.slope h≠0) ∧
      s₀≠s₁ ∧ (∀ h,D.slope h≠s₀) ∧
      (∀ t : Fin e,D.slope (.inr (.inr t))=s₁) ∧
      (∀ a,∑ b,W a b=0) ∧
      (∀ q,D.z (.inr (.inl q))=routine q) ∧
      finrank ℂ Next=nNext ∧ finrank ℂ Out=nOut ∧
      LinearMap.ker (Next.mkQ.comp F)=U ∧
      finrank ℂ U=d ∧ finrank ℂ S=d-r ∧ finrank ℂ W0=d ∧ finrank ℂ Wstar=d ∧
      finrank ℂ N=M ∧ S≤N ∧ Disjoint N U ∧ N⊓W0=⊥ ∧ N⊓Wstar=S ∧
      D.y=(Pg.comp F) ∘ literalCoordinate0330 ∧
      LinearIndependent ℂ (TensorProduct.map
        (LinearMap.id : (Fin K→ℂ)→ₗ[ℂ](Fin K→ℂ)) cut ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 D W (W ∘ Sum.inl)) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  obtain ⟨A,W,s₀,s₁,hSl,hNZ,h0,ha,h1,hStar,hMass,hRank,_hY,hS,hS0⟩ :=
    x2_long_aligned_common_coefficients1520 hl hq he hP hpK hbudget hr hstripe hgt
  let bad : Set ℂ := Set.range A.slope ∪ ({0,s₀}:Set ℂ)
  have hb : bad.Finite := (Set.finite_range A.slope).union
    ((Set.finite_singleton s₀).insert 0)
  let _ : Infinite (badᶜ : Set ℂ) := Set.infinite_coe_iff.mpr hb.infinite_compl
  let emb := Infinite.natEmbedding (badᶜ : Set ℂ)
  let sq : Fin u→ℂ := fun i=>(emb i.val).1
  have hsq : Function.Injective sq := by
    intro i j hij
    exact Fin.ext (emb.injective (Subtype.ext hij))
  have havoid (i : Fin u) : sq i ∉ bad := (emb i.val).2
  have hsqa (i : Fin u) (h : Fin p⊕Fin e) : sq i≠A.slope h :=
    fun hh=>havoid i (Or.inl ⟨h,hh.symm⟩)
  have hsq0 (i : Fin u) : sq i≠0 := fun hh=>havoid i (Or.inr (by simp [hh]))
  have hsq1 (i : Fin u) : sq i≠s₀ := fun hh=>havoid i (Or.inr (by simp [hh]))
  let sub : Fin (d-r)↪Fin (d-r)⊕Fin r := ⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨D,hDSl,hDSp,hDY,hDZ,hR,hLead⟩:=
    x2_long_primary_physical_lift1520 A W sub cut hCut sq (fun _=>0) (fun _=>0) routine hRank
  have hDSl' (h : Fin p⊕Fin e) : D.slope (primaryEval0245 h)=A.slope h :=
    congrFun hDSl h
  have hDb (b : Fin p) : D.slope (.inl b)=A.slope (.inl b) := hDSl' (.inl b)
  have hDe (t : Fin e) : D.slope (.inr (.inr t))=A.slope (.inr t) := hDSl' (.inr t)
  have hDq (i : Fin u) : D.slope (.inr (.inl i))=sq i := (hR i).1
  have hiD : Function.Injective D.slope := by
    intro x y h
    rcases x with (x|(x|x)) <;> rcases y with (y|(y|y))
    all_goals simp only [hDb,hDe,hDq] at h
    all_goals first
      | exact congrArg Sum.inl (Sum.inl.inj (hSl h))
      | exact congrArg (fun i=>Sum.inr (Sum.inr i)) (Sum.inr.inj (hSl h))
      | exact congrArg (fun i=>Sum.inr (Sum.inl i)) (hsq h)
      | exact False.elim (Sum.inl_ne_inr (hSl h))
      | exact False.elim (Sum.inr_ne_inl (hSl h))
      | exact False.elim (hsqa x _ h)
      | exact False.elim (hsqa y _ h.symm)
  have hDNZ (h : Fin p⊕(Fin u⊕Fin e)) : D.slope h≠0 := by
    rcases h with (h|(h|h))
    · rw [hDb];exact hNZ _
    · rw [hDq];exact hsq0 _
    · rw [hDe];exact hNZ _
  have hD0 (h : Fin p⊕(Fin u⊕Fin e)) : D.slope h≠s₀ := by
    rcases h with (h|(h|h))
    · rw [hDb];exact h0 _
    · rw [hDq];exact hsq1 _
    · rw [hDe];exact h0 _
  have hD1 (b : Fin p) : D.slope (.inl b)≠s₁ := by rw [hDb];exact h1 b
  have hS' : LinearIndependent ℂ (Sum.elim
      (fun (a : Fin (d-r)) b=>slopeDiagonal0113 D.slope s₁ (.inl b)*W (sub a) b) W) := by
    simpa only [slopeDiagonal0113,hDb,sub,Function.Embedding.coeFn_mk] using hS
  have hS0' : LinearIndependent ℂ (Sum.elim
      (fun (a : Fin (d-r)) b=>slopeDiagonal0113 D.slope s₁ (.inl b)*W (sub a) b)
      (fun a b=>slopeDiagonal0113 D.slope s₀ (.inl b)*W a b)) := by
    simpa only [slopeDiagonal0113,hDb,sub,Function.Embedding.coeFn_mk] using hS0
  obtain ⟨N,hUd,hSd,hW0d,hWsd,hNd,hSN,hNU,hN0,hNS⟩:=
    x2_long_outgoing_kernel771520 W sub D.slope s₀ s₁
      (fun b=>hD0 (.inl b)) hD1 hS' hS0' M
      (by simpa using hM) (by simpa [Fintype.card_sum,Nat.sub_add_cancel hr,add_assoc] using hCap)
  let U := span ℂ (Set.range
    (nativeBasicLift0203 (K:=ℂ) (B:=Fin p) (E:=Fin u⊕Fin e) ∘ W))
  have hUd' : finrank ℂ U=d := by simpa [Fintype.card_sum,Nat.sub_add_cancel hr] using hUd
  have hSd' : finrank ℂ ((span ℂ (Set.range
      (nativeBasicLift0203 (K:=ℂ) (B:=Fin p) (E:=Fin u⊕Fin e) ∘ W ∘ sub))).map
      (coordinateDiagonal (slopeDiagonal0113 D.slope s₁)))=d-r := by simpa using hSd
  have hW0d' : finrank ℂ (U.map (coordinateDiagonal (slopeDiagonal0113 D.slope s₀)))=d := by
    simpa [U,Fintype.card_sum,Nat.sub_add_cancel hr] using hW0d
  have hWsd' : finrank ℂ (U.map (coordinateDiagonal (slopeDiagonal0113 D.slope s₁)))=d := by
    simpa [U,Fintype.card_sum,Nat.sub_add_cancel hr] using hWsd
  have hUi' : finrank ℂ Ui=finrank ℂ (Fin p⊕(Fin u⊕Fin e)→ℂ) := by
    simpa [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,add_assoc] using hUi
  obtain ⟨D',Fi,Next,Out,hNextd,hOutd,hNextU,hOutN,hNextK,hOutK,hD'y,hD's,
    hD'v,hD'z,hLead'⟩ :=
    primary_with_owner_incidence0857 D W (W ∘ sub) cut Ui Pg hPg hUi'
      U N nNext nOut (hUd'.symm ▸ hNext) (hNd.symm ▸ hOut)
      (by rwa [hUd']) (by rwa [hNd]) hLead
  refine ⟨D',W,s₀,s₁,Fi,Next,Out,?_⟩
  dsimp only
  rw [hOutK,hD's]
  exact ⟨hiD,hDNZ,ha,hD0,(fun t=>(hDe t).trans (hStar t)),hMass,
    (fun q=>by rw [hD'z];exact (hR q).2.2.2),hNextd,hOutd,hNextK,hUd',hSd',hW0d',hWsd',hNd,hSN,hNU,hN0,hNS,hD'y,hLead'⟩

#print axioms x2_long_aligned_original_primary1520
end RectangularH3.X2
