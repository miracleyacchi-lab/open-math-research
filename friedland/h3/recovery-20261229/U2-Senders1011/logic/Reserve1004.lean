import Border49
open Module
namespace RectangularH3.U2Sector40
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {V:Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The private senders already occupy W. Cut the m receiver spaces
independently modulo W while preserving the remaining quotient for every
label of the shared sender. -/
theorem reserve1004 {m d s:ℕ} (sp:0<s) (W:Submodule ℂ V)
    (dim:finrank ℂ (V ⧸ W)=m*d+s) (T:Fin (m+1)→Submodule ℂ V) (R:Fin m→Submodule ℂ V)
    (bank:∀J:Finset (Fin m),J.card*d+finrank ℂ W≤finrank ℂ ↥(W⊔J.sup R))
    (mix:∀(J:Finset (Fin m)) (i:Fin (m+1)),
      J.card*d+s+finrank ℂ W≤finrank ℂ ↥(J.sup R⊔T i)) :
    ∃ (C:Fin m→Submodule ℂ V) (q:V→ₗ[ℂ](Fin s→ℂ)),
      (∀i,C i≤R i) ∧ (∀i,finrank ℂ (C i)=d) ∧
      (∀f:Fin m→V,(∀i,f i∈C i)→(∑i,f i)∈W→∀i,f i=0) ∧
      (∀v∈W,q v=0) ∧ (∀i,∀v∈C i,q v=0) ∧ (∀i,(q.domRestrict (T i)).range=⊤) := by
  classical
  let P:=Fin (m+1)
  let I:Type:=(Fin m × Fin d) ⊕ (P × Fin s)
  let D:I→Submodule ℂ V:=Sum.elim (R ∘ Prod.fst) (T ∘ Prod.fst)
  let S (i:P):Finset I:=Finset.univ.disjSum ({i} ×ˢ Finset.univ)
  have hall (i:P) (J:Finset I) (sub:J⊆S i):
      J.card+finrank ℂ W≤finrank ℂ ↥(W⊔J.sup D):=by
    let A:=J.toLeft.image Prod.fst
    have inc:A.sup R ≤ J.sup D:=by
      apply Finset.sup_le
      intro k h
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
      exact Finset.le_sup (f:=D) (Finset.mem_toLeft.mp hx)
    have cont:J ⊆ (A ×ˢ (Finset.univ:Finset (Fin d))).disjSum
        ({i} ×ˢ (Finset.univ:Finset (Fin s))):=by
      rintro (x|x) hx
      · exact Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_toLeft.mpr hx),Finset.mem_univ _⟩)
      exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp (sub hx))
    by_cases h:∃l:Fin s,Sum.inr (i,l)∈J
    · obtain ⟨l,hl⟩:=h
      have ti:T i≤J.sup D:=Finset.le_sup (f:=D) hl
      have u:=Finset.card_le_card cont
      rw [Finset.card_disjSum,Finset.card_product,Finset.card_product,Finset.card_univ,
        Finset.card_univ,Fintype.card_fin,Fintype.card_fin,Finset.card_singleton,one_mul] at u
      exact (Nat.add_le_add u (Nat.le_refl _)).trans
        ((mix A i).trans (Submodule.finrank_mono ((sup_le inc ti).trans le_sup_right)))
    have only:J ⊆ ((A ×ˢ (Finset.univ:Finset (Fin d))).disjSum
        (∅:Finset (P × Fin s))):=by
      rintro (x|⟨p,l⟩) hx
      · exact Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp (cont hx))
      have eq:p=i:=Finset.mem_singleton.mp
        (Finset.mem_product.mp (Finset.inr_mem_disjSum.mp (sub hx))).1
      subst p
      exact (h ⟨l,hx⟩).elim
    have u:=Finset.card_le_card only
    rw[Finset.card_disjSum,Finset.card_empty,add_zero,Finset.card_product,Finset.card_univ,
      Fintype.card_fin] at u
    exact (Nat.add_le_add u (Nat.le_refl _)).trans
      ((bank A).trans (Submodule.finrank_mono (sup_le_sup (le_refl _) inc)))
  obtain ⟨v,inside,li⟩:=senderSelect43 D (fun _=>W) S hall
  let z (k:Fin m × Fin d):=W.mkQ (v (.inl k))
  let y (i:P) (l:Fin s):=W.mkQ (v (.inr (i,l)))
  have both (i:P):LinearIndependent ℂ (Sum.elim z (y i)):=by
    let f:(Fin m × Fin d)⊕Fin s→↥(S i):=Sum.elim
      (fun k=>⟨.inl k,Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)⟩)
      (fun l=>⟨.inr (i,l),Finset.inr_mem_disjSum.mpr
        (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_univ _⟩)⟩)
    have inj:Function.Injective f:=by
      rintro (k|l) (k'|l') h
      · exact congrArg Sum.inl (Sum.inl.inj (congrArg Subtype.val h))
      · cases h
      · cases h
      exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj (congrArg Subtype.val h)))
    have eq:Sum.elim z (y i)=(fun k:↥(S i)=>W.mkQ (v k.val)) ∘ f:=by
      funext k;cases k<;>rfl
    rw[eq]
    exact (li i).comp f inj
  have iz:LinearIndependent ℂ z:=(both 0).comp Sum.inl Sum.inl_injective
  let L:=Submodule.span ℂ (Set.range z)
  have size:finrank ℂ L=m*d:=by
    simpa only [Fintype.card_prod,Fintype.card_fin] using finrank_span_eq_card iz
  let e:((V ⧸ W) ⧸ L)≃ₗ[ℂ](Fin s→ℂ):=LinearEquiv.ofFinrankEq _ _
    (by have :=L.finrank_quotient_add_finrank;rw [finrank_pi,Fintype.card_fin];omega)
  let q:=(e.toLinearMap.comp L.mkQ).comp W.mkQ
  let C (i:Fin m):=Submodule.span ℂ (Set.range (fun l:Fin d=>v (.inl (i,l))))
  refine ⟨C,q,?_,?_,?_,?_,?_,?_⟩
  · intro i
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact inside (.inl (i,k))
  · intro i
    have il:LinearIndependent ℂ (fun k:Fin d=>v (.inl (i,k))):=by
      apply LinearIndependent.of_comp W.mkQ
      exact iz.comp (Prod.mk i) (fun _ _ h=>congrArg Prod.snd h)
    simpa only [Fintype.card_fin] using finrank_span_eq_card il
  · intro f hm hs
    choose c hc using fun i=>(Submodule.mem_span_range_iff_exists_fun ℂ).mp (hm i)
    have zero:(∑k:Fin m × Fin d,c k.1 k.2 • z k)=0:=by
      have h:W.mkQ (∑i,f i)=0:= (Submodule.Quotient.mk_eq_zero W).mpr hs
      rw [map_sum] at h
      rw [Fintype.sum_prod_type]
      refine Eq.trans ?_ h
      apply Finset.sum_congr rfl
      intro i _
      rw [←hc i,map_sum]
      simp only [map_smul,z]
    have dead:=Fintype.linearIndependent_iff.mp iz (fun k=>c k.1 k.2) zero
    intro i
    have ci (j):c i j=0:=dead (i,j)
    rw [←hc i];simp[ci]
  · intro v hv
    change e (L.mkQ (W.mkQ v))=0
    rw[show W.mkQ v=0 from (Submodule.Quotient.mk_eq_zero W).mpr hv,map_zero,map_zero]
  · intro i w hw
    have mem:W.mkQ w∈L:=by
      obtain ⟨f,hf⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
      rw [←hf,map_sum]
      exact L.sum_mem fun k _=>by rw[map_smul];exact L.smul_mem _ (Submodule.subset_span (Set.mem_range_self (i,k)))
    change e (L.mkQ (W.mkQ w))=0
    rw [show L.mkQ (W.mkQ w)=0 from (Submodule.Quotient.mk_eq_zero _).mpr mem,map_zero]
  intro i
  let U:=(T i).map W.mkQ
  have cover:L⊔U=⊤:=by
    have ne:Nonempty ((Fin m × Fin d)⊕Fin s):=⟨.inr ⟨0,sp⟩⟩
    have top:=(both i).span_eq_top_of_card_eq_finrank (by
      rw[Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,dim])
    apply top_unique
    rw [←top]
    apply Submodule.span_le.mpr
    rintro _ ⟨k|l,rfl⟩
    · exact (show L≤L⊔U from le_sup_left) (Submodule.subset_span (Set.mem_range_self k))
    exact (show U≤L⊔U from le_sup_right) ⟨_,inside (.inr (i,l)),rfl⟩
  have eq:(L.mkQ.domRestrict U).range=⊤:=by
    rw[LinearMap.range_domRestrict];exact (L.map_mkQ_eq_top _).mpr cover
  apply LinearMap.range_eq_top.mpr
  intro b
  obtain ⟨x,rfl⟩:=e.surjective b
  obtain ⟨y,rfl⟩:=LinearMap.range_eq_top.mp eq x
  obtain ⟨w,hw,he⟩:=y.property
  refine ⟨⟨w,hw⟩,?_⟩
  change e (L.mkQ (W.mkQ w))=e (L.mkQ y.val)
  rw[he]

#print axioms reserve1004
end RectangularH3.U2Sector40
