import Border49
open Module
namespace RectangularH3.U2Sector40
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {V:Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- In the mixed full-rank arrangement, the receiver spaces may be cut so that
each individual sender before cutting still covers their common quotient. -/
theorem reserve1000 {m d H s:ℕ} (sp:0<s) (sd:s≤d) (hd:d≤H)
    (dim:finrank ℂ V=m*d+s) (T:Fin (m+1)→Submodule ℂ V) (R:Fin m→Submodule ℂ V)
    (uniform:∀ (J:Finset (Fin m)) (S:Finset (Fin (m+1))),
      min (m*d+s) (J.card*H+S.card*H)≤finrank ℂ ↥(J.sup R ⊔ S.sup T)) :
    ∃ (C:Fin m→Submodule ℂ V) (q:V→ₗ[ℂ](Fin s→ℂ)),
      (∀i,C i≤R i) ∧ (∀i,finrank ℂ (C i)=d) ∧
      (∀f:Fin m→V,(∀i,f i∈C i)→(∑i,f i)=0→∀i,f i=0) ∧
      (∀i,∀v∈C i,q v=0) ∧ (∀i,(q.domRestrict (T i)).range=⊤) := by
  classical
  let P:=Fin (m+1)
  let I:Type:=(Fin m × Fin d) ⊕ (P × Fin s)
  let D:I→Submodule ℂ V:=Sum.elim (R ∘ Prod.fst) (T ∘ Prod.fst)
  let S (i:P):Finset I:=Finset.univ.disjSum ({i} ×ˢ Finset.univ)
  have hall (i:P) (J:Finset I) (sub:J⊆S i):
      J.card+finrank ℂ (⊥:Submodule ℂ V)≤finrank ℂ ↥((⊥:Submodule ℂ V)⊔J.sup D):=by
    simp only [finrank_bot,add_zero]
    let A:=J.toLeft.image Prod.fst
    let B:=J.toRight.image Prod.fst
    have inc:A.sup R ⊔ B.sup T ≤ J.sup D:=by
      apply sup_le
      · apply Finset.sup_le
        intro k h
        obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
        exact Finset.le_sup (f:=D) (Finset.mem_toLeft.mp hx)
      · apply Finset.sup_le
        intro k h
        obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
        exact Finset.le_sup (f:=D) (Finset.mem_toRight.mp hx)
    have lo:J.card≤m*d+s:=by
      apply (Finset.card_le_card sub).trans
      unfold S
      rw [Finset.card_disjSum,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
        Finset.card_product,Finset.card_singleton,one_mul,Finset.card_univ,Fintype.card_fin]
    have le:J.card≤A.card*H+B.card*H:=by
      have cont:J ⊆ (A ×ˢ (Finset.univ:Finset (Fin d))).disjSum
                    (B ×ˢ (Finset.univ:Finset (Fin s))):=by
        rintro (x|x) hx
        · exact Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_toLeft.mpr hx),Finset.mem_univ _⟩)
        exact Finset.inr_mem_disjSum.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_toRight.mpr hx),Finset.mem_univ _⟩)
      have u:=Finset.card_le_card cont
      rw [Finset.card_disjSum,Finset.card_product,Finset.card_product,Finset.card_univ,
        Finset.card_univ,Fintype.card_fin,Fintype.card_fin] at u
      exact u.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ (sd.trans hd)))
    exact (le_min lo le).trans ((uniform A B).trans (Submodule.finrank_mono (inc.trans le_sup_right)))
  obtain ⟨v,inside,li⟩:=senderSelect43 D (fun _=>⊥) S hall
  let z (k:Fin m × Fin d):=v (.inl k)
  let y (i:P) (l:Fin s):=v (.inr (i,l))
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
    have eq:Sum.elim z (y i)=(fun k:↥(S i)=>v k.val) ∘ f:=by
      funext k;cases k<;>rfl
    rw[eq]
    apply LinearIndependent.of_comp (⊥:Submodule ℂ V).mkQ
    exact (li i).comp f inj
  have iz:LinearIndependent ℂ z:=(both 0).comp Sum.inl Sum.inl_injective
  let L:=Submodule.span ℂ (Set.range z)
  have size:finrank ℂ L=m*d:=by
    simpa only [Fintype.card_prod,Fintype.card_fin] using finrank_span_eq_card iz
  let e:(V ⧸ L)≃ₗ[ℂ](Fin s→ℂ):=LinearEquiv.ofFinrankEq _ _
    (by have :=L.finrank_quotient_add_finrank;rw [finrank_pi,Fintype.card_fin];omega)
  let q:=e.toLinearMap.comp L.mkQ
  let C (i:Fin m):=Submodule.span ℂ (Set.range (fun l=>z (i,l)))
  refine ⟨C,q,?_,?_,?_,?_,?_⟩
  · intro i
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact inside (.inl (i,k))
  · intro i
    have il:LinearIndependent ℂ (fun k=>z (i,k)):=iz.comp (Prod.mk i) (fun _ _ h=>congrArg Prod.snd h)
    simpa only [Fintype.card_fin] using finrank_span_eq_card il
  · intro f hm hs
    choose c hc using fun i=>(Submodule.mem_span_range_iff_exists_fun ℂ).mp (hm i)
    have zero:(∑k:Fin m × Fin d,c k.1 k.2 • z k)=0:=by
      rw[Fintype.sum_prod_type];simp_rw[hc];exact hs
    have dead:=Fintype.linearIndependent_iff.mp iz (fun k=>c k.1 k.2) zero
    intro i
    have ci (j):c i j=0:=dead (i,j)
    rw [←hc i];simp[ci]
  · intro i v hv
    have inc:C i≤L:=Submodule.span_mono (by rintro _ ⟨k,rfl⟩;exact ⟨(i,k),rfl⟩)
    change e (L.mkQ v)=0
    rw [show L.mkQ v=0 from (Submodule.Quotient.mk_eq_zero _).mpr (inc hv),map_zero]
  intro i
  have cover:L⊔T i=⊤:=by
    have ne:Nonempty ((Fin m × Fin d)⊕Fin s):=⟨.inr ⟨0,sp⟩⟩
    have top:=(both i).span_eq_top_of_card_eq_finrank (by
      rw[Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,dim])
    apply top_unique
    rw [←top]
    apply Submodule.span_le.mpr
    rintro _ ⟨k|l,rfl⟩
    · exact (show L≤L⊔T i from le_sup_left) (Submodule.subset_span (Set.mem_range_self k))
    exact (show T i≤L⊔T i from le_sup_right) (inside (.inr (i,l)))
  have eq:(L.mkQ.domRestrict (T i)).range=⊤:=by
    rw[LinearMap.range_domRestrict];exact (L.map_mkQ_eq_top _).mpr cover
  apply LinearMap.range_eq_top.mpr
  intro b
  obtain ⟨x,rfl⟩:=e.surjective b
  obtain ⟨y,rfl⟩:=LinearMap.range_eq_top.mp eq x
  exact ⟨y,rfl⟩

#print axioms reserve1000
end RectangularH3.U2Sector40
