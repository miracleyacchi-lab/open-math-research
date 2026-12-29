import Upper957
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 64000
variable {X I J:Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
omit [FiniteDimensional ℂ X] in
theorem line971 (V U:Submodule ℂ X) (x:X) (out:x∉V⊔U) :
    (V⊔ℂ ∙ x)⊓U=V⊓U := by
  apply le_antisymm _ (inf_le_inf_right _ le_sup_left)
  intro y hy
  obtain ⟨v,hv,t,ht,eq⟩:=Submodule.mem_sup.mp hy.1
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp ht
  refine ⟨?_,hy.2⟩
  by_cases hc:c=0
  · rw [hc,zero_smul,add_zero] at eq
    rwa [←eq]
  exfalso
  apply out
  apply (Submodule.smul_mem_iff _ hc).mp
  exact Submodule.mem_sup.mpr ⟨-v,V.neg_mem hv,y,hy.2,by rw [←eq,neg_add_cancel_left]⟩

theorem avoid971 [Fintype I] [Fintype J] (C:I→Submodule ℂ X) (a:I) (o:J→I)
    (ne:∀j,o j≠a) (sz:Fintype.card I=3466) (sm:Fintype.card J=18)
    (p:finrank ℂ X=1727) (size:∀i,finrank ℂ (C i)=1511)
    (d:ℕ) (large:100≤d)
    (rank:∀i,i≠a→finrank ℂ (C i)-finrank ℂ (C a⊓C i : Submodule ℂ _)=d)
    (loss:∀(S:Finset I),a∉S → ∀W:Submodule ℂ X,(∀i∈S,W≤C a⊔C i) →
       finrank ℂ W+min 216 S.card≤finrank ℂ X) :
    ∃ i, i≠a ∧ ∃ x∈C i,x∉C a ∧ ∀ j,x∉C a⊔C (o j) := by
  classical
  let W(i:I):=C a⊔C i
  have dim (i:I) (f:i≠a) : finrank ℂ (W i)=1511+d:=by
    have e:=Submodule.finrank_sup_add_finrank_inf_eq (C a) (C i)
    have :=rank i f
    have h:=Submodule.finrank_mono (inf_le_right : C a⊓C i≤C i)
    unfold W
    have:=size a
    have:=size i
    omega
  let Jset (j:J):=Finset.univ.filter fun i=>i≠a ∧ W (o j)≤W i
  have upper (j:J) : (Jset j).card≤116:=by
    have e:=loss (Jset j) (by simp [Jset]) (W (o j)) (fun i hi=>(Finset.mem_filter.mp hi).2.2)
    have :=dim (o j) (ne j)
    omega
  let T:=Finset.univ.biUnion Jset
  have h:T.card≤18*116:=by
    apply (Finset.card_biUnion_le).trans
    have e:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>upper j)
    simpa only [Finset.sum_const,Finset.card_univ,sm,smul_eq_mul] using e
  obtain ⟨i,hi⟩ : ∃i:I,i∉insert a T:=by
    by_contra! no
    have q:=Finset.card_le_card (show Finset.univ⊆insert a T from fun x _=>no x)
    rw [Finset.card_univ,sz] at q
    have:=Finset.card_insert_le a T;omega
  rw [Finset.mem_insert,not_or] at hi
  refine ⟨i,hi.1,?_⟩
  have proper (j:J): (W (o j)).comap (C i).subtype≠⊤:=by
    intro eq
    have le:W i≤W (o j):=sup_le le_sup_left (by
      intro y hy
      have f : (⟨y,hy⟩:C i)∈(W (o j)).comap (C i).subtype:=by rw [eq];trivial
      exact f)
    have rev:W (o j)≤W i:=by
      by_contra h
      have :=Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le h)
      rw [dim i hi.1,dim _ (ne j)] at this
      exact lt_irrefl _ this
    exact hi.2 (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.1,rev⟩⟩)
  obtain ⟨x,nx⟩:=Submodule.exists_forall_notMem_of_forall_ne_top _ proper
  obtain ⟨j⟩:=Fintype.card_pos_iff.mp (by omega:0<Fintype.card J)
  exact ⟨x,x.property,fun g=>nx j (show x.val∈W (o j) from (show C a≤W (o j) from le_sup_left) g),nx⟩
#print axioms avoid971
end
end RectangularH3.PaperPencil
