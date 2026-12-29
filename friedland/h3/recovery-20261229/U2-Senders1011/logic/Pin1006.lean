import Install999
open Module
noncomputable section
namespace RectangularH3.U2Sector40
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {V P:Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fintype P] [DecidableEq P]

theorem installVar1006 {t z:ℕ} (T B:P→Submodule ℂ V)
    (sub:∀i,B i≤T i)
    (U:Submodule ℂ (P→V)) (rank:finrank ℂ U=t) (tp:0<t)
    (src:∀f,f∈U ↔ (∀i,f i∈B i) ∧ (∑i,f i)=0)
    (nz:∀x:U,∀i,x.val i=0→x=0) (other:∀i:P,∃p:P,p≠i)
    (j:Fin (t+z)↪P) (q:V→ₗ[ℂ](Fin (z+1)→ℂ))
    (full:∀i,(q.domRestrict (T (j i))).range=⊤)
    (cover:((Finset.univ.image j)ᶜ).sup T=⊤) :
    ∃ (W:P→Submodule ℂ V) (A:P→U→ₗ[ℂ]V),
      (∀i,W i≤T i) ∧ (∀i,finrank ℂ (W i)=finrank ℂ (B i)) ∧
      (∀f:P→V,(∀i,f i∈W i)→(∑i,f i)=0 → ∃u:U,∀i,f i=A i u) ∧
      Function.Injective (border49 z (fun i=>q.comp (A (j i)))) := by
  classical
  obtain ⟨D,test⟩:=rankOne49 tp rank z
  obtain ⟨F,mem,total,values⟩:=compensate997 T j q full cover D
  let E (i:P):U→ₗ[ℂ]V:=(LinearMap.proj i).domRestrict U
  have ie (i:P):Function.Injective (E i):=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun x h=>nz x i h))
  choose K hk using fun i=>LinearMap.exists_leftInverse_of_injective (E i)
    (LinearMap.ker_eq_bot.mpr (ie i))
  let H (i:P):= (F i).comp (K i)
  have eval (i:P) (u:U):H i (u.val i)=F i u:=by
    have eq:K i (u.val i)=u:=DFunLike.congr_fun (hk i) u
    change F i (K i (u.val i))=_
    rw[eq]
  have on (u:U):(∑i,H i (u.val i))=0:=by simp_rw[eval];exact total u
  let C:=border49 z (fun i=>q.comp (E (j i)))
  obtain ⟨c,good,ker⟩:=moving998 B U src H on C (border49 z D) test
  let G (i:P):V→ₗ[ℂ]V:=c.1 • LinearMap.id + c.2 • H i
  let W (i:P):=(B i).map (G i)
  let A (i:P):=(G i).comp (E i)
  refine ⟨W,A,?_,?_,?_,?_⟩
  · rintro i _ ⟨v,hv,rfl⟩
    exact (T i).add_mem ((T i).smul_mem _ (sub i hv))
      ((T i).smul_mem _ (mem i (K i v)))
  · intro i
    have inj:Function.Injective ((G i).domRestrict (B i)):=by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      let f:P→V:=Pi.single i v.val
      have fi:f i=v.val:=Pi.single_eq_same ..
      have fk (k:P) (ne:k≠i):f k=0:=by unfold f;rw[Pi.single_eq_of_ne ne]
      have sum:(∑k,G k (f k))=0:=by
        rw[Finset.sum_eq_single i]
        · rw[fi];exact hv
        · intro k _ ne;rw[fk k ne,map_zero]
        · simp
      have hu:f∈U:=ker f (fun k=>by
        by_cases h:k=i
        · subst k;rw[fi];exact v.property
        rw[fk k h];exact (B k).zero_mem) sum
      obtain ⟨p,hp⟩:=other i
      have eq:f=0:=congrArg (fun x:U=>x.val) (nz ⟨f,hu⟩ p (fk p hp))
      exact Subtype.ext (fi.symm.trans (congrFun eq i))
    unfold W
    rw [←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj]
  · intro f hf sum
    choose v inside hv using fun i=>show ∃v∈B i,G i v=f i from hf i
    have h:(∑i,G i (v i))=0:=by simp_rw[hv];exact sum
    exact ⟨⟨v,ker v inside h⟩,fun i=>(hv i).symm⟩
  · have eq (i) (u:U):q (A (j i) u)=c.1 • q (E (j i) u)+c.2 • D i u:=by
      change q (c.1 • E (j i) u+c.2 • H (j i) (u.val (j i)))=_
      rw[eval,map_add,map_smul,map_smul]
      have h:q (F (j i) u)=D i u:=DFunLike.congr_fun (values i) u
      rw[h]
    have same:border49 z (fun i=>q.comp (A (j i)))=c.1 • C+c.2 • border49 z D:=by
      apply LinearMap.ext
      intro f;funext J
      simp only [border49,C,LinearMap.coe_mk,AddHom.coe_mk,
        LinearMap.add_apply,LinearMap.smul_apply,Pi.smul_apply,Pi.add_apply,LinearMap.comp_apply,
        eq,smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_comm _ c.1,smul_comm _ c.2]
    rw[same]
    exact good

/-- Keep one entry fixed. Restrict it first to the subspace selected by
the private receivers. There is no need to move or compensate at this point. -/
theorem pin1006 {t z d:ℕ} (T B:P→Submodule ℂ V)
    (sub:∀i,B i≤T i) (dim:∀i,finrank ℂ (B i)=d)
    (pt:P) (D:Submodule ℂ V) (U:Submodule ℂ (P→V)) (rank:finrank ℂ U=t) (tp:0<t)
    (src:∀f,f∈U ↔ ((∀i,f i∈B i) ∧ (∑i,f i)=0) ∧ f pt∈D)
    (nz:∀x:U,∀i,x.val i=0→x=0) (other:∀i:P,∃p:P,p≠i)
    (j:Fin (t+z)↪P) (skip:∀i,j i≠pt) (q:V→ₗ[ℂ](Fin (z+1)→ℂ))
    (full:∀i,(q.domRestrict (T (j i))).range=⊤)
    (cover:((insert pt (Finset.univ.image j))ᶜ).sup T=⊤) :
    ∃ (W:P→Submodule ℂ V) (A:P→U→ₗ[ℂ]V),
      (∀i,W i≤T i) ∧ (∀i,finrank ℂ (W i)=d) ∧
      (∀f:P→V,(∀i,f i∈W i)→(∑i,f i)=0 → f pt∈D → ∃u:U,∀i,f i=A i u) ∧
      Function.Injective (border49 z (fun i=>q.comp (A (j i)))) := by
  classical
  let O:=B pt⊓D
  let H (i:P):=if i=pt then O else T i
  let C (i:P):=if i=pt then O else B i
  have inc (i:P):C i≤H i:=by
    by_cases h:i=pt
    · simp [C,H,h]
    simpa [C,H,h] using sub i
  have eq (f:P→V): f∈U ↔ (∀i,f i∈C i) ∧ (∑i,f i)=0:=by
    rw [src]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨fun i=>?_,b⟩
      by_cases h:i=pt
      · subst i
        rw [show C pt=O from if_pos rfl]
        exact ⟨a pt,c⟩
      rw [show C i=B i from if_neg h]
      exact a i
    rintro ⟨a,b⟩
    have cp:f pt∈O:=by simpa [C] using a pt
    refine ⟨⟨fun i=>?_,b⟩,cp.2⟩
    by_cases h:i=pt
    · subst i;exact cp.1
    simpa [C,h] using a i
  have cov:((Finset.univ.image j)ᶜ).sup H=⊤:=by
    apply top_unique
    rw [←cover]
    apply Finset.sup_le
    intro i hi
    have h:=Finset.mem_compl.mp hi
    have ne:i≠pt:=fun e=>h (Finset.mem_insert.mpr (.inl e))
    have rest:i∈(Finset.univ.image j)ᶜ:=Finset.mem_compl.mpr (fun g=>h (Finset.mem_insert.mpr (.inr g)))
    rw [←show H i=T i from if_neg ne]
    exact Finset.le_sup rest
  have hf (i):(q.domRestrict (H (j i))).range=⊤:=by
    rw [show H (j i)=T (j i) from if_neg (skip i)]
    exact full i
  obtain ⟨W,A,wi,wr,read,test⟩:=installVar1006 H C inc U rank tp eq nz other j q hf cov
  have same:W pt=O:=by
    apply Submodule.eq_of_le_of_finrank_eq
    · simpa [H] using wi pt
    rw [wr,show C pt=O from if_pos rfl]
  let Z (i:P):=if i=pt then B i else W i
  refine ⟨Z,A,?_,?_,?_,test⟩
  · intro i
    by_cases h:i=pt
    · simpa [Z,h] using sub pt
    simpa [H,Z,h] using wi i
  · intro i
    by_cases h:i=pt
    · rw [show Z i=B i from if_pos h,dim]
    rw [show Z i=W i from if_neg h,wr,show C i=B i from if_neg h,dim]
  · intro f mem tot keep
    apply read _ _ tot
    intro i
    by_cases h:i=pt
    · subst i
      rw[same]
      exact ⟨by simpa [Z] using mem pt,keep⟩
    simpa [Z,h] using mem i
#print axioms pin1006
end RectangularH3.U2Sector40
