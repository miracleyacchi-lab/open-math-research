import Avoid971
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 64000

theorem extra972 {E R I L:Type} [Fintype E] [Fintype R] [Fintype L]
    (R0:Matrix E R ℂ) (T:I→Matrix E L ℂ)
    (old:Basis (Fin (finrank ℂ (range R0.mulVecLin))) ℂ (range R0.mulVecLin))
    (o:Fin (finrank ℂ (range R0.mulVecLin))→I)
    (ho:∀j,(old j).val∈range (T (o j)).mulVecLin)
    (i:I) (live:∃u:range R0.mulVecLin,u≠0 ∧ u.val∈range (T i).mulVecLin)
    (V U : Submodule ℂ (ker R0ᵀ.mulVecLin)) (vu:V≤U)
    (x:ker R0ᵀ.mulVecLin) (hx:x∈U)
    (hit:x.val∈ker (T i)ᵀ.mulVecLin) (miss:x∉V) :
    let Φ:=paperOwnerEvalSpan2135 R0 T
    finrank ℂ (Φ⊓paperPhiFlagP60 R0 V : Submodule ℂ _) <
    finrank ℂ (Φ⊓paperPhiFlagP60 R0 U : Submodule ℂ _) := by
  classical
  obtain ⟨y,yn,ym⟩:=live
  let v (_:Unit):=y
  have ind:LinearIndependent ℂ v:=linearIndependent_unique_iff.mpr yn
  obtain ⟨b,g,P,card,owned,mem,_⟩:=paper_refill_with_real_owners_p60 old v ind (fun _:Unit=>i)
    id o (fun t z=>z.val∈range (T t).mulVecLin) (fun _=>ym) ho
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0<P.card by rw [card];decide)
  have gj:g j=i:=(mem j hj).choose_spec
  have next:=paper_true_owner_rows_drop_p60 R0 T b g owned U V vu
  let C (j:Fin (finrank ℂ (range R0.mulVecLin))):=(ker (T (g j))ᵀ.mulVecLin).comap (ker R0ᵀ.mulVecLin).subtype
  have str:V⊓C j<U⊓C j:=by
    refine lt_of_le_not_ge (inf_le_inf_right _ vu) (fun le=>miss (le (show x∈U⊓C j from ⟨hx,?_⟩)).1)
    unfold C
    rw [gj]
    exact hit
  have pos:0<∑j,(finrank ℂ (U⊓C j : Submodule ℂ _) - finrank ℂ (V⊓C j : Submodule ℂ _)) :=
    Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨j,Finset.mem_univ _,Nat.sub_pos_of_lt
      (Submodule.finrank_lt_finrank_of_lt str)⟩
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_left pos) next

theorem strict972 {E R I L:Type} [Fintype E] [Fintype R] [Fintype L] [Fintype I]
    (R0:Matrix E R ℂ) (T:I→Matrix E L ℂ)
    (old:Basis (Fin (finrank ℂ (range R0.mulVecLin))) ℂ (range R0.mulVecLin))
    (o:Fin (finrank ℂ (range R0.mulVecLin))→I)
    (ho:∀j,(old j).val∈range (T (o j)).mulVecLin)
    (live:∀i,∃u:range R0.mulVecLin,u≠0 ∧ u.val∈range (T i).mulVecLin)
    (a:I) (ne:∀j,o j≠a) (sz:Fintype.card I=3466)
    (sm:finrank ℂ (range R0.mulVecLin)=18)
    (p:finrank ℂ (ker R0ᵀ.mulVecLin)=1727) (d:ℕ) (large:100≤d) :
    let C (i:I):=(ker (T i)ᵀ.mulVecLin).comap (ker R0ᵀ.mulVecLin).subtype
    let Φ:=paperOwnerEvalSpan2135 R0 T
    (∀i,finrank ℂ (C i)=1511) →
    (∀i,i≠a→finrank ℂ (C i)-finrank ℂ (C a⊓C i : Submodule ℂ _)=d) →
    (∀(S:Finset I),a∉S → ∀W:Submodule ℂ (ker R0ᵀ.mulVecLin),(∀i∈S,W≤C a⊔C i) →
       finrank ℂ W+min 216 S.card≤finrank ℂ (ker R0ᵀ.mulVecLin)) →
    d*finrank ℂ (range R0.mulVecLin)+finrank ℂ (Φ⊓paperPhiFlagP60 R0 (C a) : Submodule ℂ _) <
      finrank ℂ (Φ⊓paperPhiFlagP60 R0 ⊤ : Submodule ℂ _) := by
  classical
  intro C Φ size rank loss
  obtain ⟨i,_,x,hx,nx,out⟩:=avoid971 C a o ne sz (by rwa [Fintype.card_fin]) p size d large rank loss
  let U:=C a⊔ℂ ∙ x
  have extra:=extra972 R0 T old o ho i (live i) (C a) U le_sup_left x
    ((show ℂ ∙ x≤U from le_sup_right) (Submodule.mem_span_singleton_self x)) hx nx
  have drop:=paper_true_owner_rows_drop_p60 R0 T old o ho ⊤ U le_top
  have eq(j:Fin (finrank ℂ (range R0.mulVecLin))):
      finrank ℂ (⊤⊓C (o j) : Submodule ℂ _)-finrank ℂ (U⊓C (o j) : Submodule ℂ _)=d:=by
    rw [top_inf_eq,line971 _ _ _ (out j)]
    exact rank _ (ne j)
  have sum:(∑j,(finrank ℂ (⊤⊓C (o j) : Submodule ℂ _)-finrank ℂ (U⊓C (o j) : Submodule ℂ _)))=
      d*finrank ℂ (range R0.mulVecLin):=by
    rw [Finset.sum_congr rfl (fun j _=>eq j),Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  rw [←sum]
  exact lt_of_lt_of_le (Nat.add_lt_add_left extra _) drop
#print axioms strict972
end
end RectangularH3.PaperPencil
