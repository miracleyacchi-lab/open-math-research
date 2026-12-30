import FBV4PairPhysicalLabelsV4_2039

/- Put any standardized actual local witness into ONE global polynomial
   factor family. The overlap on a same-block pair is the exact actual
   source/receiver equality from the original witness, hence no separate
   radial tuple is introduced. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable (c:Fin 3) (i j:V4BlockIndex c)
local notation "p" => V4PairId c i j
local notation "AE" => v4PairAE c i j
local notation "BS" => v4PairBSrc c i j
local notation "BD" => v4PairBDst c i j
local notation "OS" => v4PairOrdSrc c i j

theorem v4OrdSrc_symm_read (o:BlockOrdinary (v4blockO c) i):
    ((v4PairOrdSrcE c i j).symm o).val=o.val.2.val:=by
  rcases o with ⟨⟨z,n⟩,h⟩
  change z=i at h
  subst z
  rfl
theorem v4OrdDst_symm_read (o:BlockOrdinary (v4blockO c) j):
    ((v4PairOrdDstE c i j).symm o).val=o.val.2.val:=by
  rcases o with ⟨⟨z,n⟩,h⟩
  change z=j at h
  subst z
  rfl

theorem v4BSrc_symm_read (b:BlockColumn (v4blockB c) i):
    ((v4PairBSrcE c i j).symm b).val=((v4BEquiv c).symm b.val).2.val:=by
  obtain ⟨z,rfl⟩:∃z:LBsrc p,v4PairBSrcE c i j z=b:=(v4PairBSrcE c i j).surjective b
  rw [Equiv.symm_apply_apply]
  change z.val=((v4BEquiv c).symm (BS z)).2.val
  rw [v4SrcB_cell]
  rfl
theorem v4BDst_symm_read (b:BlockColumn (v4blockB c) j):
    ((v4PairBDstE c i j).symm b).val=((v4BEquiv c).symm b.val).2.val:=by
  obtain ⟨z,rfl⟩:∃z:LBdst p,v4PairBDstE c i j z=b:=(v4PairBDstE c i j).surjective b
  rw [Equiv.symm_apply_apply]
  change z.val=((v4BEquiv c).symm (BD z)).2.val
  rw [v4DstB_cell]
  rfl

theorem v4_sameBlock_of_same (h:v4lsame p=true):i=j:=by
  have z:=v4pair_same_eq c i j
  rw [h] at z
  exact of_decide_eq_true z.symm

theorem v4_src_dst_B_same (h:v4lsame p=true) (b:LBsrc p) (d:LBdst p) (eq:b.val=d.val):BS b=BD d:=by
  have ij:=v4_sameBlock_of_same c i j h
  subst j
  apply (v4BEquiv c).symm.injective
  rw [v4SrcB_cell,v4DstB_cell]
  apply congrArg (Sigma.mk i)
  exact Fin.ext eq

/-- Actual common factor variable sample for this one ordered pair. -/
theorem v4_pair_sample_lift (D:V4LocalFactors p):
    ∃u:V4Vars c→ℂ,
      (∀o a,MvPolynomial.eval u (v4X c (OS o) (AE a))=D.X o a) ∧
      (∀o b,MvPolynomial.eval u (v4Y c (OS o) (BS b))=D.Y o b) ∧
      (∀o a,MvPolynomial.eval u (v4X c (v4PairOrdDstE c i j o).val (AE a))=D.RX o a) ∧
      (∀o b,MvPolynomial.eval u (v4Y c (v4PairOrdDstE c i j o).val (BD b))=D.RY o b) := by
  classical
  let Xi:BlockOrdinary (v4blockO c) i→V4A c→ℂ:=fun o a=>D.X ((v4PairOrdSrcE c i j).symm o) (AE.symm a)
  let Yi:BlockOrdinary (v4blockO c) i→BlockColumn (v4blockB c) i→ℂ:=
    fun o b=>D.Y ((v4PairOrdSrcE c i j).symm o) ((v4PairBSrcE c i j).symm b)
  let Xj:BlockOrdinary (v4blockO c) j→V4A c→ℂ:=fun o a=>D.RX ((v4PairOrdDstE c i j).symm o) (AE.symm a)
  let Yj:BlockOrdinary (v4blockO c) j→BlockColumn (v4blockB c) j→ℂ:=
    fun o b=>D.RY ((v4PairOrdDstE c i j).symm o) ((v4PairBDstE c i j).symm b)
  have same (o:V4Ordinary c) (hi:v4blockO c o=i) (hj:v4blockO c o=j):v4lsame p=true:=by
    rw [v4pair_same_eq,←hi,←hj]
    simp
  have xSame (o:V4Ordinary c) (hi:v4blockO c o=i) (hj:v4blockO c o=j):Xi ⟨o,hi⟩=Xj ⟨o,hj⟩:=by
    funext a
    have h:=D.sameX ((v4PairOrdSrcE c i j).symm ⟨o,hi⟩) ((v4PairOrdDstE c i j).symm ⟨o,hj⟩)
      ((v4OrdSrc_symm_read c i j ⟨o,hi⟩).trans (v4OrdDst_symm_read c i j ⟨o,hj⟩).symm) (same o hi hj)
    exact congrFun h (AE.symm a)
  have ySame (o:V4Ordinary c) (b:V4B c) (hi:v4blockO c o=i) (hj:v4blockO c o=j)
    (bi:v4blockB c b=i) (bj:v4blockB c b=j):Yi ⟨o,hi⟩ ⟨b,bi⟩=Yj ⟨o,hj⟩ ⟨b,bj⟩:=by
    exact D.sameY _ _ _ _
      ((v4OrdSrc_symm_read c i j ⟨o,hi⟩).trans (v4OrdDst_symm_read c i j ⟨o,hj⟩).symm)
      ((v4BSrc_symm_read c i j ⟨b,bi⟩).trans (v4BDst_symm_read c i j ⟨b,bj⟩).symm) (same o hi hj)
  obtain ⟨u,hx,hy,hxr,hyr⟩:=block_pair_polynomial_lift (v4blockO c) (v4blockB c) i j Xi Yi Xj Yj xSame ySame
  refine ⟨u,?_,?_,?_,?_⟩
  · intro o a
    simpa [v4X,OS,Xi] using hx (v4PairOrdSrcE c i j o) (AE a)
  · intro o b
    simpa [v4Y,OS,BS,Yi] using hy (v4PairOrdSrcE c i j o) (v4PairBSrcE c i j b)
  · intro o a
    simpa [v4X,Xj] using hxr (v4PairOrdDstE c i j o) (AE a)
  · intro o b
    simpa [v4Y,BD,Yj] using hyr (v4PairOrdDstE c i j o) (v4PairBDstE c i j b)

/-- The true target coordinate flattening and its global embedding. -/
noncomputable def v4PairRecvE : LD p≃LA p×LBdst p:=
  Equiv.ofBijective (fun t=>(v4localRecvA p t,v4localRecvB p t)) (by
    generalize pEq:p=q
    fin_cases q <;> decide +kernel)

noncomputable def v4PairTarget (t:LD p):V4A c×V4B c:=
  (AE (v4localRecvA p t),BD (v4localRecvB p t))

theorem v4PairTarget_inj:Function.Injective (v4PairTarget c i j):=by
  intro t t' h
  apply (v4PairRecvE c i j).injective
  exact Prod.ext (AE.injective (congrArg Prod.fst h)) (BD.injective (congrArg Prod.snd h))

noncomputable def v4PairTargetEmbedding:LD p↪V4A c×V4B c:=⟨v4PairTarget c i j,v4PairTarget_inj c i j⟩

/-- One entire actual tagged matrix row slice, not merely a subspace. -/
noncomputable def v4PairRows:LOsrc p×LD p≃TaggedRows (v4RowTag c) (i,j) where
  toFun t:=⟨(OS t.1,v4PairTarget c i j t.2),by
    exact Prod.ext (v4PairOrdSrcE c i j t.1).property
      (v4PairBDstE c i j (v4localRecvB p t.2)).property⟩
  invFun t:=
    ((v4PairOrdSrcE c i j).symm ⟨t.val.1,congrArg Prod.fst t.property⟩,
      (v4PairRecvE c i j).symm (AE.symm t.val.2.1,
        (v4PairBDstE c i j).symm ⟨t.val.2.2,congrArg Prod.snd t.property⟩))
  left_inv:=by
    rintro ⟨o,d⟩
    apply Prod.ext
    · exact (v4PairOrdSrcE c i j).symm_apply_apply o
    · change (v4PairRecvE c i j).symm (AE.symm (AE (v4localRecvA p d)),
          (v4PairBDstE c i j).symm (v4PairBDstE c i j (v4localRecvB p d)))=d
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact (v4PairRecvE c i j).symm_apply_apply d
  right_inv:=by
    intro t
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((v4PairOrdSrcE c i j).apply_symm_apply ⟨t.val.1,congrArg Prod.fst t.property⟩)
    · have e: (v4PairRecvE c i j) ((v4PairRecvE c i j).symm
          (AE.symm t.val.2.1,(v4PairBDstE c i j).symm ⟨t.val.2.2,congrArg Prod.snd t.property⟩))=
          (AE.symm t.val.2.1,(v4PairBDstE c i j).symm ⟨t.val.2.2,congrArg Prod.snd t.property⟩):=Equiv.apply_symm_apply _ _
      apply Prod.ext
      · exact (congrArg AE (congrArg Prod.fst e)).trans (AE.apply_symm_apply _)
      · exact (congrArg BD (congrArg Prod.snd e)).trans
          (congrArg Subtype.val ((v4PairBDstE c i j).apply_symm_apply ⟨t.val.2.2,congrArg Prod.snd t.property⟩))

#print axioms v4_pair_sample_lift
#print axioms v4PairRows
end
end RectangularH3.FBOriginalV24
