import Upper957
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 64000
local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by
  unfold MarkPairArm
  infer_instance
theorem cross969 {a b r e n w k:ℕ} {O:Type}
    (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin e) ℂ) (M:Matrix (Fin e) (Fin r) ℂ)
    (R:Matrix (Fin e) (Fin n) ℂ)
    (lift:N*M=paperLiteralSupport1550 F)
    (flag:flags875 u F k) (ranks:∀i,finrank ℂ (total710 u F i)=w ∧ cell710 u F i i=0)
    (same:range R.mulVecLin=paperPhysicalS2135 (fun i=>Nᵀ*paperRawArms2135 u i) M)
    (i:Fin r) (J:Finset (Fin r)) (miss:i∉J) (len:J.card≤k)
    (W:Submodule ℂ (ker Rᵀ.mulVecLin))
    (sub:∀j∈J,W≤(ker (Nᵀ*paperRawArms2135 u i)ᵀ.mulVecLin).comap (ker Rᵀ.mulVecLin).subtype ⊔
                    (ker (Nᵀ*paperRawArms2135 u j)ᵀ.mulVecLin).comap (ker Rᵀ.mulVecLin).subtype) :
    finrank ℂ W+min w J.card≤finrank ℂ (ker Rᵀ.mulVecLin) := by
  classical
  let Z:=ker Rᵀ.mulVecLin
  let A (j:Fin r):=rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) j
  obtain ⟨p,hp⟩:=listing875 J rfl
  have mem (t:Fin J.card):p t∈J:=by
    have h:p t∈Finset.univ.map p:=Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩
    rwa [hp] at h
  let B:=cross878 u i p
  let D:Z→ₗ[ℂ]((Fin J.card⊕Fin J.card)→ℂ):=(B*N).mulVecLin.comp Z.subtype
  have inc: range M.mulVecLin≤Z:=paper_original_support_in_Z_p60 R _ M same
  have rk:min w J.card≤finrank ℂ (range D):=by
    have q:min w J.card≤(B*(N*M)).rank:=by
      rw [lift,rank878,read875,hp]
      exact grow876 u F flag i (ranks i).1 (ranks i).2 J miss len
    rw [←Matrix.mul_assoc] at q
    refine q.trans (Submodule.finrank_mono ?_)
    rw [Matrix.mulVecLin_mul]
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨M.mulVecLin x,inc ⟨x,rfl⟩⟩,rfl⟩
  let C (i:Fin r):=(ker (Nᵀ*paperRawArms2135 u i)ᵀ.mulVecLin).comap Z.subtype
  have read (i:Fin r) (x:Z) (hx:x∈C i) : A i *ᵥ (N *ᵥ x.val)=0:=by
    change (Nᵀ*paperRawArms2135 u i)ᵀ *ᵥ x.val=0 at hx
    rwa [Matrix.transpose_mul,Matrix.transpose_transpose,←Matrix.mulVec_mulVec] at hx
  have low:W≤ker D:=by
    intro v hv
    change (B*N)*ᵥv.val=0
    rw [←Matrix.mulVec_mulVec]
    funext x
    rcases x with t|t
    · obtain ⟨v1,h1,v2,h2,eq⟩:=Submodule.mem_sup.mp (sub _ (mem t) hv)
      rw [←eq,Submodule.coe_add,Matrix.mulVec_add,Matrix.mulVec_add,Pi.add_apply]
      exact (congrArg₂ (·+·) (ann714 u i (p t) _ (read i v1 h1)).2
        (ann714 u (p t) i _ (read (p t) v2 h2)).1).trans (zero_add _)
    obtain ⟨v1,h1,v2,h2,eq⟩:=Submodule.mem_sup.mp (sub _ (mem t) hv)
    rw [←eq,Submodule.coe_add,Matrix.mulVec_add,Matrix.mulVec_add,Pi.add_apply]
    exact (congrArg₂ (·+·) (ann714 u i (p t) _ (read i v1 h1)).1
      (ann714 u (p t) i _ (read (p t) v2 h2)).2).trans (zero_add _)
  rw [add_comm]
  exact (Nat.add_le_add rk (Submodule.finrank_mono low)).trans_eq D.finrank_range_add_finrank_ker
#print axioms cross969
end
end RectangularH3.PaperPencil
