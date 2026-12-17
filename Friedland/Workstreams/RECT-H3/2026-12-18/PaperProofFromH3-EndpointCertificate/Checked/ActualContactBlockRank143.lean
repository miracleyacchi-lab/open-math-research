import ActualContactRank143

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c : ℕ}

/-- Projection of the literal augmented block kernel leaves the
restricted Hessian radical. The projection fibre is ker Dᵀ. -/
theorem actualAffineBlockNullity143 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (t : Fin r) :
    finrank ℂ (radical z T t) + (block z T t).rank =
      a+b+(pairD z T t).rank := by
  let H := pairH z T t
  let D := pairD z T t
  let M := block z T t
  let K := LinearMap.ker M.mulVecLin
  let E := LinearMap.ker Dᵀ.mulVecLin
  let P : K →ₗ[ℂ] (PairIndex a b → ℂ) :=
    { toFun := fun x q => x.val (.inl q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : LinearMap.range P = radical z T t := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      apply (project_radical H D _).mp
      refine ⟨fun j => v.val (.inr j),?_⟩
      have h : Sum.elim (P v) (fun j => v.val (.inr j)) = v.val := by
        funext j
        cases j <;> rfl
      rw [h]
      exact LinearMap.mem_ker.mp v.property
    · intro h
      obtain ⟨v,hv⟩ := (project_radical H D u).mpr h
      exact ⟨⟨Sum.elim u v,LinearMap.mem_ker.mpr hv⟩,rfl⟩
  have blockZero (v : Fin c → ℂ) :
      M *ᵥ (Sum.elim 0 v) = Sum.elim (Dᵀ *ᵥ v) 0 := by
    change (fromBlocks H Dᵀ D 0) *ᵥ (Sum.elim 0 v) = _
    rw [fromBlocks_mulVec]
    simp
  let J : E →ₗ[ℂ] K :=
    { toFun := fun v => ⟨Sum.elim 0 v.val, LinearMap.mem_ker.mpr (by
        change M *ᵥ (Sum.elim 0 v.val) = 0
        have hv : Dᵀ *ᵥ v.val = 0 := LinearMap.mem_ker.mp v.property
        rw [blockZero,hv]
        funext j
        cases j <;> simp)⟩
      map_add' := fun u v => Subtype.ext (by funext j; cases j <;> simp)
      map_smul' := fun q v => Subtype.ext (by funext j; cases j <;> simp) }
  have hJ : Function.Injective J := by
    intro u v he
    apply Subtype.ext
    funext j
    exact congrFun (congrArg Subtype.val he) (.inr j)
  have hker : LinearMap.range J = LinearMap.ker P := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      exact LinearMap.mem_ker.mpr rfl
    · intro hu
      have hp := LinearMap.mem_ker.mp hu
      let v : Fin c → ℂ := fun j => u.val (.inr j)
      have he : Sum.elim (0 : PairIndex a b → ℂ) v = u.val := by
        funext j
        cases j with
        | inl q => exact (congrFun hp q).symm
        | inr q => rfl
      have hz : Dᵀ *ᵥ v = 0 := by
        have hm : M *ᵥ (Sum.elim 0 v) = 0 := by
          rw [he]
          exact LinearMap.mem_ker.mp u.property
        rw [blockZero] at hm
        exact funext (fun q => congrFun hm (.inl q))
      exact ⟨⟨v,LinearMap.mem_ker.mpr hz⟩,Subtype.ext he⟩
  have hj := J.finrank_range_add_finrank_ker
  rw [hker,LinearMap.ker_eq_bot.mpr hJ,finrank_bot,add_zero] at hj
  have hf := P.finrank_range_add_finrank_ker
  rw [hr,hj] at hf
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  have he := Dᵀ.mulVecLin.finrank_range_add_finrank_ker
  change Dᵀ.rank + finrank ℂ E = _ at he
  rw [Matrix.rank_transpose,show finrank ℂ (Fin c → ℂ) = c by simp] at he
  change M.rank + finrank ℂ K = _ at hm
  rw [show finrank ℂ (PairIndex a b ⊕ Fin c → ℂ) = a+b+c by simp] at hm
  change finrank ℂ (radical z T t) + M.rank = a+b+D.rank
  omega

/-- Rank-computable signed version using two literal polynomial matrices. -/
theorem actualProjectedBlockRank143 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (t : Fin r) (hT : IsConormal133 z T)
    (hx : xAt z t ≠ 0) (hy : yAt z t ≠ 0)
    (htran : LinearMap.range (pairLift (xAt z t) (yAt z t)) ⊓ allRadials z =
      span ℂ {radial (xAt z t) (yAt z t)}) :
    finrank ℂ (ProjectedContact133 z T t) + (block z T t).rank + 2 =
      a+b+(pairD z T t).rank := by
  have hb := actualAffineBlockNullity143 z T t
  have hrad := radical_dimension z T hT t hx hy (allRadials z) htran
  change finrank ℂ (ProjectedContact133 z T t) + 2 = _ at hrad
  omega

#print axioms actualProjectedBlockRank143
end
end RectangularH3.FortyEight.Mixed
