import ProjectiveCoflagJoin140

/-! Exact SUPPORT and stopped-kernel rank readouts for the same marked
radial quotient. The support defined by the literal orthogonal is exactly
the span of descended columns; the stopped kernel dimension is the
codimension of the literal projective tangent inside the third space,
plus its true horizontal dimension. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] in
private theorem transpose_eval140 {J U : Type*} [Fintype J] [Fintype U]
    (L : Matrix U J K) (u : U → K) (v : J → K) :
    (L.transpose *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (L *ᵥ v) := by
  classical
  rw [dotProduct_mulVec]
  congr 1
  funext j
  change (∑ i, L i j*u i) = ∑ i, u i*L i j
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem support_orthogonal_eq_kernel140 (f : Matrix ((A × B) × C) Unit K) :
    pairSupportPerp139 f = LinearMap.ker (conormalMatrix139 f).transpose.mulVecLin := by
  classical
  ext w
  simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  constructor
  · intro hw
    funext j
    have h := hw ((Pi.single j (1:K)) : C → K)
    rw [← transpose_eval140] at h
    simpa [dotProduct,Pi.single_apply,mul_ite] using h
  · intro hw e
    rw [← transpose_eval140,hw,zero_dotProduct]

def quotientSupportEval140 (R : Submodule K (A × B → K))
    (f : Matrix ((A × B) × C) Unit K) (hR : R ≤ pairSupportPerp139 f) :
    ((A × B → K) ⧸ R) →ₗ[K] (C → K) :=
  R.liftQ (conormalMatrix139 f).transpose.mulVecLin
    ((support_orthogonal_eq_kernel140 f) ▸ hR)

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem quotient_support_kernel140 (R : Submodule K (A × B → K))
    (f : Matrix ((A × B) × C) Unit K) (hR : R ≤ pairSupportPerp139 f) :
    LinearMap.ker (quotientSupportEval140 R f hR) = (pairSupportPerp139 f).map R.mkQ := by
  classical
  have hc := Submodule.ker_liftQ (p:=R) (f:=(conormalMatrix139 f).transpose.mulVecLin)
    (h:=((support_orthogonal_eq_kernel140 f) ▸ hR))
  exact hc.trans (congrArg (Submodule.map R.mkQ) (support_orthogonal_eq_kernel140 f).symm)

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem dotDual_surjective_pack140 {J : Type*} [Fintype J] :
    Function.Surjective (dotDual139 (K:=K) (J:=J)) := by
  classical
  intro g
  refine ⟨fun j => g (Pi.single j (1:K)), ?_⟩
  apply LinearMap.ext
  intro v
  change (fun j => g (Pi.single j (1:K))) ⬝ᵥ v = g v
  have hv : ∑ i, v i • Pi.single i (1:K) = v := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply, mul_ite]
  conv_rhs => rw [← hv,map_sum]
  simp only [map_smul,dotProduct,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem actual_quotient_support_columns140 (R : Submodule K (A × B → K))
    (f : Matrix ((A × B) × C) Unit K) (hR : R ≤ pairSupportPerp139 f) :
    let P := ((pairSupportPerp139 f).map R.mkQ).dualAnnihilator
    let q := quotientSupportEval140 R f hR
    (P : Set (Module.Dual K ((A × B → K) ⧸ R))) =
      Set.range (fun e : C → K => (dotDual139 e).comp q) := by
  classical
  dsimp only
  rw [← quotient_support_kernel140 R f hR,← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  ext g
  constructor
  · intro hg
    obtain ⟨u,hu⟩ := hg
    obtain ⟨e,he⟩ := dotDual_surjective_pack140 (J:=C) u
    refine ⟨e,?_⟩
    change (dotDual139 e).comp (quotientSupportEval140 R f hR)=g
    rw [he]
    exact hu
  · rintro ⟨e,rfl⟩
    exact LinearMap.mem_range_self _ (dotDual139 e)

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem actual_quotient_support_rank140 (R : Submodule K (A × B → K))
    (f : Matrix ((A × B) × C) Unit K) (hR : R ≤ pairSupportPerp139 f) :
    finrank K ((pairSupportPerp139 f).map R.mkQ).dualAnnihilator =
       (conormalMatrix139 f).rank := by
  classical
  let q := quotientSupportEval140 R f hR
  have hQ : q.comp R.mkQ = (conormalMatrix139 f).transpose.mulVecLin := rfl
  have hr := congrArg LinearMap.range hQ
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr R.mkQ_surjective,Submodule.map_top] at hr
  rw [← quotient_support_kernel140 R f hR,← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.finrank_range_dualMap_eq_finrank_range]
  change finrank K (LinearMap.range q) = _
  rw [hr,← Matrix.rank,Matrix.rank_transpose]

omit [Infinite K] in
private theorem dim_map_add_inf_kernel140 {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (q : V →ₗ[K] W) (T : Submodule K V) :
    finrank K (T.map q) + finrank K ((T ⊓ LinearMap.ker q):Submodule K V) = finrank K T := by
  have hf := (q.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at hf
  have hEq : finrank K ((LinearMap.ker q).comap T.subtype) =
       finrank K ((T ⊓ LinearMap.ker q):Submodule K V) := by
    have h : ((T ⊓ LinearMap.ker q).comap T.subtype) =
        (LinearMap.ker q).comap T.subtype := by
      ext p
      simp only [Submodule.mem_comap,Submodule.mem_inf,Submodule.subtype_apply]
      exact ⟨And.right,fun hp => ⟨p.property,hp⟩⟩
    rw [← h]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  rwa [hEq] at hf

omit [Infinite K] [DecidableEq C] in
theorem stopped_kernel_dimension140 (R : Submodule K (A × B → K))
    (f : Matrix ((A × B) × C) Unit K) (hR : R ≤ pairSupportPerp139 f)
    (x : A → K) (y : B → K) :
    let T := (LinearMap.range (markerTest140 x y).transpose.mulVecLin).map R.mkQ
    let Pflat := (pairSupportPerp139 f).map R.mkQ
    let B_i : Submodule K ((A × B → K) ⧸ R) := T ⊓ Pflat
    finrank K (LinearMap.ker (markerTest140 x y*conormalMatrix139 f).mulVecLin) +
        finrank K T = Fintype.card C + finrank K B_i := by
  classical
  dsimp only
  let L := markerTest140 x y
  let Q := conormalMatrix139 f
  let q := quotientSupportEval140 R f hR
  let T := (LinearMap.range L.transpose.mulVecLin).map R.mkQ
  have hQ : q.comp R.mkQ = Q.transpose.mulVecLin := rfl
  have hh : (L*Q).rank = finrank K (T.map q) := by
    rw [← Matrix.rank_transpose,Matrix.transpose_mul,Matrix.rank,Matrix.mulVecLin_mul,
      ← hQ,LinearMap.range_comp,Submodule.map_comp]
  have hn := (L*Q).mulVecLin.finrank_range_add_finrank_ker
  change (L*Q).rank + finrank K (LinearMap.ker (L*Q).mulVecLin) =
    finrank K (C → K) at hn
  rw [Module.finrank_fintype_fun_eq_card,hh] at hn
  have hm := dim_map_add_inf_kernel140 q T
  change finrank K (T.map q) +
      finrank K ((T ⊓ LinearMap.ker (quotientSupportEval140 R f hR)):Submodule K ((A × B → K) ⧸ R)) =
      finrank K T at hm
  rw [quotient_support_kernel140] at hm
  change finrank K (LinearMap.ker (L*Q).mulVecLin) + finrank K T =
    Fintype.card C + finrank K ((T ⊓ (pairSupportPerp139 f).map R.mkQ):Submodule K ((A × B → K) ⧸ R))
  omega

#print axioms actual_quotient_support_columns140
#print axioms actual_quotient_support_rank140
#print axioms stopped_kernel_dimension140
end
end RectangularH3.Projective
