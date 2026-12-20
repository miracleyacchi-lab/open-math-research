import SharedSpineSchubertRawPairRankGuard
import SharedSpineNativeNormalReverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- Exact projected pair dimension at the original Schubert mark. No choice
of contact frame or new quotient is involved. -/
theorem actual_pair_and_radial_dimension_of_literal_rank
    {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (i : Fin r) (pa : Fin a) (pb : Fin b)
    (hx : x i pa ≠ 0) (hy : y i pb ≠ 0)
    (hRank : (rawPairNormalConstraint x y i).rank = r + (a-1) + (b-1)) :
    finrank ℂ (radialSpan x y) = r ∧
    finrank ℂ (LinearMap.range
      (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
        (rawPairZeroChart pa pb).subtype)) = (a-1)+(b-1) := by
  classical
  let e : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] Pair a b :=
  { toFun := fun f u v => f (u,v)
    invFun := fun f ij => f ij.1 ij.2
    left_inv := by intro f; funext ⟨u,v⟩; rfl
    right_inv := by intro f; rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let A := rawPairNormalConstraint x y i
  let R := radialSpan x y
  let D := (R.mkQ.comp (pairDLinear (x i) (y i))).comp (rawPairZeroChart pa pb).subtype
  let W := (Submodule.span ℂ (Set.range A.row)).map e.toLinearMap
  have hRow (j : MarkPairArm a b r) : e (A.row j) ∈ W :=
    Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self j))
  have hRW : R ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hRow (Sum.inl j)
  have hLeft (u : Fin a) : e (A.row (Sum.inr (Sum.inl u))) =
      pairD (x i) (Pi.single u 1) (y i) 0 := by
    ext k l
    by_cases h : k=u <;> simp [e,A,Matrix.row,rawPairNormalConstraint,pairD,h]
  have hRight (v : Fin b) : e (A.row (Sum.inr (Sum.inr v))) =
      pairD (x i) 0 (y i) (Pi.single v 1) := by
    ext k l
    by_cases h : l=v <;> simp [e,A,Matrix.row,rawPairNormalConstraint,pairD,h]
  have hMap : W.map R.mkQ = LinearMap.range D := by
    apply le_antisymm
    · dsimp only [W]
      rw [Submodule.map_span,Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
      rcases j with j | (u | v)
      · change R.mkQ (radial (x j) (y j)) ∈ LinearMap.range D
        rw [show R.mkQ (radial (x j) (y j)) = 0 from
          (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨j,rfl⟩)]
        exact Submodule.zero_mem _
      · rw [LinearEquiv.coe_coe,hLeft]
        obtain ⟨u',v',hu,hv,h⟩ := (projected_pair_tangent_iff x y i pa pb hx hy _).1
          ⟨Pi.single u 1,0,rfl⟩
        exact ⟨⟨(u',v'),⟨hu,hv⟩⟩,h⟩
      · rw [LinearEquiv.coe_coe,hRight]
        obtain ⟨u',v',hu,hv,h⟩ := (projected_pair_tangent_iff x y i pa pb hx hy _).1
          ⟨0,Pi.single v 1,rfl⟩
        exact ⟨⟨(u',v'),⟨hu,hv⟩⟩,h⟩
    · rintro _ ⟨d,rfl⟩
      apply Submodule.mem_map_of_mem
      change pairD (x i) d.val.1 (y i) d.val.2 ∈ W
      have heq : pairD (x i) d.val.1 (y i) d.val.2 =
          (∑ u : Fin a, d.val.1 u • e (A.row (Sum.inr (Sum.inl u)))) +
          (∑ v : Fin b, d.val.2 v • e (A.row (Sum.inr (Sum.inr v)))) := by
        simp_rw [hLeft,hRight]
        ext k l
        simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pairD,
          Pi.zero_apply,mul_zero,zero_mul,add_zero,zero_add,Pi.single_apply]
        rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
        · simp
          ring
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      rw [heq]
      exact W.add_mem (W.sum_mem fun j _ => W.smul_mem _ (hRow _))
        (W.sum_mem fun j _ => W.smul_mem _ (hRow _))
  let f := R.mkQ.domRestrict W
  have hker : (LinearMap.ker f).map W.subtype = R := by
    ext v
    constructor
    · rintro ⟨s,hs,rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).1
      exact hs
    · intro hv
      exact ⟨⟨v,hRW hv⟩,(Submodule.Quotient.mk_eq_zero _).2 hv,rfl⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict,hMap,← Submodule.finrank_map_subtype_eq W (LinearMap.ker f),
    hker,e.finrank_map_eq,← Matrix.rank_eq_finrank_span_row] at hdim
  change finrank ℂ (LinearMap.range D) + finrank ℂ R = A.rank at hdim
  change A.rank = _ at hRank
  have hR : finrank ℂ R ≤ r := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    simpa only [Fintype.card_fin] using
      Fintype.card_range_le (fun j : Fin r => radial (x j) (y j))
  let fpa := (LinearMap.proj pa).comp (LinearMap.fst ℂ (Fin a → ℂ) (Fin b → ℂ))
  let fpb := (LinearMap.proj pb).comp (LinearMap.snd ℂ (Fin a → ℂ) (Fin b → ℂ))
  let fp := fpa.prod fpb
  have hOnto : Function.Surjective fp := by
    rintro ⟨u,v⟩
    refine ⟨(Pi.single pa u,Pi.single pb v),Prod.ext ?_ ?_⟩
    · change (Pi.single pa u : Fin a → ℂ) pa = u
      simp
    · change (Pi.single pb v : Fin b → ℂ) pb = v
      simp
  have hd := LinearMap.finrank_range_add_finrank_ker fp
  rw [LinearMap.range_eq_top.mpr hOnto,finrank_top,Module.finrank_prod] at hd
  simp only [Module.finrank_self] at hd
  have hk : LinearMap.ker fp = rawPairZeroChart pa pb := by
    ext v
    change fp v = 0 ↔ fpa v = 0 ∧ fpb v = 0
    exact Prod.mk_eq_zero
  rw [hk,Module.finrank_prod] at hd
  simp only [Module.finrank_pi,Fintype.card_fin] at hd
  change 1 + 1 + finrank ℂ (rawPairZeroChart pa pb) = a + b at hd
  have hD := LinearMap.finrank_range_le D
  change finrank ℂ (LinearMap.range D) ≤ finrank ℂ (rawPairZeroChart pa pb) at hD
  have ha : 0 < a := Nat.zero_lt_of_lt pa.isLt
  have hb : 0 < b := Nat.zero_lt_of_lt pb.isLt
  change finrank ℂ R = r ∧ finrank ℂ (LinearMap.range D) = _
  omega

#print axioms actual_pair_and_radial_dimension_of_literal_rank
end RectangularH3.SharedSpine.Literal
