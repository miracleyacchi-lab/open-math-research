import ThirdG7InitialNormalizedChart1854
import ThirdG7UniformPathOpen1854
import ThirdG9PivotParameterCount1312
import ThirdG9ProjectiveCover1312

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
universe wI wJ
variable {K : Type*} {I : Type wI} {J : Type wJ} [Field K] [Fintype I] [Fintype J]

structure G7RankStartCode (I J : Type*) (k : ℕ) where
  row : Fin k ↪ I
  col : Fin k ↪ J
  u : Fin k
  v : Fin k

noncomputable instance (k : ℕ) : Fintype (G7RankStartCode I J k) := by
  classical
  exact Fintype.ofInjective (fun p => (p.row,p.col,p.u,p.v)) (by
    intro a b h
    cases a
    cases b
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    rfl)

 /-- A single finite family of rational matrices covers every projective
 form of the specified positive rank on the literal recipient axes.
 The chart-code (not the geometric form) fixes every polynomial coefficient. -/
theorem g7_finite_projective_rank_start (k : ℕ) (hk : 0 < k) :
    let m := k * (Fintype.card I + Fintype.card J - k) - 1
    ∃ (d : G7RankStartCode I J k → MvPolynomial (Fin m) K)
      (N : ∀ c, Matrix I J (Localization.Away (d c))),
      (∀ c, IsUnit ((N c).submatrix c.row c.col).det) ∧
      ∀ M : Matrix I J K, M.rank = k →
      ∃ (c : G7RankStartCode I J k) (t : Fin m → K)
        (_hsc : M (c.row c.u) (c.col c.v) ≠ 0) (ht : eval t (d c) ≠ 0),
        (N c).map (g7PathEval (d c) t ht) =
          (M (c.row c.u) (c.col c.v))⁻¹ • M := by
  classical
  dsimp only
  let m := k * (Fintype.card I + Fintype.card J - k) - 1
  have hmodel (c : G7RankStartCode I J k) :
      ∃ (d : MvPolynomial (Fin m) K) (N : Matrix I J (Localization.Away d)),
        IsUnit (N.submatrix c.row c.col).det ∧
        ∀ M : Matrix I J K, M (c.row c.u) (c.col c.v) = 1 → M.rank = k →
          (M.submatrix c.row c.col).det ≠ 0 →
          ∃ (t : Fin m → K) (ht : eval t d ≠ 0), N.map (g7PathEval d t ht) = M := by
    obtain ⟨e⟩ := normalized_pivot_parameter_count c.row c.u (c.col c.v)
    have he : PivotSlots c.row c.u (c.col c.v) ≃ Fin m := by
      simpa only [Fintype.card_fin,m] using e
    obtain ⟨d,N,hN⟩ := g7_fixed_normalized_rank_chart (K := K) c.row c.col c.u c.v he
    let piv : Unit → Localization.Away d := fun _ => (N.submatrix c.row c.col).det
    obtain ⟨a,hOpen,hUnit⟩ := g7_fixed_path_open d piv
    let g : Localization.Away d →+* Localization.Away (d*a) :=
      IsLocalization.Away.awayToAwayRight d a
    refine ⟨d*a,N.map g,?_,?_⟩
    · change IsUnit (g.mapMatrix (N.submatrix c.row c.col)).det
      rw [← g.map_det]
      exact hUnit ()
    · intro M h hR hP
      obtain ⟨t,ht,hM⟩ := hN M h (hR.trans (Fintype.card_fin _).symm) hP
      have ht' : eval t (d*a) ≠ 0 := by
        apply hOpen t ht
        intro i
        change g7PathEval d t ht (N.submatrix c.row c.col).det ≠ 0
        rw [(g7PathEval d t ht).map_det]
        change ((N.map (g7PathEval d t ht)).submatrix c.row c.col).det ≠ 0
        rw [hM]
        exact hP
      refine ⟨t,ht',?_⟩
      ext i j
      change g7PathEval (d*a) t ht' (g (N i j)) = M i j
      rw [g7_path_eval_extend d a t ht ht']
      exact congrFun (congrFun hM i) j
  choose d N hN using hmodel
  refine ⟨d,N,fun c => (hN c).1,?_⟩
  intro M hM
  have hR : 0 < M.rank := hM.symm ▸ hk
  obtain ⟨r,c,u,v,hr,hc,hne,h1,h2,h3,_⟩ := actual_projective_pivot_cover M hR
  let e : Fin k ≃ Fin M.rank := finCongr hM.symm
  let C : G7RankStartCode I J k := ⟨⟨r ∘ e,hr.comp e.injective⟩,
    ⟨c ∘ e,hc.comp e.injective⟩,e.symm u,e.symm v⟩
  have hRow : C.row C.u = r u := by simp [C]
  have hCol : C.col C.v = c v := by simp [C]
  let A := (M (r u) (c v))⁻¹ • M
  have hN1 : A (C.row C.u) (C.col C.v) = 1 := by rw [hRow,hCol]; exact h1
  have hN2 : A.rank = k := h2.trans hM
  have hN3 : (A.submatrix C.row C.col).det ≠ 0 := by
    change ((A.submatrix r c).submatrix e e).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self]
    exact h3
  obtain ⟨t,ht,hAt⟩ := (hN C).2 A hN1 hN2 hN3
  refine ⟨C,t,?_,ht,?_⟩
  · rwa [hRow,hCol]
  · rw [hRow,hCol]
    exact hAt

/-- The active finite initial family omits identically zero denominators.
This exposes the exact nonzero-denominator input of the projector. -/
theorem g7_finite_open_projective_rank_start (k : ℕ) (hk : 0 < k) :
    let m := k * (Fintype.card I + Fintype.card J - k) - 1
    ∃ (C : Type (max wI wJ)) (_ : Fintype C) (tag : C → G7RankStartCode I J k)
      (d : C → MvPolynomial (Fin m) K) (N : ∀ c, Matrix I J (Localization.Away (d c))),
      (∀ c, d c ≠ 0) ∧ (∀ c, IsUnit ((N c).submatrix (tag c).row (tag c).col).det) ∧
      ∀ M : Matrix I J K, M.rank = k →
      ∃ (c : C) (t : Fin m → K)
        (_hsc : M ((tag c).row (tag c).u) ((tag c).col (tag c).v) ≠ 0)
        (ht : eval t (d c) ≠ 0),
        (N c).map (g7PathEval (d c) t ht) =
          (M ((tag c).row (tag c).u) ((tag c).col (tag c).v))⁻¹ • M := by
  classical
  dsimp only
  obtain ⟨d,N,hU,hC⟩ := g7_finite_projective_rank_start (K := K) (I := I) (J := J) k hk
  let C := {c : G7RankStartCode I J k // d c ≠ 0}
  refine ⟨C,inferInstance,Subtype.val,fun c => d c.val,fun c => N c.val,
    fun c => c.property,fun c => hU c.val,?_⟩
  intro M hM
  obtain ⟨c,t,hsc,ht,hN⟩ := hC M hM
  have hd : d c ≠ 0 := by intro h; exact ht (by rw [h,map_zero])
  exact ⟨⟨c,hd⟩,t,hsc,ht,hN⟩

#print axioms g7_finite_projective_rank_start
#print axioms g7_finite_open_projective_rank_start
end RectangularH3.ThirdG9

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
universe u v
variable {K : Type*} [Field K] {I : Type u} {J : Type v} [Fintype I] [Fintype J]

abbrev G7AllRankCode (I J : Type*) [Fintype I] :=
  Σ k : {i : Fin (Fintype.card I+1) // 0 < i.val}, G7RankStartCode I J k.val.val

/-- The initial finite index ranges over all admissible positive ranks.
Its variable-size parameter function is exactly the projective rank
dimension, with no slots for duplicated pivot coefficients. -/
theorem g7_all_positive_rank_initial_family :
    ∃ (C : Type (max u v)) (_ : Fintype C) (tag : C → G7AllRankCode I J),
      let k := fun c => (tag c).1.val.val
      let m := fun c => k c * (Fintype.card I + Fintype.card J - k c) - 1
      ∃ (d : ∀ c, MvPolynomial (Fin (m c)) K) (N : ∀ c, Matrix I J (Localization.Away (d c))),
        (∀ c, d c ≠ 0) ∧
        (∀ c, IsUnit ((N c).submatrix (tag c).2.row (tag c).2.col).det) ∧
        ∀ M : Matrix I J K, 0 < M.rank →
          ∃ (c : C) (t : Fin (m c) → K)
            (_hsc : M ((tag c).2.row (tag c).2.u) ((tag c).2.col (tag c).2.v) ≠ 0)
            (ht : eval t (d c) ≠ 0),
            k c = M.rank ∧ (N c).map (g7PathEval (d c) t ht) =
              (M ((tag c).2.row (tag c).2.u) ((tag c).2.col (tag c).2.v))⁻¹ • M := by
  classical
  let Kidx := {i : Fin (Fintype.card I+1) // 0 < i.val}
  have hlocal (k : Kidx) := g7_finite_projective_rank_start (K := K) (I := I) (J := J)
    k.val.val k.property
  choose d N hu hcov using hlocal
  let D (c : G7AllRankCode I J) := d c.1 c.2
  let C := {c : G7AllRankCode I J // D c ≠ 0}
  refine ⟨C,inferInstance,Subtype.val,fun c => D c.val,fun c => N c.val.1 c.val.2,
    fun c => c.property,fun c => hu c.val.1 c.val.2,?_⟩
  intro M hM
  let k : Kidx := ⟨⟨M.rank,Nat.lt_succ_of_le M.rank_le_card_height⟩,hM⟩
  obtain ⟨c,t,hn,ht,he⟩ := hcov k M rfl
  have hd : D ⟨k,c⟩ ≠ 0 := by
    intro h
    apply ht
    change eval t (D ⟨k,c⟩) = 0
    rw [h,map_zero]
  exact ⟨⟨⟨k,c⟩,hd⟩,t,hn,ht,rfl,he⟩

#print axioms g7_all_positive_rank_initial_family
end RectangularH3.ThirdG9
