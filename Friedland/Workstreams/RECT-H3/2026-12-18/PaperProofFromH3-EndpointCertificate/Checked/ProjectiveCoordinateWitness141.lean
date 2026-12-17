import ProjectiveMarksOnlyPromote141

/-! Ordinary coordinate witness for an individual marked radial and
projective tangent rank test. The outside marks use distinct cells
outside the selected row and column. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K]
  [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B]

omit [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] in
private theorem coordinate_col_of_radial141 (pos : I → A × B) (p : A × B) (j : I) :
    (Pi.single (pos j).1 (1:K) : A → K) p.1 *
      (Pi.single (pos j).2 (1:K) : B → K) p.2 =
      if p=pos j then 1 else 0 := by
  by_cases hA : p.1=(pos j).1 <;> by_cases hB : p.2=(pos j).2 <;>
    simp [Prod.ext_iff,hA,hB]

omit [Fintype I] [Fintype A] [Fintype B] in
private theorem pair_coord_tangent_col141 (a₀ : A) (b₀ : B) (p : A × B) (q : A⊕B) :
    (markerTest140 (Pi.single a₀ (1:K)) (Pi.single b₀ (1:K))).transpose p q =
      if p=(q.elim (fun a => (a,b₀)) (fun b => (a₀,b))) then 1 else 0 := by
  rcases q with a | b
  · simp only [markerTest140,Matrix.transpose_apply,Matrix.of_apply,Pi.single_apply,
      Sum.elim_inl,Prod.ext_iff]
    by_cases h : a=p.1
    · subst a; simp
    · simp [h,Ne.symm h]
  · simp only [markerTest140,Matrix.transpose_apply,Matrix.of_apply,Pi.single_apply,
      Sum.elim_inr,Prod.ext_iff]
    by_cases h : b=p.2
    · subst b; simp
    · simp [h,Ne.symm h]

private theorem card_ne_add_one141 {T : Type*} [Fintype T] [DecidableEq T] (a : T) :
    Fintype.card {t : T // t≠a}+1=Fintype.card T := by
  rw [Fintype.card_subtype_compl (fun t : T => t=a),Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨a⟩)

theorem actual_coordinate_witness141
    (i₀ : I) (a₀ : A) (b₀ : B)
    (e : {i : I // i≠i₀} ↪ {p : A × B // p.1≠a₀ ∧ p.2≠b₀}) :
    ∃ s : MarkedState141 K I A B C,
      Fintype.card I ≤ (radialReadout141 s).rank ∧
      Fintype.card I+Fintype.card A+Fintype.card B ≤
        (augmentedPairMatrix141 s i₀).rank+2 := by
  classical
  let pos : I → A × B := fun i => if h : i=i₀ then (a₀,b₀) else (e ⟨i,h⟩).val
  have hp0 : pos i₀=(a₀,b₀) := by simp [pos]
  have hpA (i : I) (h : i≠i₀) : (pos i).1≠a₀ := by
    simp only [pos,dif_neg h]
    exact (e ⟨i,h⟩).property.1
  have hpB (i : I) (h : i≠i₀) : (pos i).2≠b₀ := by
    simp only [pos,dif_neg h]
    exact (e ⟨i,h⟩).property.2
  have pi : Function.Injective pos := by
    intro i j h
    by_cases hi : i=i₀
    · subst i
      by_contra hj
      exact hpA j (Ne.symm hj) (by rw [← h,hp0])
    · by_cases hj : j=i₀
      · subst j
        exact (hpA i hi (by rw [h,hp0])).elim
      · simp only [pos,dif_neg hi,dif_neg hj] at h
        exact congrArg Subtype.val (e.injective (Subtype.ext h))
  let s : MarkedState141 K I A B C :=
    ⟨(fun i => Pi.single (pos i).1 1),(fun i => Pi.single (pos i).2 1),0,0⟩
  have hrad (p : A × B) (j : I) :
      radialReadout141 s p j = if p=pos j then 1 else 0 :=
    coordinate_col_of_radial141 pos p j
  refine ⟨s,?_,?_⟩
  · have hm : (radialReadout141 s).submatrix pos _root_.id = 1 := by
      ext i j
      rw [Matrix.submatrix_apply,id_eq,hrad,Matrix.one_apply]
      simp only [pi.eq_iff]
    have hh := Matrix.rank_submatrix_le (radialReadout141 s) pos _root_.id
    rwa [hm,Matrix.rank_one] at hh
  · let D := ({a : A // a≠a₀} ⊕ {b : B // b≠b₀}) ⊕ I
    let row : D → A × B := Sum.elim (Sum.elim (fun a => (a.val,b₀)) (fun b => (a₀,b.val))) pos
    let col : D → (A⊕B)⊕I :=
      Sum.elim (fun q => .inl (q.elim (fun a => .inl a.val) (fun b => .inr b.val))) Sum.inr
    have hrow : Function.Injective row := by
      rintro ((a|b)|i) ((a'|b')|j) he
      · exact congrArg (fun q => Sum.inl (Sum.inl q))
          (Subtype.ext (congrArg Prod.fst he))
      · exact (a.property (congrArg Prod.fst he)).elim
      · by_cases hj : j=i₀
        · subst j
          exact (a.property (by simpa [row,hp0] using congrArg Prod.fst he)).elim
        · exact (hpB j hj (congrArg Prod.snd he).symm).elim
      · exact (a'.property (congrArg Prod.fst he).symm).elim
      · exact congrArg (fun q => Sum.inl (Sum.inr q))
          (Subtype.ext (congrArg Prod.snd he))
      · by_cases hj : j=i₀
        · subst j
          exact (b.property (by simpa [row,hp0] using congrArg Prod.snd he)).elim
        · exact (hpA j hj (congrArg Prod.fst he).symm).elim
      · by_cases hi : i=i₀
        · subst i
          exact (a'.property (by simpa [row,hp0] using (congrArg Prod.fst he).symm)).elim
        · exact (hpB i hi (congrArg Prod.snd he)).elim
      · by_cases hi : i=i₀
        · subst i
          exact (b'.property (by simpa [row,hp0] using (congrArg Prod.snd he).symm)).elim
        · exact (hpA i hi (congrArg Prod.fst he)).elim
      · exact congrArg Sum.inr (pi he)
    have hAug (p : A × B) (j : D) :
        augmentedPairMatrix141 s i₀ p (col j) = if p=row j then 1 else 0 := by
      have hX : s.x i₀ = Pi.single a₀ 1 := by simp [s,hp0]
      have hY : s.y i₀ = Pi.single b₀ 1 := by simp [s,hp0]
      rcases j with (a|b)|j
      · change (markerTest140 (s.x i₀) (s.y i₀)).transpose p (.inl a.val) = _
        rw [hX,hY,pair_coord_tangent_col141]
        rfl
      · change (markerTest140 (s.x i₀) (s.y i₀)).transpose p (.inr b.val) = _
        rw [hX,hY,pair_coord_tangent_col141]
        rfl
      · exact hrad _ _
    have hm : (augmentedPairMatrix141 s i₀).submatrix row col = 1 := by
      ext i j
      rw [Matrix.submatrix_apply,hAug,Matrix.one_apply]
      simp only [hrow.eq_iff]
    have hh := Matrix.rank_submatrix_le (augmentedPairMatrix141 s i₀) row col
    rw [hm,Matrix.rank_one,show Fintype.card D=
      Fintype.card {a : A // a≠a₀} + Fintype.card {b : B // b≠b₀} + Fintype.card I from by
        simp [D]] at hh
    have hA := card_ne_add_one141 a₀
    have hB := card_ne_add_one141 b₀
    omega

#print axioms actual_coordinate_witness141
end
end RectangularH3.Projective
