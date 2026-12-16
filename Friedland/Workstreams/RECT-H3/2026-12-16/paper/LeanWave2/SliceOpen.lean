import ContactOpen

/-!
# Genuine two-arm slices plus common third-arm products

At a fixed third-coordinate slice, `owner` indexes t distinguished labels.
Their pair tangents are available in this slice, while all r original pair
products are available through third-arm variations. For one slice we
exhibit a coordinate specialization. All slices subsequently use one
shared list of factors, not the separately specialized lists.
-/

namespace RectangularH3.Boundary
open MvPolynomial

abbrev PairVar (a b r : ℕ) := Fin r × (Fin a ⊕ Fin b)
abbrev SliceCol (a b r t : ℕ) := (Fin t × (Fin a ⊕ Fin b)) ⊕ Fin r

variable {a b r t : ℕ}

noncomputable def sliceMatrix (a b : ℕ) (owner : Fin t ↪ Fin r) :
    Matrix (Fin a × Fin b) (SliceCol a b r t) (MvPolynomial (PairVar a b r) ℂ) :=
  fun (i,j) s => match s with
    | .inl (d,.inl u) => if i = u then X (owner d, .inr j) else 0
    | .inl (d,.inr v) => if j = v then X (owner d, .inl i) else 0
    | .inr p => X (p, .inl i) * X (p, .inr j)

/-- This criterion does not construct a determinant or run elimination. -/
theorem surjective_of_coordinate_columns {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (M : Matrix I J ℂ)
    (h : ∀ v, ∃ u, ∀ w, M w u = if w = v then 1 else 0) :
    Function.Surjective M.mulVec := by
  classical
  choose u hu using h
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  let B : Matrix J I ℂ := fun j i => if j = u i then 1 else 0
  refine ⟨B, ?_⟩
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa only [B, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    using hu k i

private theorem two_arms_identity {I J : Type*} [DecidableEq I] [DecidableEq J]
    (i u : I) (j v : J) :
    (if i = u then (if j = v then (1 : ℂ) else 0) else 0) =
      if (i,j) = (u,v) then 1 else 0 := by
  by_cases hi : i = u <;> by_cases hj : j = v <;> simp [hi,hj]

/-- The exact cost of this coordinate specialization is just one label
per uncovered cell, disjoint from the owners of the two-arm crosses. -/
theorem one_slice (owner : Fin t ↪ Fin r) (ha : t ≤ a) (hb : t ≤ b)
    (hn : (a - t) * (b - t) ≤ r - t) :
    ∃ x : PairVar a b r → ℂ,
      Function.Surjective ((sliceMatrix a b owner).map (eval x)).mulVec := by
  classical
  let ia : Fin t ↪ Fin a := Fin.castLEEmb ha
  let ib : Fin t ↪ Fin b := Fin.castLEEmb hb
  let U : Set (Fin a) := (Set.range ia)ᶜ
  let V : Set (Fin b) := (Set.range ib)ᶜ
  let W : Set (Fin r) := (Set.range owner)ᶜ
  have hcard : Fintype.card (U × V) ≤ Fintype.card W := by
    simpa only [U,V,W,Fintype.card_prod,Fintype.card_compl_set,Fintype.card_range,
      Fintype.card_fin] using hn
  obtain ⟨e⟩ : Nonempty ((U × V) ↪ W) := Function.Embedding.nonempty_of_card_le hcard
  let normal : U × V ↪ Fin r := e.trans (Function.Embedding.subtype (· ∈ W))
  have hnfree (s : U × V) : normal s ∉ Set.range owner := (e s).property
  let δ (u : Fin a) (v : Fin b) (p : Fin a ⊕ Fin b) : ℂ :=
    p.elim (fun i => if i = u then 1 else 0) (fun j => if j = v then 1 else 0)
  let g : Fin r → (Fin a ⊕ Fin b) → ℂ :=
    Function.extend normal (fun s => δ s.1.val s.2.val) (fun _ _ => 0)
  let z : Fin r → (Fin a ⊕ Fin b) → ℂ :=
    Function.extend owner (fun d => δ (ia d) (ib d)) g
  have ho (d : Fin t) : z (owner d) = δ (ia d) (ib d) :=
    owner.injective.extend_apply _ _ _
  have hnorm (s : U × V) : z (normal s) = δ s.1.val s.2.val := by
    unfold z
    rw [Function.extend_apply' _ _ _ (hnfree s)]
    exact normal.injective.extend_apply _ _ _
  let vals : PairVar a b r → ℂ := fun (q,s) => z q s
  refine ⟨vals, surjective_of_coordinate_columns _ ?_⟩
  rintro ⟨u,v⟩
  by_cases hu : u ∈ Set.range ia
  · obtain ⟨d,rfl⟩ := hu
    refine ⟨.inl (d,.inr v), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply, sliceMatrix, apply_ite, eval_X, map_zero, vals, ho, δ,
      Sum.elim_inl]
    by_cases hi : i = ia d <;> by_cases hj : j = v <;> simp [hi,hj]
  by_cases hv : v ∈ Set.range ib
  · obtain ⟨d,rfl⟩ := hv
    refine ⟨.inl (d,.inl u), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply, sliceMatrix, apply_ite, eval_X, map_zero, vals, ho, δ,
      Sum.elim_inr]
    by_cases hi : i = u <;> by_cases hj : j = ib d <;> simp [hi,hj]
  let s : U × V := (⟨u,hu⟩,⟨v,hv⟩)
  refine ⟨.inr (normal s), ?_⟩
  rintro ⟨i,j⟩
  simp only [Matrix.map_apply, sliceMatrix, map_mul, eval_X, vals, hnorm, δ, Sum.elim_inl,
    Sum.elim_inr]
  change (if i = u then (1 : ℂ) else 0) * (if j = v then 1 else 0) = _
  rw [ite_mul,one_mul,zero_mul]
  exact two_arms_identity i u j v

/-- The marked point coordinates are shared by the entire family. -/
theorem shared_slices {c : ℕ} (owner : Fin c → (Fin t ↪ Fin r))
    (ha : t ≤ a) (hb : t ≤ b) (hn : (a-t)*(b-t) ≤ r-t) :
    ∃ x : PairVar a b r → ℂ, ∀ k : Fin c,
      Function.Surjective ((sliceMatrix a b (owner k)).map (eval x)).mulVec := by
  apply Contact.simultaneous_surjective (I := fun _ : Fin c => Fin a × Fin b)
    (J := fun _ => SliceCol a b r t) (fun k => sliceMatrix a b (owner k))
  exact fun k => one_slice (owner k) ha hb hn

#print axioms one_slice
#print axioms shared_slices

end RectangularH3.Boundary
