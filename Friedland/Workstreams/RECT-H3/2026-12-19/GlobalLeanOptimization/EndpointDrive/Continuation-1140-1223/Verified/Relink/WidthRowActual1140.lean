import GridBase
namespace RectangularH3.WidthStep
open MvPolynomial Matrix
open scoped BigOperators
abbrev RowIndex (B C : Type*) := B ⊕ (C ⊕ Unit)
abbrev RowCol (E A : Type*) := E ⊕ (E ⊕ A)
abbrev WidthRaw (E A B C : Type*) :=
  (E × B) ⊕ ((E × C) ⊕ ((A × B) ⊕ (A × C)))

/-- Quotient coordinates after the two own strips and the first three
corner coordinates are killed. Old incidences refer to the actual edge
labels; foreign columns are the unnormalized differences in V24 (2). -/
noncomputable def rowMatrix1140 {E A B C : Type*} (inc : A → E → Prop)
    [DecidableRel inc] (s : A → ℂ) (i : A) :
    Matrix (RowIndex B C) (RowCol E A) (MvPolynomial (WidthRaw E A B C) ℂ)
  | .inl b, .inl e => if inc i e then X (.inl (e,b)) else 0
  | .inr (.inl c), .inr (.inl e) => if inc i e then X (.inr (.inl (e,c))) else 0
  | .inl b, .inr (.inr j) =>
      MvPolynomial.C (s j-s i) * (X (.inr (.inr (.inl (j,b))))-X (.inr (.inr (.inl (i,b)))))
  | .inr (.inl c), .inr (.inr j) =>
      MvPolynomial.C (s j-s i) * (X (.inr (.inr (.inr (j,c))))-X (.inr (.inr (.inr (i,c)))))
  | .inr (.inr _), .inr (.inr j) => MvPolynomial.C ((s j-s i)^2)
  | _, _ => 0

theorem surjective_of_unit_preimages1140 {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I]
    (M : Matrix I J ℂ)
    (h : ∀ k : I, ∃ q, M.mulVec q=Pi.single k 1) :
    Function.Surjective M.mulVec := by
  classical
  choose q hq using h
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨fun j k => q k j, Matrix.ext fun j k => ?_⟩
  change (∑ t : J,M j t*q k t)=(1 : Matrix I I ℂ) j k
  simpa only [Matrix.one_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply] using congrFun (hq k) j

/-- At any one row, old directions can be assigned injectively to incident
edge labels, and the remaining directions plus the last corner coordinate
to distinct foreign centres. This certifies a real row-matrix witness. -/
theorem row_surj_from_picks1140 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    {inc : A → E → Prop} [DecidableRel inc] {s : A → ℂ}
    (hs : Function.Injective s) (i : A)
    (fB : B → Option E) (fC : C → Option E)
    (hB : ∀ b e, fB b=some e → inc i e)
    (hC : ∀ c e, fC c=some e → inc i e)
    (hBi : ∀ b b' e, fB b=some e → fB b'=some e → b=b')
    (hCi : ∀ c c' e, fC c=some e → fC c'=some e → c=c')
    (pick : (RowIndex {b // fB b=none} {c // fC c=none}) ↪ {j // j≠i}) :
    ∃ x : WidthRaw E A B C → ℂ,
      Function.Surjective ((rowMatrix1140 inc s i).map (eval x)).mulVec := by
  classical
  let p (q : RowIndex {b // fB b=none} {c // fC c=none}) : A := (pick q).val
  have hp (q) : p q ≠ i := (pick q).property
  have hpi : Function.Injective p := fun j k h => pick.injective (Subtype.ext h)
  let jc := p (.inr (.inr ()))
  let y (e : E) (b : B) : ℂ := if fB b=some e then 1 else 0
  let z (e : E) (c : C) : ℂ := if fC c=some e then 1 else 0
  let u (j : A) (b : B) : ℂ :=
    if h : fB b=none then
      if j=p (.inl ⟨b,h⟩) then (s j-s i)⁻¹ else 0
    else 0
  let v (j : A) (c : C) : ℂ :=
    if h : fC c=none then
      if j=p (.inr (.inl ⟨c,h⟩)) then (s j-s i)⁻¹ else 0
    else 0
  let x : WidthRaw E A B C → ℂ := fun q => match q with
    | .inl (e,b) => y e b
    | .inr (.inl (e,c)) => z e c
    | .inr (.inr (.inl (j,b))) => u j b
    | .inr (.inr (.inr (j,c))) => v j c
  let M := (rowMatrix1140 inc s i).map (eval x)
  have ui (b) : u i b=0 := by
    dsimp only [u]
    split
    next h => rw [if_neg (Ne.symm (hp (.inl ⟨b,h⟩)))]
    next => rfl
  have vi (c) : v i c=0 := by
    dsimp only [v]
    split
    next h => rw [if_neg (Ne.symm (hp (.inr (.inl ⟨c,h⟩))))]
    next => rfl
  have hcol (j : A) (a : ℂ) :
      M.mulVec (Pi.single (.inr (.inr j)) a) =
      fun k => M k (.inr (.inr j))*a := by
    funext k
    change (∑ q : RowCol E A,M k q * (Pi.single (.inr (.inr j)) a : RowCol E A→ℂ) q)=_
    rw [Finset.sum_eq_single (.inr (.inr j))]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hjc : s jc-s i≠0 := sub_ne_zero.mpr (fun h=>hp _ (hs h))
  have hc : M.mulVec (Pi.single (.inr (.inr jc)) ((s jc-s i)^2)⁻¹) =
      Pi.single (.inr (.inr ())) 1 := by
    rw [hcol]
    funext k
    rcases k with b|c|⟨⟩
    · simp only [M,Matrix.map_apply,rowMatrix1140,map_mul,map_sub,eval_C,eval_X,x]
      rw [ui]
      have huz : u jc b=0 := by
        dsimp only [u]
        split
        next h => rw [if_neg (fun he=> by have hh := hpi he; cases hh)]
        next => rfl
      rw [huz]
      simp
    · simp only [M,Matrix.map_apply,rowMatrix1140,map_mul,map_sub,eval_C,eval_X,x]
      rw [vi]
      have hvz : v jc c=0 := by
        dsimp only [v]
        split
        next h => rw [if_neg (fun he=> by have hh := Sum.inr.inj (hpi he); cases hh)]
        next => rfl
      rw [hvz]
      simp
    · simp [M,rowMatrix1140,hjc]
  refine ⟨x,surjective_of_unit_preimages1140 M ?_⟩
  intro k
  rcases k with b|c|⟨⟩
  · cases h : fB b with
    | some e =>
      refine ⟨Pi.single (.inl e) 1,?_⟩
      funext q
      rw [Matrix.mulVec_single_one]
      rcases q with b'|c'|⟨⟩
      · by_cases hb : b'=b
        · subst b'; simp [M,rowMatrix1140,hB b e h,x,y,h,Matrix.col_apply]
        · have he : fB b'≠some e := fun he=>hb (hBi b' b e he h)
          simp [M,rowMatrix1140,hB b e h,x,y,he,hb,Matrix.col_apply]
      · simp [M,rowMatrix1140,Matrix.col_apply]
      · simp [M,rowMatrix1140,Matrix.col_apply]
    | none =>
      let j := p (.inl ⟨b,h⟩)
      have hj : s j-s i≠0 := sub_ne_zero.mpr (fun h=>hp _ (hs h))
      refine ⟨Pi.single (.inr (.inr j)) 1 -
        ((s j-s i)^2) • Pi.single (.inr (.inr jc)) ((s jc-s i)^2)⁻¹,?_⟩
      rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hc,hcol]
      funext q
      rcases q with b'|c'|⟨⟩
      · by_cases hb : b'=b
        · subst b'; simp [M,rowMatrix1140,x,u,h,j,hj]
        · have huz : u j b'=0 := by
            dsimp only [u]
            split
            next h' =>
              rw [if_neg (fun he=>hb (congrArg (fun w : {b // fB b=none} => w.val)
                (Sum.inl.inj (hpi he)).symm))]
            next => rfl
          simp [M,rowMatrix1140,x,ui,huz,hb]
      · have hvz : v j c'=0 := by
          dsimp only [v]
          split
          next h' => rw [if_neg (fun he=>by have hh := hpi he; cases hh)]
          next => rfl
        simp [M,rowMatrix1140,x,vi,hvz]
      · simp [M,rowMatrix1140]
  · cases h : fC c with
    | some e =>
      refine ⟨Pi.single (.inr (.inl e)) 1,?_⟩
      funext q
      rw [Matrix.mulVec_single_one]
      rcases q with b'|c'|⟨⟩
      · simp [M,rowMatrix1140,Matrix.col_apply]
      · by_cases heq : c'=c
        · subst c'; simp [M,rowMatrix1140,hC c e h,x,z,h,Matrix.col_apply]
        · have he : fC c'≠some e := fun he=>heq (hCi c' c e he h)
          simp [M,rowMatrix1140,hC c e h,x,z,he,heq,Matrix.col_apply]
      · simp [M,rowMatrix1140,Matrix.col_apply]
    | none =>
      let j := p (.inr (.inl ⟨c,h⟩))
      have hj : s j-s i≠0 := sub_ne_zero.mpr (fun h=>hp _ (hs h))
      refine ⟨Pi.single (.inr (.inr j)) 1 -
        ((s j-s i)^2) • Pi.single (.inr (.inr jc)) ((s jc-s i)^2)⁻¹,?_⟩
      rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hc,hcol]
      funext q
      rcases q with b'|c'|⟨⟩
      · have huz : u j b'=0 := by
          dsimp only [u]
          split
          next h' => rw [if_neg (fun he=>by have hh := hpi he; cases hh)]
          next => rfl
        simp [M,rowMatrix1140,x,ui,huz]
      · by_cases heq : c'=c
        · subst c'; simp [M,rowMatrix1140,x,v,h,j,hj]
        · have hvz : v j c'=0 := by
            dsimp only [v]
            split
            next h' =>
              rw [if_neg (fun he=>heq (congrArg (fun w : {c // fC c=none} => w.val)
                (Sum.inl.inj (Sum.inr.inj (hpi he))).symm))]
            next => rfl
          simp [M,rowMatrix1140,x,vi,hvz,heq]
      · simp [M,rowMatrix1140]
  · exact ⟨_,hc⟩

#print axioms surjective_of_unit_preimages1140
#print axioms row_surj_from_picks1140
end RectangularH3.WidthStep
