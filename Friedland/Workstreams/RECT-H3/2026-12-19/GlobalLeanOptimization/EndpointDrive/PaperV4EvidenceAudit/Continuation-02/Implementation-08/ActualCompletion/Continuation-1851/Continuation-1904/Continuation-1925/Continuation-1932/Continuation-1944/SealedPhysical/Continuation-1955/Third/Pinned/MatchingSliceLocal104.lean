import SliceOpen
import Mathlib.Tactic.Ring

namespace RectangularH3.Boundary
open MvPolynomial

abbrev MatchSliceCol104 (a b r t : ℕ) := SliceCol a b r t ⊕ (Fin t × Fin t)

variable {a b r t : ℕ}

noncomputable def matchSliceMatrix104 (own donor : Fin t ↪ Fin r) :
    Matrix (Fin a × Fin b) (MatchSliceCol104 a b r t) (MvPolynomial (PairVar a b r) ℂ) :=
  fun (i,j) k => match k with
    | .inl u => sliceMatrix a b own (i,j) u
    | .inr (p,q) => X (donor p, .inl i) * X (donor q, .inr j)

/-- A receiving slice gets the complete matched donor rectangle and the
original radial columns; a coordinate specialization covers the exact complement. -/
theorem one_matching_slice104 (own donor : Fin t ↪ Fin r)
    (hdisj : ∀ i j, own i ≠ donor j) (ha : 2*t≤a) (hb : 2*t≤b)
    (hN : (a-t)*(b-t)-t*t ≤ r-2*t) :
    ∃ x : PairVar a b r → ℂ,
      Function.Surjective ((matchSliceMatrix104 own donor).map (eval x)).mulVec := by
  classical
  let ia : Fin t ↪ Fin a := Fin.castLEEmb (by omega)
  let ib : Fin t ↪ Fin b := Fin.castLEEmb (by omega)
  let U : Set (Fin a) := (Set.range ia)ᶜ
  let V : Set (Fin b) := (Set.range ib)ᶜ
  let ja : Fin t ↪ U := ⟨fun p => ⟨⟨t+p.val,by omega⟩,by
    rintro ⟨q,hq⟩
    have hp := congrArg Fin.val hq
    change q.val=t+p.val at hp
    omega⟩,fun p q h => Fin.ext (by
      have hh := congrArg (fun v : U => v.val.val) h
      change t+p.val=t+q.val at hh
      omega)⟩
  let jb : Fin t ↪ V := ⟨fun p => ⟨⟨t+p.val,by omega⟩,by
    rintro ⟨q,hq⟩
    have hp := congrArg Fin.val hq
    change q.val=t+p.val at hp
    omega⟩,fun p q h => Fin.ext (by
      have hh := congrArg (fun v : V => v.val.val) h
      change t+p.val=t+q.val at hh
      omega)⟩
  let cross : Fin t × Fin t ↪ U × V := ja.prodMap jb
  let Z : Set (U × V) := (Set.range cross)ᶜ
  let mark : Fin t ⊕ Fin t ↪ Fin r := ⟨Sum.elim own donor,by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (own.injective h)
      | inr y => exact (hdisj x y h).elim
    | inr x =>
      cases y with
      | inl y => exact (hdisj y x h.symm).elim
      | inr y => exact congrArg Sum.inr (donor.injective h)⟩
  let W : Set (Fin r) := (Set.range mark)ᶜ
  have hcard : Fintype.card Z ≤ Fintype.card W := by
    simpa only [Z,W,U,V,Fintype.card_prod,Fintype.card_sum,Fintype.card_compl_set,
      Fintype.card_range,Fintype.card_fin, two_mul] using hN
  obtain ⟨e⟩ : Nonempty (Z ↪ W) := Function.Embedding.nonempty_of_card_le hcard
  let normal : Z ↪ Fin r := e.trans (Function.Embedding.subtype (· ∈ W))
  have hfree (s : Z) : normal s ∉ Set.range mark := (e s).property
  let δ (u : Fin a) (v : Fin b) (p : Fin a ⊕ Fin b) : ℂ :=
    p.elim (fun i => if i=u then 1 else 0) (fun j => if j=v then 1 else 0)
  let base : Fin r → (Fin a ⊕ Fin b) → ℂ := Function.extend normal
    (fun s => δ s.val.1.val s.val.2.val) (fun _ _ => 0)
  let z : Fin r → (Fin a ⊕ Fin b) → ℂ := Function.extend mark
    (Sum.elim (fun d => δ (ia d) (ib d)) (fun d => δ (ja d).val (jb d).val)) base
  have ho (d : Fin t) : z (own d)=δ (ia d) (ib d) := by
    exact mark.injective.extend_apply _ _ (.inl d)
  have hd (d : Fin t) : z (donor d)=δ (ja d).val (jb d).val := by
    exact mark.injective.extend_apply _ _ (.inr d)
  have hn (s : Z) : z (normal s)=δ s.val.1.val s.val.2.val := by
    unfold z
    rw [Function.extend_apply' _ _ _ (hfree s)]
    exact normal.injective.extend_apply _ _ _
  let vals : PairVar a b r → ℂ := fun (q,s) => z q s
  refine ⟨vals, surjective_of_coordinate_columns _ ?_⟩
  rintro ⟨u,v⟩
  by_cases hu : u ∈ Set.range ia
  · obtain ⟨d,rfl⟩ := hu
    refine ⟨.inl (.inl (d,.inr v)), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matchSliceMatrix104,sliceMatrix,apply_ite,eval_X,map_zero,vals,ho,δ,
      Sum.elim_inl]
    by_cases hi : i=ia d <;> by_cases hj : j=v <;> simp [hi,hj]
  by_cases hv : v ∈ Set.range ib
  · obtain ⟨d,rfl⟩ := hv
    refine ⟨.inl (.inl (d,.inl u)), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matchSliceMatrix104,sliceMatrix,apply_ite,eval_X,map_zero,vals,ho,δ,
      Sum.elim_inr]
    by_cases hi : i=u <;> by_cases hj : j=ib d <;> simp [hi,hj]
  let p : U × V := (⟨u,hu⟩,⟨v,hv⟩)
  by_cases hp : p ∈ Set.range cross
  · obtain ⟨⟨p₀,p₁⟩,h⟩ := hp
    have h₀ : (ja p₀).val=u := congrArg (fun s : U × V => s.1.val) h
    have h₁ : (jb p₁).val=v := congrArg (fun s : U × V => s.2.val) h
    refine ⟨.inr (p₀,p₁), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matchSliceMatrix104,map_mul,eval_X,vals,hd,δ,
      Sum.elim_inl,Sum.elim_inr,h₀,h₁]
    by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]
  let s : Z := ⟨p,hp⟩
  refine ⟨.inl (.inr (normal s)), ?_⟩
  rintro ⟨i,j⟩
  simp only [Matrix.map_apply,matchSliceMatrix104,sliceMatrix,map_mul,eval_X,vals,hn,δ,
    Sum.elim_inl,Sum.elim_inr]
  change (if i=u then (1:ℂ) else 0)*(if j=v then 1 else 0)=_
  by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]

theorem shared_matching_slices104 {c : ℕ}
    (own donor : Fin c → (Fin t ↪ Fin r)) (hdisj : ∀ k i j, own k i≠donor k j)
    (ha : 2*t≤a) (hb : 2*t≤b) (hN : (a-t)*(b-t)-t*t≤r-2*t) :
    ∃ x : PairVar a b r → ℂ, ∀ k : Fin c,
      Function.Surjective ((matchSliceMatrix104 (own k) (donor k)).map (eval x)).mulVec := by
  apply Contact.simultaneous_surjective (I := fun _ : Fin c => Fin a × Fin b)
    (J := fun _ : Fin c => MatchSliceCol104 a b r t) (fun k => matchSliceMatrix104 (own k) (donor k))
  exact fun k => one_matching_slice104 (own k) (donor k) (hdisj k) ha hb hN

#print axioms one_matching_slice104
#print axioms shared_matching_slices104
end RectangularH3.Boundary
