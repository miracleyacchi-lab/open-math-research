import NonUniformSliceLocal110

/-! Allow repeated side coordinates, requiring only the selected crossed
cells to be distinct. This is strictly weaker than making each donor's
row and column coordinates globally disjoint. -/
namespace RectangularH3.Boundary
open MvPolynomial

variable {a b r t n : ℕ}

theorem one_sparse_layout110 (own : Fin t ↪ Fin r) (donor : Fin n ↪ Fin r)
    (S : Finset (Fin n × Fin n)) (α : Fin n → Fin (a-t)) (β : Fin n → Fin (b-t))
    (hinj : Function.Injective (fun q : S => (α q.val.1,β q.val.2)))
    (hdisj : ∀ i j, own i ≠ donor j) (ha : t≤a) (hb : t≤b)
    (hN : (a-t)*(b-t)-S.card ≤ r-(t+n)) :
    ∃ x : PairVar a b r → ℂ,
      Function.Surjective ((sparseSliceMatrix110 own donor S).map (eval x)).mulVec := by
  classical
  let ia : Fin t ↪ Fin a := Fin.castLEEmb (by omega)
  let ib : Fin t ↪ Fin b := Fin.castLEEmb (by omega)
  let U : Set (Fin a) := (Set.range ia)ᶜ
  let V : Set (Fin b) := (Set.range ib)ᶜ
  let ja (p : Fin (a-t)) : U := ⟨⟨t+p.val,by
    have hp := p.isLt
    omega⟩,by
    rintro ⟨q,hq⟩
    have hp := congrArg Fin.val hq
    change q.val=t+p.val at hp
    omega⟩
  let jb (p : Fin (b-t)) : V := ⟨⟨t+p.val,by
    have hp := p.isLt
    omega⟩,by
    rintro ⟨q,hq⟩
    have hp := congrArg Fin.val hq
    change q.val=t+p.val at hp
    omega⟩
  let cross : S ↪ U × V := ⟨fun q => (ja (α q.val.1),jb (β q.val.2)),by
    intro i j h
    apply hinj
    apply Prod.ext
    · apply Fin.ext
      have he := congrArg (fun w : U × V => w.1.val.val) h
      change t+(α i.val.1).val=t+(α j.val.1).val at he
      change (α i.val.1).val=(α j.val.1).val
      omega
    · apply Fin.ext
      have he := congrArg (fun w : U × V => w.2.val.val) h
      change t+(β i.val.2).val=t+(β j.val.2).val at he
      change (β i.val.2).val=(β j.val.2).val
      omega⟩
  let Z : Set (U × V) := (Set.range cross)ᶜ
  let mark : Fin t ⊕ Fin n ↪ Fin r := ⟨Sum.elim own donor,by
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
      Fintype.card_range,Fintype.card_fin,Fintype.card_coe] using hN
  obtain ⟨e⟩ : Nonempty (Z ↪ W) := Function.Embedding.nonempty_of_card_le hcard
  let normal : Z ↪ Fin r := e.trans (Function.Embedding.subtype (· ∈ W))
  have hfree (s : Z) : normal s ∉ Set.range mark := (e s).property
  let δ (u : Fin a) (v : Fin b) (p : Fin a ⊕ Fin b) : ℂ :=
    p.elim (fun i => if i=u then 1 else 0) (fun j => if j=v then 1 else 0)
  let base : Fin r → (Fin a ⊕ Fin b) → ℂ := Function.extend normal
    (fun s => δ s.val.1.val s.val.2.val) (fun _ _ => 0)
  let z : Fin r → (Fin a ⊕ Fin b) → ℂ := Function.extend mark
    (Sum.elim (fun d => δ (ia d) (ib d)) (fun d => δ (ja (α d)).val (jb (β d)).val)) base
  have ho (d : Fin t) : z (own d)=δ (ia d) (ib d) := by
    exact mark.injective.extend_apply _ _ (.inl d)
  have hd (d : Fin n) : z (donor d)=δ (ja (α d)).val (jb (β d)).val := by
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
    simp only [Matrix.map_apply,sparseSliceMatrix110,sliceMatrix,apply_ite,eval_X,map_zero,vals,ho,δ,
      Sum.elim_inl]
    by_cases hi : i=ia d <;> by_cases hj : j=v <;> simp [hi,hj]
  by_cases hv : v ∈ Set.range ib
  · obtain ⟨d,rfl⟩ := hv
    refine ⟨.inl (.inl (d,.inl u)), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,sparseSliceMatrix110,sliceMatrix,apply_ite,eval_X,map_zero,vals,ho,δ,
      Sum.elim_inr]
    by_cases hi : i=u <;> by_cases hj : j=ib d <;> simp [hi,hj]
  let p : U × V := (⟨u,hu⟩,⟨v,hv⟩)
  by_cases hp : p ∈ Set.range cross
  · obtain ⟨q,h⟩ := hp
    have h₀ : (ja (α q.val.1)).val=u := congrArg (fun s : U × V => s.1.val) h
    have h₁ : (jb (β q.val.2)).val=v := congrArg (fun s : U × V => s.2.val) h
    refine ⟨.inr q, ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,sparseSliceMatrix110,map_mul,eval_X,vals,hd,δ,
      Sum.elim_inl,Sum.elim_inr,h₀,h₁]
    by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]
  let s : Z := ⟨p,hp⟩
  refine ⟨.inl (.inr (normal s)), ?_⟩
  rintro ⟨i,j⟩
  simp only [Matrix.map_apply,sparseSliceMatrix110,sliceMatrix,map_mul,eval_X,vals,hn,δ,
    Sum.elim_inl,Sum.elim_inr]
  change (if i=u then (1:ℂ) else 0)*(if j=v then 1 else 0)=_
  by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]

theorem shared_sparse_layout110 {c : ℕ} (t n : Fin c → ℕ)
    (own : ∀ k, Fin (t k) ↪ Fin r) (donor : ∀ k, Fin (n k) ↪ Fin r)
    (S : ∀ k, Finset (Fin (n k) × Fin (n k)))
    (α : ∀ k, Fin (n k) → Fin (a-t k)) (β : ∀ k, Fin (n k) → Fin (b-t k))
    (hinj : ∀ k, Function.Injective (fun q : S k => (α k q.val.1,β k q.val.2)))
    (hdisj : ∀ k i j, own k i≠donor k j)
    (ha : ∀ k, t k≤a) (hb : ∀ k,t k≤b)
    (hN : ∀ k,(a-t k)*(b-t k)-(S k).card≤r-(t k+n k)) :
    ∃ x : PairVar a b r → ℂ, ∀ k : Fin c,
      Function.Surjective ((sparseSliceMatrix110 (own k) (donor k) (S k)).map (eval x)).mulVec := by
  let mats (k : Fin c) := sparseSliceMatrix110 (a:=a) (b:=b) (own k) (donor k) (S k)
  exact Contact.simultaneous_surjective (I := fun _ : Fin c => Fin a × Fin b)
    (J := fun k : Fin c => SparseSliceCol110 a b r (t k) (S k)) mats
    (fun k => one_sparse_layout110 (own k) (donor k) (S k) (α k) (β k) (hinj k)
      (hdisj k) (ha k) (hb k) (hN k))

#print axioms one_sparse_layout110
#print axioms shared_sparse_layout110
end RectangularH3.Boundary
