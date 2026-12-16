import SliceOpen

/-! A true two-block receiver, in the original pair-factor coordinates. -/
namespace RectangularH3.Boundary.Matching
open MvPolynomial

abbrev At (a b r t : ℕ) := SliceCol a b r t ⊕ (Fin t × Fin t)

variable {a b r t : ℕ}

def owners (P : Fin t ⊕ Fin t ↪ Fin r) : Fin t ↪ Fin r :=
  ⟨fun d => P (.inl d), fun _ _ h => Sum.inl.inj (P.injective h)⟩

noncomputable def matrix (P : Fin t ⊕ Fin t ↪ Fin r) :
    Matrix (Fin a × Fin b) (At a b r t) (MvPolynomial (PairVar a b r) ℂ) :=
  fun (i,j) s => match s with
    | .inl q => sliceMatrix a b (owners P) (i,j) q
    | .inr (l,k) => X (P (.inr l), .inl i) * X (P (.inr k), .inr j)

def headSlot (h : t≤a) : Fin t ↪ Fin a := Fin.castLEEmb h

def donorSlot (h : 2*t≤a) : Fin t ↪ Fin a :=
  ⟨fun q => ⟨t+q.val,by have := q.isLt; omega⟩,fun i j he => Fin.ext (by
      have H := congrArg Fin.val he
      change t+i.val=t+j.val at H
      omega)⟩

theorem donor_not_head (h : 2*t≤a) (d : Fin t) :
    donorSlot h d ∉ Set.range (headSlot (by omega : t≤a)) := by
  rintro ⟨j,hj⟩
  have H := congrArg Fin.val hj
  change j.val=t+d.val at H
  have := j.isLt
  omega

def donorTail (h : 2*t≤a) :
    Fin t ↪ ((Set.range (headSlot (by omega : t≤a)))ᶜ : Set (Fin a)) :=
  ⟨fun j => ⟨donorSlot h j,donor_not_head h j⟩,fun _ _ h' =>
      (donorSlot h).injective (congrArg Subtype.val h')⟩

theorem one_matching_slice (P : Fin t ⊕ Fin t ↪ Fin r) (ha : 2*t≤a) (hb : 2*t≤b)
    (hr : (a-t)*(b-t)-t*t≤r-2*t) :
    ∃ x : PairVar a b r → ℂ, Function.Surjective ((matrix (a:=a) (b:=b) P).map (eval x)).mulVec := by
  classical
  let ia : Fin t ↪ Fin a := headSlot (by omega)
  let ib : Fin t ↪ Fin b := headSlot (by omega)
  let U : Set (Fin a) := (Set.range ia)ᶜ
  let V : Set (Fin b) := (Set.range ib)ᶜ
  let W : Set (Fin r) := (Set.range P)ᶜ
  let donor : Fin t × Fin t ↪ U × V := (donorTail ha).prodMap (donorTail hb)
  let C : Set (U × V) := (Set.range donor)ᶜ
  have H : Fintype.card C≤Fintype.card W := by
    simpa only [C,U,V,W,Fintype.card_compl_set,Fintype.card_range,Fintype.card_prod,
      Fintype.card_sum,Fintype.card_fin,two_mul] using hr
  obtain ⟨e⟩ : Nonempty (C ↪ W) := Function.Embedding.nonempty_of_card_le H
  let extra : C ↪ Fin r := e.trans (Function.Embedding.subtype (· ∈ W))
  let delta (u : Fin a) (v : Fin b) (k : Fin a ⊕ Fin b) : ℂ :=
    k.elim (fun i => if i=u then 1 else 0) (fun j => if j=v then 1 else 0)
  let ex : Fin r → (Fin a ⊕ Fin b) → ℂ :=
    Function.extend extra (fun z => delta z.val.1.val z.val.2.val) (fun _ _ => 0)
  let labs : Fin t ⊕ Fin t → (Fin a ⊕ Fin b) → ℂ :=
    Sum.elim (fun d => delta (ia d) (ib d)) (fun d => delta (donorSlot ha d) (donorSlot hb d))
  let val := Function.extend P labs ex
  let raw : PairVar a b r → ℂ := fun (r,k) => val r k
  have ho (d : Fin t) : val ((owners P) d) = delta (ia d) (ib d) :=
    P.injective.extend_apply _ _ (.inl d)
  have hd (d : Fin t) : val (P (.inr d)) = delta (donorSlot ha d) (donorSlot hb d) :=
    P.injective.extend_apply _ _ (.inr d)
  have hx (z : C) : val (extra z) = delta z.val.1.val z.val.2.val := by
    have hE : extra z ∉ Set.range P := (e z).property
    unfold val
    rw [Function.extend_apply' _ _ _ hE]
    exact extra.injective.extend_apply _ _ _
  refine ⟨raw,surjective_of_coordinate_columns _ ?_⟩
  rintro ⟨u,v⟩
  by_cases hu : u∈Set.range ia
  · obtain ⟨d,rfl⟩ := hu
    refine ⟨.inl (.inl (d,.inr v)),?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matrix,sliceMatrix,apply_ite,eval_X,map_zero,raw,ho,delta,Sum.elim_inl]
    by_cases hi : i=ia d <;> by_cases hj : j=v <;> simp [hi,hj]
  by_cases hv : v∈Set.range ib
  · obtain ⟨d,rfl⟩ := hv
    refine ⟨.inl (.inl (d,.inl u)),?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matrix,sliceMatrix,apply_ite,eval_X,map_zero,raw,ho,delta,Sum.elim_inr]
    by_cases hi : i=u <;> by_cases hj : j=ib d <;> simp [hi,hj]
  let z : U × V := (⟨u,hu⟩,⟨v,hv⟩)
  by_cases hz : z∈Set.range donor
  · obtain ⟨⟨l,k⟩,hE⟩ := hz
    have ha' : donorSlot ha l=u := congrArg (fun w : U × V => w.1.val) hE
    have hb' : donorSlot hb k=v := congrArg (fun w : U × V => w.2.val) hE
    refine ⟨.inr (l,k),?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matrix,map_mul,eval_X,raw,hd,delta,Sum.elim_inl,Sum.elim_inr,ha',hb']
    by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]
  · let q : C := ⟨z,hz⟩
    refine ⟨.inl (.inr (extra q)),?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,matrix,sliceMatrix,map_mul,eval_X,raw,hx,delta,Sum.elim_inl,Sum.elim_inr,q,z]
    by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]

#print axioms one_matching_slice
end RectangularH3.Boundary.Matching
