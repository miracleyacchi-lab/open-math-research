import MatchingSliceMatrix

namespace RectangularH3.Boundary.Matching
open MvPolynomial

variable {a b r t d : ℕ}

def receiverOwners (P : Fin t ⊕ Fin d ↪ Fin r) : Fin t ↪ Fin r :=
  ⟨fun i => P (.inl i), fun _ _ h => Sum.inl.inj (P.injective h)⟩

abbrev ExteriorCol (a b r t d : ℕ) := SliceCol a b r t ⊕ (Fin a × Fin d)

/-- Ordinary rows plus the entire right-arm space for each incident donor
label. The donor argument must justify supplying the latter; this module
only constructs the receiver chart. -/
noncomputable def exteriorMatrix (P : Fin t ⊕ Fin d ↪ Fin r) :
    Matrix (Fin a × Fin b) (ExteriorCol a b r t d) (MvPolynomial (PairVar a b r) ℂ) :=
  fun (i,j) s => match s with
    | .inl q => sliceMatrix a b (receiverOwners P) (i,j) q
    | .inr (u,k) => if i=u then X (P (.inr k), .inr j) else 0

def exteriorDonorSlot (h : t+d≤b) : Fin d ↪ Fin b :=
  ⟨fun q => ⟨t+q.val,by have := q.isLt; omega⟩,fun i j he => Fin.ext (by
      have H := congrArg Fin.val he
      change t+i.val=t+j.val at H
      omega)⟩

def exteriorAllSlots (h : t+d≤b) : Fin t ⊕ Fin d ↪ Fin b :=
  ⟨Sum.elim (headSlot (by omega)) (exteriorDonorSlot h),by
    rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl ((headSlot (by omega : t ≤ b)).injective hij)
    · have H := congrArg Fin.val hij
      change i.val = t + j.val at H
      have := i.isLt
      omega
    · have H := congrArg Fin.val hij
      change t + i.val = j.val at H
      have := j.isLt
      omega
    · exact congrArg Sum.inr ((exteriorDonorSlot h).injective hij)⟩

theorem exterior_chart (P : Fin t ⊕ Fin d ↪ Fin r)
    (ha : t≤a) (hb : t+d≤b) (hr : (a-t)*(b-(t+d))≤r-(t+d)) :
    ∃ x : PairVar a b r → ℂ,
      Function.Surjective ((exteriorMatrix (a:=a) (b:=b) P).map (eval x)).mulVec := by
  classical
  let ia : Fin t ↪ Fin a := headSlot ha
  let ib := exteriorAllSlots hb
  let U : Set (Fin a) := (Set.range ia)ᶜ
  let V : Set (Fin b) := (Set.range ib)ᶜ
  let W : Set (Fin r) := (Set.range P)ᶜ
  have H : Fintype.card (U × V) ≤ Fintype.card W := by
    simpa only [U,V,W,Fintype.card_compl_set,Fintype.card_range,Fintype.card_prod,
      Fintype.card_sum,Fintype.card_fin] using hr
  obtain ⟨e⟩ : Nonempty ((U × V) ↪ W) := Function.Embedding.nonempty_of_card_le H
  let extra : U × V ↪ Fin r := e.trans (Function.Embedding.subtype (· ∈ W))
  let delta (u : Fin a) (v : Fin b) (k : Fin a ⊕ Fin b) : ℂ :=
    k.elim (fun i => if i=u then 1 else 0) (fun j => if j=v then 1 else 0)
  let ex : Fin r → (Fin a ⊕ Fin b) → ℂ :=
    Function.extend extra (fun z => delta z.1.val z.2.val) (fun _ _ => 0)
  -- Assigning the donor's left coordinates is unnecessary.
  let labs' : Fin t ⊕ Fin d → (Fin a ⊕ Fin b) → ℂ :=
    fun s => s.elim (fun i => delta (ia i) (ib (.inl i)))
      (fun j k => k.elim (fun _ => 0) (fun v => if v = ib (.inr j) then 1 else 0))
  let val := Function.extend P labs' ex
  let raw : PairVar a b r → ℂ := fun (r,k) => val r k
  have ho (l : Fin t) : val ((receiverOwners P) l) = delta (ia l) (ib (.inl l)) :=
    P.injective.extend_apply _ _ (.inl l)
  have hd (l : Fin d) (j : Fin b) :
      val (P (.inr l)) (.inr j) = (if j = ib (.inr l) then 1 else 0) := by
    unfold val
    rw [P.injective.extend_apply]
    rfl
  have hx (z : U × V) : val (extra z) = delta z.1.val z.2.val := by
    have hE : extra z ∉ Set.range P := (e z).property
    unfold val
    rw [Function.extend_apply' _ _ _ hE]
    exact extra.injective.extend_apply _ _ _
  refine ⟨raw,surjective_of_coordinate_columns _ ?_⟩
  rintro ⟨u,v⟩
  by_cases hu : u∈Set.range ia
  · obtain ⟨l,rfl⟩ := hu
    refine ⟨.inl (.inl (l,.inr v)),?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,exteriorMatrix,sliceMatrix,apply_ite,eval_X,map_zero,
      raw,ho,delta,Sum.elim_inl]
    by_cases hi : i=ia l <;> by_cases hj : j=v <;> simp [hi,hj]
  by_cases hv : v∈Set.range ib
  · obtain ⟨l,rfl⟩ := hv
    cases l with
    | inl l =>
      refine ⟨.inl (.inl (l,.inl u)),?_⟩
      rintro ⟨i,j⟩
      simp only [Matrix.map_apply,exteriorMatrix,sliceMatrix,apply_ite,eval_X,map_zero,
        raw,ho,delta,Sum.elim_inr]
      by_cases hi : i=u <;> by_cases hj : j=ib (.inl l) <;> simp [hi,hj]
    | inr l =>
      refine ⟨.inr (u,l),?_⟩
      rintro ⟨i,j⟩
      simp only [Matrix.map_apply,exteriorMatrix,apply_ite,eval_X,map_zero,raw,hd]
      by_cases hi : i=u <;> by_cases hj : j=ib (.inr l) <;> simp [hi,hj]
  · let z : U × V := (⟨u,hu⟩,⟨v,hv⟩)
    refine ⟨.inl (.inr (extra z)),?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply,exteriorMatrix,sliceMatrix,map_mul,eval_X,raw,hx,
      delta,Sum.elim_inl,Sum.elim_inr,z]
    by_cases hi : i=u <;> by_cases hj : j=v <;> simp [hi,hj]

#print axioms exterior_chart
end RectangularH3.Boundary.Matching
