import HigherRawRetainedChartGuard1353

namespace RectangularH3.LowDeficit
open Matrix MvPolynomial

/-- The private-rank reference built from literal retained cells. The chosen
splitting uses the very same Y₀ coordinates in all three blocks and the
same residual projection, while the remaining retained atoms are untouched
by all private tests. -/
theorem higher_raw_retained_chart_witness1353
    {H I J D : Type} [Fintype H] [Fintype J] {E : ℕ}
    (i₁ i₂ i₃ : H) (h12 : i₁ ≠ i₂) (h13 : i₃ ≠ i₁) (h23 : i₃ ≠ i₂)
    (e : Fin E ≃ J ⊕ (J ⊕ D)) (d : D ↪ J) :
    ∃ z₀ : HigherCellAtom H I J E → ℂ,
      Function.Injective ((higherHorizontalPair1353 (I:=I) i₁ i₂).map (eval z₀)).mulVec ∧
      Function.Injective ((higherHorizontalPair1353 (I:=I) i₁ i₃).map (eval z₀)).mulVec ∧
      Function.Injective ((higherHorizontalPair1353 (I:=I) i₂ i₃).map (eval z₀)).mulVec ∧
      ∀ h : {h : H // h ≠ i₁ ∧ h ≠ i₂},
        Function.Surjective ((higherHorizontalTriple1353 (I:=I) i₁ i₂ h.val).map (eval z₀)).mulVec := by
  classical
  let M (i : H) (r : J ⊕ (J ⊕ D)) (j : J) : ℂ :=
    match r with
    | .inl k => if i = i₂ then 0 else if j = k then 1 else 0
    | .inr (.inl k) => if i = i₁ then 0 else if j = k then 1 else 0
    | .inr (.inr k) => if i = i₁ ∨ i = i₂ then 0 else if j = d k then 1 else 0
  let z₀ : HigherCellAtom H I J E → ℂ := fun (q,r) =>
    match q with
    | .inl (i,j) => M i (e r) j
    | .inr _ => 0
  let F (i : H) (x : J → ℂ) : J ⊕ (J ⊕ D) → ℂ :=
    Sum.elim (fun k => if i = i₂ then 0 else x k)
      (Sum.elim (fun k => if i = i₁ then 0 else x k)
        (fun k => if i = i₁ ∨ i = i₂ then 0 else x (d k)))
  have hr (i : H) (x : J → ℂ) (r : Fin E) :
      ((higherHorizontalBlock1353 (I:=I) i).map (eval z₀)).mulVec x r = F i x (e r) := by
    change (∑ j, eval z₀ (X (.inl (i,j),r)) * x j) = _
    simp only [MvPolynomial.eval_X]
    change (∑ j, M i (e r) j * x j) = _
    generalize e r = t
    rcases t with k | (k | k)
    · by_cases hh : i=i₂ <;> simp [M,F,hh,ite_mul]
    · by_cases hh : i=i₁ <;> simp [M,F,hh,ite_mul]
    · by_cases hh : i=i₁ ∨ i=i₂ <;> simp [M,F,hh,ite_mul]
  have hpair (i j : H) (x : J ⊕ J → ℂ) (r : Fin E) :
      ((higherHorizontalPair1353 (I:=I) i j).map (eval z₀)).mulVec x r =
        F i (x ∘ Sum.inl) (e r) + F j (x ∘ Sum.inr) (e r) := by
    change (∑ k, eval z₀ (Sum.elim (higherHorizontalBlock1353 (I:=I) i r)
        (higherHorizontalBlock1353 (I:=I) j r) k) * x k) = _
    rw [Fintype.sum_sum_type, ← hr, ← hr]
    rfl
  have htriple (i j k : H) (x : (J ⊕ J) ⊕ J → ℂ) (r : Fin E) :
      ((higherHorizontalTriple1353 (I:=I) i j k).map (eval z₀)).mulVec x r =
        F i (x ∘ Sum.inl ∘ Sum.inl) (e r) +
          F j (x ∘ Sum.inl ∘ Sum.inr) (e r) + F k (x ∘ Sum.inr) (e r) := by
    change (∑ t, eval z₀ (Sum.elim (higherHorizontalPair1353 (I:=I) i j r)
        (higherHorizontalBlock1353 (I:=I) k r) t) * x t) = _
    rw [Fintype.sum_sum_type]
    change ((higherHorizontalPair1353 (I:=I) i j).map (eval z₀)).mulVec (x ∘ Sum.inl) r +
      ((higherHorizontalBlock1353 (I:=I) k).map (eval z₀)).mulVec (x ∘ Sum.inr) r = _
    exact congrArg₂ (· + ·) (hpair i j (x ∘ Sum.inl) r) (hr k (x ∘ Sum.inr) r)
  refine ⟨z₀, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    funext t
    rcases t with j | j
    · have hv := congrFun huv (e.symm (.inl j))
      simpa only [hpair,e.apply_symm_apply,F,Sum.elim_inl,Function.comp_apply,if_neg h12,
        if_pos rfl,if_true,add_zero] using hv
    · have hv := congrFun huv (e.symm (.inr (.inl j)))
      simpa only [hpair,e.apply_symm_apply,F,Sum.elim_inr,Sum.elim_inl,Function.comp_apply,
        if_neg (Ne.symm h12),if_pos rfl,if_true,zero_add] using hv
  · intro u v huv
    have hr' (j : J) : u (.inr j) = v (.inr j) := by
      have hv := congrFun huv (e.symm (.inr (.inl j)))
      simpa [hpair,F,h13] using hv
    funext t
    rcases t with j | j
    · have hv := congrFun huv (e.symm (.inl j))
      simpa [hpair,F,h12,h23,hr' j] using hv
    · exact hr' j
  · intro u v huv
    have hr' (j : J) : u (.inr j) = v (.inr j) := by
      have hv := congrFun huv (e.symm (.inl j))
      simpa [hpair,F,h23] using hv
    funext t
    rcases t with j | j
    · have hv := congrFun huv (e.symm (.inr (.inl j)))
      simpa [hpair,F,Ne.symm h12,h13,hr' j] using hv
    · exact hr' j
  · intro h w
    let z (j : J) : ℂ := if h : j ∈ Set.range d then w (e.symm (.inr (.inr (Classical.choose h)))) else 0
    have hz (k : D) : z (d k) = w (e.symm (.inr (.inr k))) := by
      have hm : d k ∈ Set.range d := Set.mem_range_self k
      rw [show z (d k) = _ from dif_pos hm,
        d.injective (Classical.choose_spec hm)]
    let x : (J ⊕ J) ⊕ J → ℂ := Sum.elim
      (Sum.elim (fun j => w (e.symm (.inl j)) - z j)
        (fun j => w (e.symm (.inr (.inl j))) - z j)) z
    refine ⟨x,?_⟩
    funext r
    rw [htriple]
    conv_rhs => rw [← e.symm_apply_apply r]
    generalize e r = t
    rcases t with j | (j | k)
    · simp [F,x,h12,h.property.2]
    · simp [F,x,Ne.symm h12,h.property.1]
    · simp [F,x,h.property,hz]

#print axioms higher_raw_retained_chart_witness1353
end RectangularH3.LowDeficit
