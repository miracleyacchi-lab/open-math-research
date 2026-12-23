import FourS1Extra1015

namespace RectangularH3.Four.S1
open RectangularH3.Nodal RectangularH3.Gale
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]
variable (σ : Equiv.Perm J) (t : J → ℂ)

def expandedLabel (e : Fin 4 ↪ J) : J ⊕ Fin 4 ↪ J × Fin 3 :=
  ⟨Sum.elim (fun j=>(j,0)) (fun i=>(e i,1)),by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · have hh := congrArg Prod.snd h
      cases hh
    · have hh := congrArg Prod.snd h
      cases hh
    · exact congrArg Sum.inr (e.injective (congrArg Prod.fst h))⟩

private theorem moment_four1015 (α : Fin 4→ℂ)
    (h : ∀ k : Fin 4, ∑ i : Fin 4, α i*moment (i.val+1 : ℕ) k=0) :
    ∀ i, α i=0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [Fin.sum_univ_four,moment,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at h0 h1 h2 h3
  intro i
  fin_cases i
  · change α 0=0
    linear_combination (24*h0 - 26*h1 + 9*h2 - h3)/6
  · change α 1=0
    linear_combination (-36*h0 + 57*h1 - 24*h2 + 3*h3)/6
  · change α 2=0
    linear_combination (24*h0 - 42*h1 + 21*h2 - 3*h3)/6
  · change α 3=0
    linear_combination (-6*h0 + 11*h1 - 6*h2 + h3)/6

/-- All first marks and four additional second marks at the same original
pair point satisfy the one-row Gale test. Extra-column moments are
separated first, then the original distinct successor rows. -/
theorem selected_expanded_gale1015 (e : Fin 4 ↪ J)
    (hte : ∀ i, t (e i)=(i.val+1 : ℕ))
    (hti : Function.Injective t) (htnz : ∀ i, t i≠0)
    (hmove : ∀ i, σ i≠i) (hcycle : ∀ i, σ i≠σ.symm i) :
    GaleDirect (expandedLabel e) (fun (_ : Fin 1) (_ : J ⊕ Fin 4)=>1)
      (pairX σ t) pairY := by
  intro F hF hsum
  have hFirst (j : J) : Ann (pairX σ t) pairY (j,0) (F (.inl j)) :=
    hF (.inl j)
  have hExtra (i : Fin 4) : Ann (pairX σ t) pairY (e i,1) (F (.inr i)) :=
    hF (.inr i)
  have hStar (j : J) : F (.inl j) (.inr ())=0 :=
    selected_last_zero0933 σ t hti htnz hmove hcycle (hFirst j)
  have hMom (i : Fin 4) :
      F (.inr i) (.inr ())=fun k=>F (.inr i) (.inr ()) 0*moment (t (e i)) k :=
    extra_star_moment1015 σ t hti hcycle (hExtra i)
  have hZeroMom (k : Fin 4) :
      ∑ i : Fin 4, F (.inr i) (.inr ()) 0*moment (i.val+1 : ℕ) k=0 := by
    have h := hsum 0 (.inr ()) k
    simp only [one_mul,Fintype.sum_sum_type] at h
    have h1 : ∑ i : Fin 4,F (.inr i) (.inr ()) k=0 := by simpa [hStar] using h
    rw [←h1]
    apply Finset.sum_congr rfl
    intro i _
    have hz := congrFun (hMom i) k
    rw [hte i] at hz
    exact hz.symm
  have hc := moment_four1015 (fun i=>F (.inr i) (.inr ()) 0) hZeroMom
  have hZero (i : Fin 4) : F (.inr i)=0 := by
    apply extra_star_zero1015 σ t hti htnz hcycle (hExtra i)
    rw [hMom,hc i]
    funext k
    simp
  have hsum' (r : Fin 1) (b : J ⊕ Unit) (a : Fin 4) :
      ∑ j : J, (1:ℂ)*F (.inl j) b a=0 := by
    have h := hsum r b a
    simpa [Fintype.sum_sum_type,hZero] using h
  have hFirstZero := selected_gale0933 σ t hti htnz hmove hcycle
    (fun j=>F (.inl j)) hFirst hsum'
  intro p
  rcases p with j|i
  · exact hFirstZero j
  · exact hZero i

#print axioms selected_expanded_gale1015
end RectangularH3.Four.S1
