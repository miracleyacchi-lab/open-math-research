import FourS1Rows0933
import GaleCells

namespace RectangularH3.Four.S1
open RectangularH3.Nodal RectangularH3.Gale
open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]

def pairX (σ : Equiv.Perm J) (t : J → ℂ) (p : J × Fin 3) : Fin 4 → ℂ :=
  if p.2=0 then quad (t p.1) (t (σ p.1))
  else if p.2=1 then cubic (t p.1)
  else fun i => quad (t (σ.symm p.1)) (t p.1) i-cubic (t p.1) i

def pairY (p : J × Fin 3) : J ⊕ Unit → ℂ
  | .inl k => if k=p.1 then 1 else 0
  | .inr _ => (p.2.val : ℂ)

variable (σ : Equiv.Perm J) (t : J → ℂ)
variable {j : J} {F : J ⊕ Unit → Fin 4 → ℂ}

theorem radial_eq0933
    (H : Ann (pairX σ t) pairY (j,0) F) (k : J) (l : Fin 3) :
    dot (pairX σ t (k,l)) (F (.inl k))+
      (l.val : ℂ)*dot (pairX σ t (k,l)) (F (.inr ()))=0 := by
  simpa [pairY,Fintype.sum_sum_type,dot,ite_mul] using H.1 (k,l)

theorem selected_row_zero0933
    (H : Ann (pairX σ t) pairY (j,0) F) :
    F (.inl j)=0 := by
  funext i
  simpa [pairY,Fintype.sum_sum_type,ite_mul] using H.2.1 i

theorem selected_test0933
    (H : Ann (pairX σ t) pairY (j,0) F) (k : J ⊕ Unit) :
    dot (quad (t j) (t (σ j))) (F k)=0 := by
  simpa [pairX,dot] using H.2.2 k

/-- A selected label has no component in the extra column. The bridge
to its distinct successor uses the same two marks with weights 1,2. -/
theorem selected_last_zero0933
    (hti : Function.Injective t) (htnz : ∀ i, t i≠0)
    (hmove : ∀ i, σ i≠i) (hcycle : ∀ i, σ i≠σ.symm i)
    (H : Ann (pairX σ t) pairY (j,0) F) :
    F (.inr ())=0 := by
  have hrow := selected_row_zero0933 σ t H
  have h0 := selected_test0933 σ t H (.inr ())
  have h1 := radial_eq0933 σ t H j 1
  have h2 := radial_eq0933 σ t H j 2
  have h1' : dot (cubic (t j)) (F (.inr ()))=0 := by
    simpa [pairX,hrow,dot] using h1
  have h2' : dot (fun i => quad (t (σ.symm j)) (t j) i-cubic (t j) i)
      (F (.inr ()))=0 := by
    have h : (2:ℂ)*dot (fun i => quad (t (σ.symm j)) (t j) i-cubic (t j) i)
        (F (.inr ()))=0 := by simpa [pairX,hrow,dot] using h2
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hn : t (σ j)≠t (σ.symm j) := fun h => hcycle j (hti h)
  have hLine := moment_line_of_three0933 hn (F (.inr ())) h0 h1' h2'
  have hv1 := radial_eq0933 σ t H (σ j) 1
  have hw2 := radial_eq0933 σ t H (σ j) 2
  have hv1' : dot (cubic (t (σ j))) (F (.inl (σ j)))+
      dot (cubic (t (σ j))) (F (.inr ()))=0 := by
    simpa [pairX] using hv1
  have hw2' : dot (fun i => quad (t j) (t (σ j)) i-cubic (t (σ j)) i)
        (F (.inl (σ j)))+
      2*dot (fun i => quad (t j) (t (σ j)) i-cubic (t (σ j)) i)
        (F (.inr ()))=0 := by simpa [pairX] using hw2
  rw [dot_sub_left,dot_sub_left] at hw2'
  have htest := selected_test0933 σ t H (.inl (σ j))
  have hv : dot (cubic (t (σ j))) (F (.inr ()))=0 := by
    linear_combination htest+2*h0-hv1'-hw2'
  rw [hLine,dot_scale_right,cubic_moment] at hv
  have hdiff : t j-t (σ j)≠0 :=
    sub_ne_zero.mpr (fun h => hmove j (hti h.symm))
  have hcoef : F (.inr ()) 0=0 :=
    (mul_eq_zero.mp hv).resolve_right (mul_ne_zero hdiff (pow_ne_zero 2 (htnz j)))
  rw [hLine,hcoef]
  funext i
  simp

/-- At the same actual pair point, the selected annihilator is supported
on its successor column alone. -/
theorem selected_ann_support0933
    (hti : Function.Injective t) (htnz : ∀ i, t i≠0)
    (hmove : ∀ i, σ i≠i) (hcycle : ∀ i, σ i≠σ.symm i)
    (H : Ann (pairX σ t) pairY (j,0) F) (k : J ⊕ Unit)
    (hk : k≠.inl (σ j)) : F k=0 := by
  have hStar := selected_last_zero0933 σ t hti htnz hmove hcycle H
  rcases k with k|u
  · by_cases hkj : k=j
    · subst k
      exact selected_row_zero0933 σ t H
    have hks : k≠σ j := fun h => hk (congrArg Sum.inl h)
    have h0 := radial_eq0933 σ t H k 0
    have h1 := radial_eq0933 σ t H k 1
    have h2 := radial_eq0933 σ t H k 2
    have h0' : dot (quad (t k) (t (σ k))) (F (.inl k))=0 := by
      simpa [pairX,hStar,dot] using h0
    have h1' : dot (cubic (t k)) (F (.inl k))=0 := by
      simpa [pairX,hStar,dot] using h1
    have h2' : dot (fun i => quad (t (σ.symm k)) (t k) i-cubic (t k) i)
        (F (.inl k))=0 := by simpa [pairX,hStar,dot] using h2
    have hn : t (σ k)≠t (σ.symm k) := fun h => hcycle k (hti h)
    have hLine := moment_line_of_three0933 hn (F (.inl k)) h0' h1' h2'
    have ht := selected_test0933 σ t H (.inl k)
    rw [hLine,dot_scale_right,quad_moment] at ht
    have hn0 : t k-t j≠0 := sub_ne_zero.mpr (fun h => hkj (hti h))
    have hn1 : t k-t (σ j)≠0 := sub_ne_zero.mpr (fun h => hks (hti h))
    have hz : F (.inl k) 0=0 := (mul_eq_zero.mp ht).resolve_right (mul_ne_zero hn0 hn1)
    rw [hLine,hz]
    funext i
    simp
  · cases u
    exact hStar

/-- The sum of the selected matrices is zero only when all are zero:
their actual surviving rows are pairwise distinct. -/
theorem selected_gale0933
    (hti : Function.Injective t) (htnz : ∀ i, t i≠0)
    (hmove : ∀ i, σ i≠i) (hcycle : ∀ i, σ i≠σ.symm i) :
    GaleDirect (fun j : J => (j,(0:Fin 3))) (fun (_ : Fin 1) (_ : J) => 1)
      (pairX σ t) pairY := by
  intro F hF hsum j
  funext k i
  by_cases hk : k=.inl (σ j)
  · subst k
    have hh := hsum 0 (.inl (σ j)) i
    rw [Finset.sum_eq_single j] at hh
    · simpa using hh
    · intro p _ hne
      have hn : (Sum.inl (σ j) : J⊕Unit)≠.inl (σ p) := by
        intro h
        exact hne (σ.injective (Sum.inl.inj h)).symm
      rw [selected_ann_support0933 σ t hti htnz hmove hcycle (hF p) _ hn]
      simp
    · simp
  · rw [selected_ann_support0933 σ t hti htnz hmove hcycle (hF j) k hk]
    rfl

#print axioms selected_last_zero0933
#print axioms selected_ann_support0933
#print axioms selected_gale0933
end RectangularH3.Four.S1
