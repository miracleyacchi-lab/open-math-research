import FourS1Actual0933

namespace RectangularH3.Four.S1
open RectangularH3.Nodal RectangularH3.Gale
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]
variable (σ : Equiv.Perm J) (t : J → ℂ)
variable {j : J} {F : J ⊕ Unit → Fin 4 → ℂ}

theorem extra_radial1015 (H : Ann (pairX σ t) pairY (j,1) F) (k : J) (l : Fin 3) :
    dot (pairX σ t (k,l)) (F (.inl k))+
      (l.val : ℂ)*dot (pairX σ t (k,l)) (F (.inr ()))=0 := by
  simpa [pairY,Fintype.sum_sum_type,dot,ite_mul] using H.1 (k,l)

theorem extra_selected1015 (H : Ann (pairX σ t) pairY (j,1) F) :
    F (.inl j)=fun i=> -F (.inr ()) i := by
  funext i
  have h : F (.inl j) i+F (.inr ()) i=0 := by
    simpa [pairY,Fintype.sum_sum_type,ite_mul] using H.2.1 i
  linear_combination h

theorem extra_test1015 (H : Ann (pairX σ t) pairY (j,1) F) (k : J ⊕ Unit) :
    dot (cubic (t j)) (F k)=0 := by
  simpa [pairX,dot] using H.2.2 k

/-- The second mark of each existing group is controlled by the single
moment line in the shared column; this uses the same original pair point. -/
theorem extra_star_moment1015 (hti : Function.Injective t)
    (hcycle : ∀ i, σ i≠σ.symm i)
    (H : Ann (pairX σ t) pairY (j,1) F) :
    F (.inr ())=fun i=>F (.inr ()) 0*moment (t j) i := by
  have hsel := extra_selected1015 σ t H
  have h0 := extra_radial1015 σ t H j 0
  have h2 := extra_radial1015 σ t H j 2
  have h0' : dot (quad (t j) (t (σ j))) (F (.inr ()))=0 := by
    simpa [pairX,hsel,dot,mul_neg,Finset.sum_neg_distrib] using h0
  have h2' : dot (fun i=>quad (t (σ.symm j)) (t j) i-cubic (t j) i)
      (F (.inr ()))=0 := by
    have h : -(dot (fun i=>quad (t (σ.symm j)) (t j) i-cubic (t j) i)
        (F (.inr ())))+2*dot (fun i=>quad (t (σ.symm j)) (t j) i-cubic (t j) i)
        (F (.inr ()))=0 := by
      simpa [pairX,hsel,dot,mul_neg,Finset.sum_neg_distrib] using h2
    linear_combination h
  exact moment_line_of_three0933 (fun h=>hcycle j (hti h)) _
    h0' (extra_test1015 σ t H (.inr ())) h2'

theorem extra_star_zero1015 (hti : Function.Injective t) (htnz : ∀ i, t i≠0)
    (hcycle : ∀ i, σ i≠σ.symm i)
    (H : Ann (pairX σ t) pairY (j,1) F) (hStar : F (.inr ())=0) :
    F=0 := by
  funext k
  rcases k with k|u
  · by_cases hkj : k=j
    · subst k
      rw [extra_selected1015 σ t H,hStar]
      funext i
      simp
    have h0 := extra_radial1015 σ t H k 0
    have h1 := extra_radial1015 σ t H k 1
    have h2 := extra_radial1015 σ t H k 2
    have h0' : dot (quad (t k) (t (σ k))) (F (.inl k))=0 := by
      simpa [pairX,hStar,dot] using h0
    have h1' : dot (cubic (t k)) (F (.inl k))=0 := by
      simpa [pairX,hStar,dot] using h1
    have h2' : dot (fun i => quad (t (σ.symm k)) (t k) i-cubic (t k) i)
        (F (.inl k))=0 := by
      simpa [pairX,hStar,dot] using h2
    have hn : t (σ k)≠t (σ.symm k) := fun h=>hcycle k (hti h)
    have hLine := moment_line_of_three0933 hn (F (.inl k)) h0' h1' h2'
    have ht := extra_test1015 σ t H (.inl k)
    rw [hLine,dot_scale_right,cubic_moment] at ht
    have hn0 : t k-t j≠0 := sub_ne_zero.mpr (fun h=>hkj (hti h))
    have hz : F (.inl k) 0=0 := (mul_eq_zero.mp ht).resolve_right
      (mul_ne_zero hn0 (pow_ne_zero 2 (htnz k)))
    rw [hLine,hz]
    funext i
    simp
  · cases u
    exact hStar

#print axioms extra_star_moment1015
#print axioms extra_star_zero1015
end RectangularH3.Four.S1
