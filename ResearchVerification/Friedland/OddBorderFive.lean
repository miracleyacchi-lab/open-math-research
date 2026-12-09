import ResearchVerification.Friedland.FiveSliceBorderGadget
import ResearchVerification.Friedland.OddBorderFreeCoordinates

/-! Connect the fixed finite-field certificate to the four actual
old-point equations on five slices and two remaining old coordinates.
The coupled p coefficient is t^3 times q; the certificate variables
are q at the coupled coordinate, p at the free coordinate, q at the
free coordinate. -/

namespace ResearchVerification.Friedland.OddBorderFive

open FiveSliceBorderGadget
open scoped BigOperators

def X (j : Fin 4) (i : Fin 5) : ℂ := (xs j i : ℂ)
def Y (j : Fin 4) (k : Fin 2) : ℂ := (ys j k : ℂ)
def Z (j : Fin 4) (k : Fin 2) : ℂ := (zs j k : ℂ)
def T (i : Fin 5) : ℂ := (slope i : ℂ)

def rowEntry (j h : Fin 4) (k : Fin 3) (i : Fin 5) : ℂ :=
  ![![X j i*Z j 0*T i^3, X j i*Z j 1, 0],
    ![X j i*Z j 0*T i^4, X j i*Z j 1*T i, 0],
    ![X j i*Y j 0, 0, X j i*Y j 1],
    ![X j i*Y j 0*T i^2, 0, X j i*Y j 1*T i^2]] h k

/-- This finite identity checks every entry of the matrix with the
actual row/column numbering used in the modular certificate. -/
theorem entry_eq (j h : Fin 4) (k : Fin 3) (i : Fin 5) :
    (gadget.map (Int.castRingHom ℂ)) (finProdFinEquiv (j,h))
      (finProdFinEquiv (k,i)) = rowEntry j h k i := by
  have hj := j.isLt
  have hh := h.isLt
  have hk := k.isLt
  have hi := i.isLt
  have hr₁ : (finProdFinEquiv (j,h)).val/4=j.val := by
    change (h.val+4*j.val)/4=j.val
    omega
  have hr₂ : (finProdFinEquiv (j,h)).val%4=h.val := by
    change (h.val+4*j.val)%4=h.val
    omega
  have hc₁ : (finProdFinEquiv (k,i)).val/5=k.val := by
    change (i.val+5*k.val)/5=k.val
    omega
  have hc₂ : (finProdFinEquiv (k,i)).val%5=i.val := by
    change (i.val+5*k.val)%5=i.val
    omega
  simp only [Matrix.map_apply,gadget,hr₁,hr₂,hc₁,hc₂]
  fin_cases h <;> fin_cases k <;>
    simp [rowEntry,X,Y,Z,T]

/-- The actual four old-point constraints for the five-slice gadget
eliminate every remaining covector, with the same factors in all rows. -/
theorem five_mixed_zero (p q v w : Fin 5 → ℂ)
    (hrel : ∀ i, p i=T i^3*q i)
    (h0 : ∀ j : Fin 4, (∑ i, X j i*(Z j 0*p i+Z j 1*v i))=0)
    (h1 : ∀ j : Fin 4, (∑ i, T i*X j i*(Z j 0*p i+Z j 1*v i))=0)
    (h2 : ∀ j : Fin 4, (∑ i, X j i*(Y j 0*q i+Y j 1*w i))=0)
    (h3 : ∀ j : Fin 4, (∑ i, T i^2*X j i*(Y j 0*q i+Y j 1*w i))=0) :
    p=0 ∧ q=0 ∧ v=0 ∧ w=0 := by
  let f : Fin 3 → Fin 5 → ℂ := ![q,v,w]
  let g : Fin 15 → ℂ := fun c => f ((finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).symm c).1 ((finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).symm c).2
  have hg : (gadget.map (Int.castRingHom ℂ)).mulVec g=0 := by
    funext r
    obtain ⟨⟨j,h⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).surjective r
    unfold Matrix.mulVec dotProduct
    rw [← (finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).sum_comp]
    simp only [entry_eq,g,Equiv.symm_apply_apply,Fintype.sum_prod_type,Fin.sum_univ_three]
    fin_cases h
    · have hh := h0 j
      simp_rw [hrel] at hh
      simp only [rowEntry,f,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,zero_mul,Finset.sum_const_zero,add_zero]
      rw [← Finset.sum_add_distrib]
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · have hh := h1 j
      simp_rw [hrel] at hh
      simp only [rowEntry,f,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,zero_mul,Finset.sum_const_zero,add_zero]
      rw [← Finset.sum_add_distrib]
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp only [rowEntry,f,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,zero_mul,Finset.sum_const_zero,add_zero]
      rw [← Finset.sum_add_distrib]
      convert h2 j using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp only [rowEntry,f,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,zero_mul,Finset.sum_const_zero,add_zero]
      rw [← Finset.sum_add_distrib]
      convert h3 j using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
  have hg0 : g=0 := injective (by simpa using hg)
  have hf : ∀ k i, f k i=0 := by
    intro k i
    have H := congrFun hg0 (finProdFinEquiv (k,i))
    simpa [g] using H
  have hq : q=0 := funext fun i => hf 0 i
  refine ⟨?_,hq,funext fun i => hf 1 i,funext fun i => hf 2 i⟩
  funext i
  rw [hrel,hq]
  simp

#print axioms five_mixed_zero

end ResearchVerification.Friedland.OddBorderFive
