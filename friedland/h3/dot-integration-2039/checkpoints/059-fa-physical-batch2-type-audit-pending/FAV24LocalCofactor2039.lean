import FAV24CofactorKernelMatch2039
import FAV24CommonGrid2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

lemma sum_on_embedding2039 {I J R : Type*} [Fintype I] [Fintype J] [AddCommMonoid R]
    (e : I↪J) (f : J→R) (support : ∀j,j∉Set.range e→f j=0) :
    (∑j,f j)=∑i,f (e i) := by
  classical
  calc
    _ = ∑j∈Finset.univ.map e,f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply support
      intro h
      obtain ⟨i,rfl⟩ := h
      exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    _ = _ := Finset.sum_map _ _ _

variable {r b n k d : ℕ} {Q P : Type*} [Fintype Q] [DecidableEq Q]

/-- Actual owner coordinates of the polynomial cofactor W on this
evaluation mark give the exact normalized kernel times its one
determinant, in the genuine actual successor quotient. -/
theorem local_cofactor_normalized2039
    (Y : Fin r→Fin b→ℂ) (s : P→Fin r) (m : P→Fin b→Fin r)
    (src : P→Fin b→Bool) (q0 : P→Q) (qs : P→Fin b→Q)
    (l : Q→Fin r) (hl0 : ∀p,l (q0 p)=s p)
    (hls : ∀p i,src p i=true→l (qs p i)=m p i)
    (p : P) (localQ : Fin n↪Q) (mark : Fin n→Fin r)
    (physical : ∀i,l (localQ i)=mark i)
    (F : Matrix (Fin b) (Fin k) ℂ)
    (killNext : ∀i,src p i=false→Matrix.vecMul (Y (m p i)) F=0)
    (spark : Packet.Spark ((Matrix.of (fun i j=>Y (mark i) j))*F))
    (e : Fin k⊕Fin d≃Fin n) (sel : Fin d)
    (selEq : localQ (e (.inr sel))=q0 p)
    (support : ∀q,cofactorIndexSupport2039 src q0 qs q p→q∈Set.range localQ)
    (disj : ∀i,src p i=true→∀j,localQ (e (.inr j))≠qs p i) :
    (fun i=>cofactorW2039 Y s m src q0 qs (localQ i) p)=
      (fun i=>(packetBasis2039 Y (m p)).det*
        normalizedKernel2039 ((Matrix.of (fun i j=>Y (mark i) j))*F) e sel i) := by
  classical
  let V : Matrix (Fin n) (Fin b) ℂ := fun i=>Y (mark i)
  let w : Fin n→ℂ := fun i=>cofactorW2039 Y s m src q0 qs (localQ i) p
  let t : ℂ := (packetBasis2039 Y (m p)).det
  have hasMass (j : Fin b) :
      Matrix.vecMul w V j=∑i, (if src p i then 0 else
        packetCofactor2039 Y (m p) (s p) i*Y (m p i) j) := by
    change ∑i,cofactorW2039 Y s m src q0 qs (localQ i) p*Y (mark i) j=_
    calc
      _ = ∑q,cofactorW2039 Y s m src q0 qs q p*Y (l q) j := by
        symm
        rw [sum_on_embedding2039 localQ _ (fun q h=>by
          have hh : cofactorW2039 Y s m src q0 qs q p=0 := by
            by_contra hw
            exact h (support q (cofactor_actual_support2039 Y s m src q0 qs q p hw))
          simp [hh])]
        simp [physical]
      _ = ∑v,cofactorG2039 Y s m src v p*Y v j :=
        cofactorWGMass2039 Y s m src q0 qs l hl0 hls p j
      _ = _ := by
        unfold cofactorG2039
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        cases src p i <;> simp [ite_mul]
  have kill : Matrix.vecMul w (V*F)=0 := by
    rw [←Matrix.vecMul_vecMul]
    ext j
    change ∑i,Matrix.vecMul w V i*F i j=0
    simp only [hasMass,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : src p i=true
    · simp [h]
    · have hh : src p i=false := by cases hsrc:src p i <;> simp_all
      simp only [hh,Bool.false_eq_true,if_false,mul_assoc,←Finset.mul_sum]
      have eq := congrFun (killNext i hh) j
      change (∑v,Y (m p i) v*F v j)=0 at eq
      rw [eq,mul_zero]
  have value (j : Fin d) : w (e (.inr j))=if j=sel then t else 0 := by
    by_cases h : j=sel
    · subst j
      change cofactorW2039 Y s m src q0 qs (localQ (e (.inr sel))) p=_
      rw [selEq,if_pos rfl]
      exact cofactorW2039_selected Y s m src q0 qs p
        (fun i hi=>by simpa only [selEq] using disj i hi sel)
    · rw [if_neg h]
      exact cofactorW2039_zero Y s m src q0 qs _ _
        (fun eq=>h (Sum.inr_injective (e.injective (localQ.injective (eq.trans selEq.symm)))))
        (fun i hi=>disj i hi j)
  exact normalizedKernel_scale_unique2039 (V*F) spark e sel t w kill value

#print axioms sum_on_embedding2039
#print axioms local_cofactor_normalized2039
end
end RectangularH3.FA2039S
