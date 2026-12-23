import ProjectedTangent
import FourTwoPlaneSlice1405
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- At the actual witness the target third factors form the canonical
frame. The target tangent arms alone imply its own slices vanish and
the original pair annihilators on every slice. -/
theorem side_base_read1442 {b n l:ℕ} 
    (s:Fin n→ℂ) (y:Fin n→Fin b→ℂ)
    (hs:Function.Injective s)
    (hY:Function.Surjective (Matrix.of (fun v j=>y j v)).mulVec)
    (F:Matrix (Fin (n+l)) (Fin 2×Fin b) ℂ)
    (hAnn:∀ a:ArmIndex 2 b (n+l) n,
      (∑ p:Fin (n+l)×(Fin 2×Fin b),
        tangentMatrix (fun j h=>if h=0 then 1 else s j) y
        (fun j=>Pi.single (Fin.castAdd l j) 1) (p.2.1,p.2.2,p.1) a * F p.1 p.2)=0) :
    (∀i:Fin n,F (Fin.castAdd l i)=0) ∧
    ∀i:Fin (n+l),∀j:Fin n,dotProduct (F i) (fun p=>pairMatrix1302 s y p j)=0 := by
  classical
  have hA (j:Fin n) : (∑v,F (Fin.castAdd l j) (1,v)*y j v)=0 := by
    have h:=hAnn (j,.inl (1:Fin 2))
    rw [Fintype.sum_prod_type,Finset.sum_comm] at h
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two,tangentMatrix,Pi.single_apply] at h
    simpa [ite_mul,mul_ite,mul_comm] using h
  have hB (j:Fin n) (v:Fin b) : F (Fin.castAdd l j) (0,v)+s j*F (Fin.castAdd l j) (1,v)=0 := by
    have h:=hAnn (j,.inr (.inl v))
    rw [Fintype.sum_prod_type,Finset.sum_comm] at h
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two,tangentMatrix,Pi.single_apply] at h
    simpa [ite_mul,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq] using h
  have hPair (i:Fin (n+l)) (j:Fin n) :
      dotProduct (F i) (fun p=>pairMatrix1302 s y p j)=0 := by
    have h:=hAnn (j,.inr (.inr i))
    rw [Fintype.sum_prod_type] at h
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two,tangentMatrix,show (1:Fin 2)≠0 by decide,if_false] at h
    simp only [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,pairMatrix1302,show (1:Fin 2)≠0 by decide,if_false]
    simpa [ite_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq,mul_comm,mul_left_comm,mul_assoc] using h
  refine ⟨?_,hPair⟩
  intro i
  apply two_plane_own_slice_zero1405 s hs y hY i (F (Fin.castAdd l i)) (hA i) (hB i)
  intro j
  have hh:=hPair (Fin.castAdd l i) j
  simp only [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,pairMatrix1302,show (1:Fin 2)≠0 by decide,if_false] at hh
  simp only [if_true,one_mul] at hh
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  convert hh using 1
  congr 1
  · apply Finset.sum_congr rfl;intro v _;ring

#print axioms side_base_read1442
end
end RectangularH3.Four.V24
