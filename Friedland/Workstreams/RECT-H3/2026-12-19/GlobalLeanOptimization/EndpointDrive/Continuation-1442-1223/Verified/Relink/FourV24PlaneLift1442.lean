import ProjectedTangent
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

def planeLift1442 {b c:ℕ} (E:Fin 2↪Fin 4) (T:Fin c×(Fin 2×Fin b)→ℂ) :
    TensorIndex 4 b c→ℂ :=
  fun (h,v,k)=>∑ i:Fin 2,if E i=h then T (k,(i,v)) else 0

def planeRestrict1442 {b c:ℕ} (E:Fin 2↪Fin 4) (F:TensorIndex 4 b c→ℂ) :
    Fin c×(Fin 2×Fin b)→ℂ := fun (k,(h,v))=>F (E h,v,k)

theorem planeLift_eval1442 {b c:ℕ} (E:Fin 2↪Fin 4)
    (F:TensorIndex 4 b c→ℂ) (T:Fin c×(Fin 2×Fin b)→ℂ) :
    dotProduct F (planeLift1442 E T)=dotProduct (planeRestrict1442 E F) T := by
  classical
  simp only [dotProduct,planeLift1442,planeRestrict1442,Fintype.sum_prod_type,Finset.mul_sum]
  calc
    _=∑ h:Fin 4,∑ i:Fin 2,∑ v:Fin b,∑ k:Fin c,
      F (h,v,k)*(if E i=h then T (k,(i,v)) else 0) := by
      apply Finset.sum_congr rfl
      intro h _
      calc
        _=∑ v:Fin b,∑ i:Fin 2,∑ k:Fin c,
            F (h,v,k)*(if E i=h then T (k,(i,v)) else 0) := by
          apply Finset.sum_congr rfl;intro v _
          rw [Finset.sum_comm]
        _=_:=Finset.sum_comm
    _=∑ i:Fin 2,∑ v:Fin b,∑ k:Fin c,F (E i,v,k)*T (k,(i,v)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [mul_ite,mul_zero]
      rw [Finset.sum_eq_single (E i)]
      · simp
      · intro h _ hne
        simp [Ne.symm hne]
      · simp
    _=∑ i:Fin 2,∑ k:Fin c,∑ v:Fin b,F (E i,v,k)*T (k,(i,v)) := by
      apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_comm]
    _=_ := Finset.sum_comm

/-- Lift the selected target tangent column to the original four axes. -/
theorem plane_target_col1442 {b c n r:ℕ}
    (E:Fin 2↪Fin 4) (H:Fin n↪Fin r) (s:Fin n→ℂ)
    (x:Fin r→Fin 4→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ)
    (hx:∀j h,x (H j) h=∑i:Fin 2,if E i=h then (if i=0 then 1 else s j) else 0)
    (a:ArmIndex 2 b c n) :
    planeLift1442 E (fun p=>tangentMatrix (fun j h=>if h=0 then 1 else s j)
      (y∘H) (z∘H) (p.2.1,p.2.2,p.1) a)=
    (fun p=>tangentMatrix x y z p (H a.1, a.2.map E id)) := by
  classical
  funext ⟨h,v,k⟩
  rcases a with ⟨j,h'|v'|k'⟩
  · simp only [planeLift1442,tangentMatrix,Function.comp_apply,Sum.map_inl]
    rw [Finset.sum_eq_single h']
    · simp
    · intro a _ hne
      simp [Ne.symm hne]
    · simp
  · simp only [planeLift1442,tangentMatrix,Function.comp_apply,Sum.map_inr,id_eq]
    by_cases he:v'=v
    · simp only [if_pos he,hx]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    · simp [he]
  · simp only [planeLift1442,tangentMatrix,Function.comp_apply,Sum.map_inr,id_eq]
    by_cases he:k'=k
    · simp only [if_pos he,hx]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    · simp [he]

/-- Source ordinary columns are literal A arms in the receiving plane;
there is one column for each real source label. -/
theorem plane_source_col1442 {b c r:ℕ}
    (E:Fin 2↪Fin 4) (x:Fin r→Fin 4→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ)
    (j:Fin r) (i:Fin 2) :
    planeLift1442 E (fun p=>(if p.2.1=i then y j p.2.2 else 0)*z j p.1)=
      fun p=>tangentMatrix x y z p (j,.inl (E i)) := by
  classical
  funext ⟨h,v,k⟩
  simp only [planeLift1442,tangentMatrix]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hne
    simp [hne]
  · simp

#print axioms planeLift_eval1442
#print axioms plane_target_col1442
#print axioms plane_source_col1442
end
end RectangularH3.Four.V24
