import CoreFanLowChartBudget313
import CoreFanContactExtended308
import CoreFanMotionJointRank306

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ} {σ : Type*}

def filteredContactRows461 (U : Finset (Fin r)) :
    Matrix (Fin a × Fin b) (Frame302 a b c r) (MvPolynomial (Arm293 a b c r) ℂ) :=
  Matrix.of fun p q => match q with
    | .inl (i,k) => if i∈U then stackContact302 p (.inl (i,k)) else 0
    | .inr i => stackContact302 p (.inr i)

def filteredContactSpace461
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ)
    (x : Arm293 a b c r → ℂ) (U : Finset (Fin r)) : Submodule ℂ (Fin a × Fin b → ℂ) :=
  (⨆ i : U, (ker ((literalBorder300 i.val f).map (eval x)).mulVecLin).map
      ((contactImagePoly300 i.val).map (eval x)).mulVecLin) ⊔ rawRadialSpan313 x

theorem filtered_contact_mulvec461
    (x : Arm293 a b c r → ℂ) (U : Finset (Fin r)) (v : Frame302 a b c r → ℂ) :
    ((filteredContactRows461 U).map (eval x) *ᵥ v) =
      (∑ i ∈ U, (contactImagePoly300 i).map (eval x) *ᵥ (fun u => v (.inl (i,u)))) +
      ∑ i : Fin r, v (.inr i) • literalRadial302 x i := by
  classical
  funext p
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    filteredContactRows461, Matrix.map_apply,Matrix.of_apply,apply_ite (eval x),map_zero,
    stackContact302,literalRadial302,literalMarkOf294,Finset.sum_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  congr 1
  · have hSel : (Finset.univ.filter fun j => j∈U)=U := by ext j; simp
    conv_rhs => rw [← hSel,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i∈U <;> simp [hi]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,eval_X]
    ring

theorem filtered_contact_space_eq461
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ)
    (x : Arm293 a b c r → ℂ) (U : Finset (Fin r)) :
    ((ker ((stackBorder302 f).map (eval x)).mulVecLin).map
      ((filteredContactRows461 U).map (eval x)).mulVecLin)=filteredContactSpace461 f x U := by
  classical
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    change ((filteredContactRows461 U).map (eval x) *ᵥ v) ∈ _
    rw [filtered_contact_mulvec461]
    apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro i hi
      apply (le_iSup (fun j : U => (ker ((literalBorder300 j.val f).map (eval x)).mulVecLin).map
        ((contactImagePoly300 j.val).map (eval x)).mulVecLin) ⟨i,hi⟩).trans le_sup_left
      refine ⟨fun u => v (.inl (i,u)),mem_ker.mpr ?_,rfl⟩
      funext j
      exact (stack_border_eval302 f x v i j).symm.trans (congrFun (mem_ker.mp hv) (i,j))
    · apply Submodule.mem_sup_right
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i,rfl⟩)
  · apply sup_le
    · apply iSup_le
      rintro ⟨i,hi⟩ _ ⟨v,hv,rfl⟩
      let w : Frame302 a b c r → ℂ :=
        Sum.elim (fun p => if p.1=i then v p.2 else 0) (fun _ => 0)
      have hw : ∀ k, (fun s => w (.inl (k,s))) = if k=i then v else 0 := by
        intro k
        split_ifs with h <;> funext j <;> simp [w,h]
      refine ⟨w,mem_ker.mpr ?_,?_⟩
      · funext ⟨k,j⟩
        change ((stackBorder302 f).map (eval x) *ᵥ w) (k,j)=0
        rw [stack_border_eval302,hw]
        split_ifs with h
        · subst k
          exact congrFun (mem_ker.mp hv) j
        · simp
      · change ((filteredContactRows461 U).map (eval x) *ᵥ w)=_
        rw [filtered_contact_mulvec461]
        simp only [hw,w,Sum.elim_inr,zero_smul,Finset.sum_const_zero,add_zero]
        rw [Finset.sum_eq_single_of_mem i hi]
        · simp
        · intro j _ hj
          simp [hj]
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      let w : Frame302 a b c r → ℂ :=
        Sum.elim (fun _ => 0) (fun k => if k=i then 1 else 0)
      refine ⟨w,mem_ker.mpr ?_,?_⟩
      · funext ⟨k,j⟩
        change ((stackBorder302 f).map (eval x) *ᵥ w) (k,j)=0
        rw [stack_border_eval302,show (fun s => w (.inl (k,s))) = 0 from rfl,Matrix.mulVec_zero]
        rfl
      · change ((filteredContactRows461 U).map (eval x) *ᵥ w)=_
        rw [filtered_contact_mulvec461]
        have hz (j : Fin r) : (fun s => w (.inl (j,s)))=0 := rfl
        simp only [hz,Matrix.mulVec_zero,Finset.sum_const_zero,zero_add]
        simp [w,ite_smul]

#print axioms filtered_contact_space_eq461
end
end RectangularH3.FortyEight.SmallWide
