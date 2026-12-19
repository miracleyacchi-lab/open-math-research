import CoreFanLiteralLowPreimage301
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
open scoped Matrix
noncomputable section
variable {a b c r : ℕ}
abbrev P302 a b c r := MvPolynomial (Arm293 a b c r) ℂ
abbrev Col302 a b c := PairArm300 a b ⊕ Fin c
abbrev Row302 a b c := Fin c ⊕ PairArm300 a b
abbrev Frame302 a b c r := (Fin r × Col302 a b c) ⊕ Fin r

def stackBorder302 (f : Fiber293 a b c → P302 a b c r) :
    Matrix (Fin r × Row302 a b c) (Frame302 a b c r) (P302 a b c r) :=
  Matrix.of fun p q => match q with
    | .inl (j,s) => if p.1=j then literalBorder300 p.1 f p.2 s else 0
    | .inr _ => 0

def stackContact302 :
    Matrix (Fin a × Fin b) (Frame302 a b c r) (P302 a b c r) :=
  Matrix.of fun p q => match q with
    | .inl (j,s) => contactImagePoly300 j p s
    | .inr j => X (j,.inl p.1) * X (j,.inr (.inl p.2))

def literalRadial302 (x : Arm293 a b c r → ℂ) (i : Fin r) : Fin a × Fin b → ℂ :=
  fun p => (literalMarkOf294 x).x i p.1 * (literalMarkOf294 x).y i p.2

theorem stack_border_eval302 (f : Fiber293 a b c → P302 a b c r)
    (x : Arm293 a b c r → ℂ) (v : Frame302 a b c r → ℂ) (i : Fin r)
    (j : Row302 a b c) :
    ((stackBorder302 f).map (eval x) *ᵥ v) (i,j) =
      ((literalBorder300 i f).map (eval x) *ᵥ (fun u => v (.inl (i,u)))) j := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    stackBorder302,Matrix.of_apply,Matrix.map_apply,apply_ite (eval x),map_zero,zero_mul,
    ite_mul,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem stack_contact_eval302
    (x : Arm293 a b c r → ℂ) (v : Frame302 a b c r → ℂ) :
    (stackContact302.map (eval x) *ᵥ v) =
      (∑ i : Fin r, (contactImagePoly300 i).map (eval x) *ᵥ (fun u => v (.inl (i,u)))) +
      ∑ i : Fin r, v (.inr i) • literalRadial302 x i := by
  classical
  funext p
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    stackContact302,Matrix.map_apply,literalRadial302,literalMarkOf294,
    Finset.sum_apply,mul_comm]

def actualContactSum302 (f : Fiber293 a b c → P302 a b c r)
    (x : Arm293 a b c r → ℂ) : Submodule ℂ (Fin a × Fin b → ℂ) :=
  (⨆ i : Fin r, (ker ((literalBorder300 i f).map (eval x)).mulVecLin).map
      ((contactImagePoly300 i).map (eval x)).mulVecLin) ⊔
    Submodule.span ℂ (Set.range (literalRadial302 x))

theorem actual_contact_sum_eq302 (f : Fiber293 a b c → P302 a b c r)
    (x : Arm293 a b c r → ℂ) :
    ((ker ((stackBorder302 f).map (eval x)).mulVecLin).map
      ((stackContact302 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval x)).mulVecLin)
      = actualContactSum302 f x := by
  classical
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    change (stackContact302.map (eval x) *ᵥ v) ∈ _
    rw [stack_contact_eval302]
    apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro i _
      apply (show (ker ((literalBorder300 i f).map (eval x)).mulVecLin).map
        ((contactImagePoly300 i).map (eval x)).mulVecLin ≤ actualContactSum302 f x
        from by unfold actualContactSum302; exact (le_iSup (fun j : Fin r => (ker ((literalBorder300 j f).map (eval x)).mulVecLin).map ((contactImagePoly300 j).map (eval x)).mulVecLin) i).trans le_sup_left)
      refine ⟨fun u => v (.inl (i,u)), mem_ker.mpr ?_,rfl⟩
      funext j
      exact (stack_border_eval302 f x v i j).symm.trans (congrFun (mem_ker.mp hv) (i,j))
    · unfold actualContactSum302
      apply Submodule.mem_sup_right
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i,rfl⟩)
  · unfold actualContactSum302
    apply sup_le
    · apply iSup_le
      intro i
      rintro _ ⟨u,hu,rfl⟩
      let v : Frame302 a b c r → ℂ :=
        Sum.elim (fun p => if p.1=i then u p.2 else 0) (fun _ => 0)
      have hv : ∀ k, (fun s => v (.inl (k,s))) = if k=i then u else 0 := by
        intro k; split_ifs with h <;> funext s <;> simp [v,h]
      refine ⟨v,mem_ker.mpr ?_,?_⟩
      · funext ⟨k,j⟩
        change ((stackBorder302 f).map (eval x) *ᵥ v) (k,j) = 0
        rw [stack_border_eval302,hv]
        split_ifs with h
        · subst k; exact congrFun (mem_ker.mp hu) j
        · rw [Matrix.mulVec_zero]; rfl
      · change (stackContact302.map (eval x) *ᵥ v) = _
        rw [stack_contact_eval302]
        simp only [hv, v, Sum.elim_inr,zero_smul,Finset.sum_const_zero,add_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · simp
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      let v : Frame302 a b c r → ℂ :=
        Sum.elim (fun _ => 0) (fun k => if k=i then 1 else 0)
      refine ⟨v,mem_ker.mpr ?_,?_⟩
      · funext ⟨k,j⟩
        change ((stackBorder302 f).map (eval x) *ᵥ v) (k,j) = 0
        rw [stack_border_eval302, show (fun s => v (.inl (k,s))) = 0 from rfl,Matrix.mulVec_zero]
        rfl
      · change (stackContact302.map (eval x) *ᵥ v) = _
        rw [stack_contact_eval302]
        have hz (j : Fin r) : (fun s => v (.inl (j,s))) = 0 := rfl
        simp only [hz,Matrix.mulVec_zero,Finset.sum_const_zero,zero_add]
        simp [v,ite_smul]

theorem contact_sum_polynomial302 (f : Fiber293 a b c → P302 a b c r) :
    ∃ d : ℕ, ∃ Q : Matrix (Fin d) (Fin a × Fin b) (P302 a b c r),
      Generic (fun x => ker (Q.map (eval x)).mulVecLin = actualContactSum302 f x) := by
  obtain ⟨d,Q,h⟩ := fan_polynomial_projected_kernel287 (stackBorder302 f) stackContact302
  exact ⟨d,Q,h.mono fun x hx => hx.trans (actual_contact_sum_eq302 f x)⟩

#print axioms actual_contact_sum_eq302
#print axioms contact_sum_polynomial302
end
end RectangularH3.FortyEight.SmallWide
