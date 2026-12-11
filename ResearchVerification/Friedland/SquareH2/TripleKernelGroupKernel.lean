import ResearchVerification.Friedland.SquareH2.TripleKernelGroupMatrix

namespace ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

open Matrix MvPolynomial GroupedCollisionGlue TripleOwnConormal
open TripleMinrankOpen
open scoped BigOperators Classical

variable {m d E : ℕ}

noncomputable abbrev Ker (s t : Fin m → ℂ) (u : Param m d E → ℂ) :=
  LinearMap.ker («partial» s t u).transpose.mulVecLin

/-- Each column is literally one evaluation of the corresponding
original arm. This identity also fixes the transpose convention. -/
theorem column_eval (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m)) (c : Col m d E) :
    (∑ q,F q*«partial» s t u q c)=
      match c with
      | .inl (p,.inl l) => eval3 F (EvenBorderWitness.unit l) (ownY u p) (ownZ u p)
      | .inl (p,.inr (.inl j)) => eval3 F (ownX s t u p) (EvenBorderWitness.unit j) (ownZ u p)
      | .inl (p,.inr (.inr k)) => eval3 F (ownX s t u p) (ownY u p) (EvenBorderWitness.unit k)
      | .inr (r,l) => eval3 F (EvenBorderWitness.unit l)
          (fun i => ext u (r,.inl i)) (fun i => ext u (r,.inr i)) := by
  classical
  rcases c with ⟨p,l|j|k⟩|⟨r,l⟩
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l=q.1 <;> simp [«partial»,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : j=q.2.1 <;> simp [«partial»,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : k=q.2.2 <;> simp [«partial»,tangent,EvenBorderWitness.unit,h,eq_comm]; ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l=q.1 <;> simp [«partial»,EvenBorderWitness.unit,h,eq_comm]; ring

theorem mem_of_tests (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m))
    (hown : Conormal (ownX s t u) (ownY u) (ownZ u) F)
    (hrad : Radial (ext u) F) : F ∈ Ker s t u := by
  rw [LinearMap.mem_ker]
  funext c
  change (∑ q,«partial» s t u q c*F q)=0
  rw [show (∑ q,«partial» s t u q c*F q)=(∑ q,F q*«partial» s t u q c) by
    apply Finset.sum_congr rfl
    intro q _
    exact mul_comm _ _,column_eval]
  rcases c with ⟨p,l|j|k⟩|⟨r,l⟩
  · exact hown.1 p _
  · exact hown.2.1 p _
  · exact hown.2.2 p _
  · change eval3 F (EvenBorderWitness.unit l)
        (fun i => ext u (r,.inl i)) (fun i => ext u (r,.inr i))=0
    rw [EvenBorderWitness.eval_first]
    exact hrad r l

theorem tests_of_mem (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m)) (h : F ∈ Ker s t u) :
    Conormal (ownX s t u) (ownY u) (ownZ u) F ∧ Radial (ext u) F := by
  have hz := LinearMap.mem_ker.mp h
  have H (c : Col m d E) : (∑ q,F q*«partial» s t u q c)=0 := by
    have hc := congrFun hz c
    simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Pi.zero_apply,mul_comm] using hc
  constructor
  · apply TensorBorderDuality.conormal_of_columns
    intro c
    exact H (.inl c)
  · intro r l
    have hc := H (.inr (r,l))
    rw [column_eval] at hc
    change eval3 F (EvenBorderWitness.unit l)
      (fun i => ext u (r,.inl i)) (fun i => ext u (r,.inr i))=0 at hc
    rw [EvenBorderWitness.eval_first] at hc
    exact hc

theorem normalized_of_mem (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m)) (h : F ∈ Ker s t u) :
    Conditions s t F ∧ Radial (ext u) F := by
  obtain ⟨ho,hr⟩ := tests_of_mem s t u F h
  refine ⟨(TripleOwnConormal.conditions_iff s t F).mpr ?_,hr⟩
  exact ⟨fun i a => ho.1 (.inl i) a,
    fun i a => ho.2.1 (.inl i) a,fun i a => ho.2.2 (.inl i) a⟩

/-- The exact rank-nullity identity on the actual overmarked matrix. -/
theorem corank (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    Module.finrank ℂ (Ker s t u)+(«partial» s t u).rank=3*m*m := by
  have h := ((«partial» s t u).transpose.mulVecLin).finrank_range_add_finrank_ker
  change («partial» s t u).transpose.rank+Module.finrank ℂ (Ker s t u)=
    Module.finrank ℂ (Fin 3 × Fin m × Fin m → ℂ) at h
  rw [Matrix.rank_transpose,Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  simpa only [Nat.add_comm,Nat.mul_assoc] using h

theorem capacity_of_rank (s t : Fin m → ℂ) (u : Param m d E → ℂ) (B S : ℕ)
    (h : 3*m*m-(3*B+S)≤(«partial» s t u).rank) :
    Module.finrank ℂ (Ker s t u)≤3*B+S := by
  have H := corank s t u
  omega

#print axioms corank

end ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly
