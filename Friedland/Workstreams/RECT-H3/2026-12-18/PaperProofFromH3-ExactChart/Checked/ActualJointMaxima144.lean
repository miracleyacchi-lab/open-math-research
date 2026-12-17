import ActualMaxSupportProfile144

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c : ℕ}

/-- Produce an attained global maximum rank test on the actual conormal
incidence over maximal-Jacobian marks. The minor is nonzero at one witness,
and forces equality at every point of this incidence. -/
theorem actualJointMaximumTest144 {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J (MvPolynomial (JointVars144 r a b c) ℂ)) :
    ∃ (d : ℕ) (f : MvPolynomial (JointVars144 r a b c) ℂ),
      (∃ (z : Marks r a b c → ℂ) (v : TensorIndex a b c → ℂ),
        MaxJac144 r z ∧ IsConormal133 z v ∧ eval (Sum.elim z v) f ≠ 0) ∧
      ∀ (z : Marks r a b c → ℂ) (v : TensorIndex a b c → ℂ),
        MaxJac144 r z → IsConormal133 z v →
        (A.map (eval (Sum.elim z v))).rank ≤ d ∧
          (eval (Sum.elim z v) f ≠ 0 → (A.map (eval (Sum.elim z v))).rank = d) := by
  classical
  let fRank (z : Marks r a b c → ℂ) (v : TensorIndex a b c → ℂ) :=
    (A.map (eval (Sum.elim z v))).rank
  let Good (d : ℕ) := ∃ (z : Marks r a b c → ℂ) (v : TensorIndex a b c → ℂ),
    MaxJac144 r z ∧ IsConormal133 z v ∧ fRank z v = d
  let d := Nat.findGreatest Good (Fintype.card J)
  obtain ⟨z,hz⟩ := (max_rank28 (rawJac r a b c)).nonempty
  have h0 : IsConormal133 z 0 := Matrix.mulVec_zero _
  have hbound (z : Marks r a b c → ℂ) (v : TensorIndex a b c → ℂ) :
      fRank z v ≤ Fintype.card J := Matrix.rank_le_card_width _
  obtain ⟨x,u,hx,hu,he⟩ := Nat.findGreatest_spec (P := Good) (hbound z 0)
    (show Good (fRank z 0) from ⟨z,0,hz,h0,rfl⟩)
  have hmax (z : Marks r a b c → ℂ) (v : TensorIndex a b c → ℂ)
      (hz : MaxJac144 r z) (hv : IsConormal133 z v) : fRank z v ≤ d :=
    Nat.le_findGreatest (P := Good) (hbound z v) ⟨z,v,hz,hv,rfl⟩
  obtain ⟨f,hf,hf'⟩ := oneRankTest144 A x u d (he.ge)
  exact ⟨d,f,⟨x,u,hx,hu,hf⟩,fun z v hz hv =>
    ⟨hmax z v hz hv,fun hf => le_antisymm (hmax z v hz hv) (hf' z v hf)⟩⟩

/-- In the strict defect regime the true contact profile can be requested at
a simultaneous fibre maximum of the support, the augmented Hessian block
and the pair-evaluation rank, not merely at ranks maximal along a section. -/
theorem actualJointMaxProfile144 (h : Strict a b c) (hlong : L a b < c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (hex : ActualFirstWord132 (expected a b c) a b c)
    (t : Fin (expected a b c)) :
    ∃ (W : Word133 (expected a b c) a b c) (T : ConormalWord133 (expected a b c) a b c)
      (p m w j B : ℕ), 0 < m ∧ m+w+j+2 = a+b ∧
      WordEquivariant133 W ∧ WordInKernel133 W ∧ FirstWitness133 W ∧
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      (∀ (z : Marks (expected a b c) a b c → ℂ) (v : TensorIndex a b c → ℂ),
        MaxJac144 (expected a b c) z → IsConormal133 z v → (supportMatrix144 v).rank ≤ p ∧
          (pairD z v t).rank ≤ w ∧ (block z v t).rank ≤ B) ∧
      Contact.Generic (fun z => MaxJac144 (expected a b c) z ∧ (eval z ∘ T) ≠ 0 ∧
        (supportMatrix144 (eval z ∘ T)).rank = p ∧
        (block z (eval z ∘ T) t).rank = B ∧ ContactWordPoint133 W z ∧
        ∀ i, finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m ∧
          (pairD z (eval z ∘ T) i).rank = w ∧
          finrank ℂ (LinearMap.range (restrictedPairHessian143 z (eval z ∘ T) i)) = j) := by
  let R := expected a b c
  obtain ⟨D,fD,hD,hDmax⟩ := actualJointMaximumTest144 (jointPairEval144 t)
  obtain ⟨B,fB,hB,hBmax⟩ := actualJointMaximumTest144 (jointHessBlock144 t)
  let f : Fin 2 → MvPolynomial (JointVars144 R a b c) ℂ := fun k => if k = 0 then fD else fB
  have hf (k : Fin 2) : ∃ (z : Marks R a b c → ℂ) (v : TensorIndex a b c → ℂ),
      MaxJac144 R z ∧ IsConormal133 z v ∧ eval (Sum.elim z v) (f k) ≠ 0 := by
    by_cases hk : k = 0
    · simpa [f,hk] using hD
    · simpa [f,hk] using hB
  obtain ⟨W,T,p,m,w,j,hm,hs,hmax,hW,hK,hfirst,hTs,hT,hG⟩ :=
    actualMaxSupportProfile144 h hlong hfail hex 2 f hf
  have hw : w = D := by
    obtain ⟨z,hz,hne,hp,hf,hWz,hprof⟩ := hG.nonempty
    have hd : eval (Sum.elim z (eval z ∘ T)) fD ≠ 0 := by simpa [f] using hf 0
    have h := (hDmax z _ hz (hT z)).2 hd
    rw [jointPairEval_eval144,(hprof t).2.1] at h
    exact h
  refine ⟨W,T,p,m,w,j,B,hm,hs,hW,hK,hfirst,hTs,hT,?_,hG.mono ?_⟩
  · intro z v hz hv
    refine ⟨hmax z v hz hv,?_,?_⟩
    · have hd := (hDmax z v hz hv).1
      rw [jointPairEval_eval144] at hd
      simpa only [hw] using hd
    · have hb := (hBmax z v hz hv).1
      rwa [jointHessBlock_eval144] at hb
  · rintro z ⟨hz,hne,hp,hf,hWz,hprof⟩
    have hd : eval (Sum.elim z (eval z ∘ T)) fB ≠ 0 := by simpa [f] using hf 1
    have he := (hBmax z _ hz (hT z)).2 hd
    rw [jointHessBlock_eval144] at he
    exact ⟨hz,hne,hp,he,hWz,hprof⟩

#print axioms actualJointMaximumTest144
#print axioms actualJointMaxProfile144
end
end RectangularH3.FortyEight.Mixed
