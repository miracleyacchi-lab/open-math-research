import CoreFanRationalKernel411

/-! A common Gram readout and a labelled stacked readout may have
different denominators. Their kernels are compared on the intersection
of the two guards on exactly the same rational curve. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Projective
noncomputable section

theorem matrix_zero_on_principal415 {I J : Type*}
    (M : Matrix I J (Polynomial ℂ)) (g : Polynomial ℂ) (hg : g.eval 0≠0)
    (h : ∀ t, g.eval t≠0 → atParam M t=0) : M=0 := by
  classical
  have hg' : g≠0 := fun hz => hg (by rw [hz,Polynomial.eval_zero])
  apply Matrix.ext
  intro i j
  change M i j=0
  apply (mul_eq_zero.mp ?_).resolve_right hg'
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul,Polynomial.eval_zero]
  by_cases ht : g.eval t=0
  · rw [ht,mul_zero]
  · have hv := congrFun (congrFun (h t ht) i) j
    change (M i j).eval t=0 at hv
    rw [hv,zero_mul]

theorem rational_stack_sections415 {I K J R σ : Type*}
    [Fintype I] [Fintype K] [Fintype J] [DecidableEq J]
    (A : Matrix I J (MvPolynomial σ ℂ))
    (B : R → Matrix K J (MvPolynomial σ ℂ))
    (Q : R → Matrix K J (Polynomial ℂ))
    (x : ℂ → σ → ℂ) (p q : σ → Polynomial ℂ) (e : Polynomial ℂ)
    (he : e.eval 0≠0) (hQ : ∀ j, (q j).eval 0≠0)
    (hCoord : ∀ t, e.eval t≠0 → ∀ j, (q j).eval t * x t j=(p j).eval t)
    (hPair : ∀ t, e.eval t≠0 → ∀ i, atParam (Q i) t=(B i).map (eval (x t)))
    (hA : ∀ t, e.eval t≠0 → (A.map (eval (x t))).rank≤(A.map (eval (x 0))).rank)
    (hB : ∀ i t, e.eval t≠0 →
      (((A.fromRows (B i)).map (eval (x t)))).rank≤
       (((A.fromRows (B i)).map (eval (x 0)))).rank) :
    let Z := ker (A.map (eval (x 0))).mulVecLin
    ∃ (N : Matrix I J (Polynomial ℂ)) (g : Polynomial ℂ) (d : Z →ₗ[ℂ] ((J → ℂ) ⧸ Z)),
      g.eval 0≠0 ∧
      (∀ t, g.eval t≠0 → ker (atParam N t).mulVecLin=ker (A.map (eval (x t))).mulVecLin) ∧
      ker (atParam N 0).mulVecLin=Z ∧
      (∀ z : Z, ∃ V : Matrix J Unit (Polynomial ℂ), (atParam V 0).col ()=z.val ∧ N*V=0) ∧
      (∀ i (z : J → ℂ), z∈ker (((A.fromRows (B i)).map (eval (x 0))).mulVecLin) →
        ∃ V : Matrix J Unit (Polynomial ℂ), (atParam V 0).col ()=z ∧ N*V=0 ∧ Q i*V=0) ∧
      (∀ (z : Z) (V : Matrix J Unit (Polynomial ℂ)),
        (atParam V 0).col ()=z.val → N*V=0 → d z=Z.mkQ ((pCoeff 1 V).col ())) := by
  dsimp only
  obtain ⟨N,g,d,hg,hK,hExt,hJet⟩ := rational_kernel_jet411 A x p q e he hQ hCoord hA
  refine ⟨N,g,d,hg,hK,hK 0 hg,hExt,?_ ,hJet⟩
  intro i z hz
  let A' := A.fromRows (B i)
  obtain ⟨M,f,_,hf,hM,hS,_⟩ := rational_kernel_jet411 A' x p q e he hQ hCoord (hB i)
  obtain ⟨V,hV,hMV⟩ := hS ⟨z,hz⟩
  let c := (e*g)*f
  have hc : c.eval 0≠0 := by simp [c,Polynomial.eval_mul,he,hg,hf]
  have hz' (t : ℂ) (ht : c.eval t≠0) :
      (atParam N t).mulVecLin ((atParam V t).col ())=0 ∧
        (atParam (Q i) t).mulVecLin ((atParam V t).col ())=0 := by
    have hne : (e.eval t*g.eval t)*f.eval t≠0 := by simpa [c,Polynomial.eval_mul] using ht
    have he' := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hg' := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hf' := right_ne_zero_of_mul hne
    have hZ : (atParam V t).col ()∈ker (atParam M t).mulVecLin := by
      apply LinearMap.mem_ker.mpr
      have hh := congrArg (fun P : Matrix (I ⊕ K) Unit (Polynomial ℂ) =>
        (atParam P t).col ()) hMV
      change ((M*V).map (Polynomial.evalRingHom t)).col ()=
        ((0 : Matrix (I ⊕ K) Unit (Polynomial ℂ)).map (Polynomial.evalRingHom t)).col () at hh
      have hzero : (0 : Matrix (I ⊕ K) Unit (Polynomial ℂ)).map (Polynomial.evalRingHom t)=0 := by
        ext j k
        exact map_zero (Polynomial.evalRingHom t)
      rw [Matrix.map_mul,hzero] at hh
      funext j
      have h := congrFun hh j
      change ((atParam M t) * (atParam V t)) j () = 0 at h
      exact h
    rw [hM t hf'] at hZ
    have hZ' := LinearMap.mem_ker.mp hZ
    have ha0 : (A.map (eval (x t))).mulVecLin ((atParam V t).col ())=0 := by
      funext j
      exact congrFun hZ' (.inl j)
    have hb0 : ((B i).map (eval (x t))).mulVecLin ((atParam V t).col ())=0 := by
      funext j
      exact congrFun hZ' (.inr j)
    rw [hPair t he' i]
    have hAA : (atParam V t).col ()∈ker (atParam N t).mulVecLin :=
      (hK t hg').symm ▸ LinearMap.mem_ker.mpr ha0
    exact ⟨LinearMap.mem_ker.mp hAA,hb0⟩
  refine ⟨V,hV,matrix_zero_on_principal415 (N*V) c hc ?_,
    matrix_zero_on_principal415 (Q i*V) c hc ?_⟩
  · intro t ht
    change (N*V).map (Polynomial.evalRingHom t)=0
    rw [Matrix.map_mul]
    ext j u
    cases u
    exact congrFun (hz' t ht).1 j
  · intro t ht
    change (Q i*V).map (Polynomial.evalRingHom t)=0
    rw [Matrix.map_mul]
    ext j u
    cases u
    exact congrFun (hz' t ht).2 j

#print axioms rational_stack_sections415
end
end RectangularH3.FortyEight.SmallWide
