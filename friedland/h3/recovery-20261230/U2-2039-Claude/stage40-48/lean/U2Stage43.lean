import U2Stage42
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
variable {K R B S I W :Type} {t e n r:ℕ}

theorem restrict43 [Fintype W] [Fintype I] (F G:Fin t→I) (l:Labels40 t e n)
    (H:Matrix (Fin r) W ℂ) (N:Matrix W (Fin n) ℂ) (A:Matrix I W ℂ)
    (ni:Function.Injective N.mulVec) (dim:Fintype.card W=r+e)
    (van:∀x,H *ᵥ x=0 ↔ (∃v,N *ᵥ v=x) ∧ ∀s,(A *ᵥ x) (F s)=(A *ᵥ x) (G s))
    (nz:(frame40 F G l (A*N)).det≠0) :
    let V:=N*proj40 l (frame40 F G l (A*N))
    H.rank=r ∧ Function.Injective V.mulVec ∧ LinearMap.range V.mulVecLin=LinearMap.ker H.mulVecLin:=by
  let D:=frame40 F G l (A*N)
  let P:=proj40 l D
  let V:=N*P
  obtain ⟨inj,chart⟩:=chart40 l D nz
  have vi:Function.Injective V.mulVec:=by
    intro x y eq
    change (N*P) *ᵥ x=(N*P) *ᵥ y at eq
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec] at eq
    exact inj (ni eq)
  have ker:LinearMap.range V.mulVecLin=LinearMap.ker H.mulVecLin:=by
    ext x
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,van,LinearMap.mem_range]
    simp only [Matrix.mulVecLin_apply,V,←Matrix.mulVec_mulVec]
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨⟨_,rfl⟩,fun s=>?_⟩
      rw [Matrix.mulVec_mulVec]
      exact (vanish40 F G l _ _ s).mp ((chart _).mp ⟨v,rfl⟩ s)
    rintro ⟨⟨y,rfl⟩,eq⟩
    have v0:∀s,(D *ᵥ y) (l (.inl s))=0:=by
      intro s
      apply (vanish40 F G l _ _ s).mpr
      rw [←Matrix.mulVec_mulVec]
      exact eq s
    obtain ⟨v,hv⟩:=(chart _).mpr v0
    exact ⟨v,congrArg N.mulVec hv⟩
  refine ⟨?_,vi,ker⟩
  have dimH:=H.mulVecLin.finrank_range_add_finrank_ker
  rw [←ker,LinearMap.finrank_range_of_inj (f:=V.mulVecLin) vi,Module.finrank_pi,
      Fintype.card_fin,Module.finrank_pi,dim] at dimH
  exact Nat.add_right_cancel dimH

theorem lift43 [Fintype K] [Fintype R] [Fintype B] [Fintype S]
    [DecidableEq K] [DecidableEq R] [DecidableEq B]
    {i k:K} (ik:i≠k) (u:Fin t↪R) (d:S↪B⊕R)
    (avoid:∀a s,d a≠.inr (u s)) (sz:e≤2*Fintype.card S) (l:Labels40 t e n)
    (q:MvPolynomial (Rows34 K R B×Fin e) ℂ) (nq:q≠0):
    ∃(M:Matrix (Rows34 K R B) (Rows34 K R B) ℂ) (Q:MvPolynomial (Rows34 K R B×Fin n) ℂ),
      preserves42 M ∧ Q≠0 ∧ ∀A:Matrix (Rows34 K R B) (Fin n) ℂ,eval (fun z=>A z.1 z.2) Q≠0 →
        let D:=frame40 (slots42 i u) (slots42 k u) l A
        D.det≠0 ∧ eval (fun z=>(M*(A*proj40 l D)) z.1 z.2) q≠0:=by
  obtain ⟨M,Y,pr,same,good⟩:=realize42 ik u d avoid sz q nq
  let U:=Rows34 K R B×Fin e
  let X0:Matrix (Rows34 K R B) (Fin e) (MvPolynomial U ℂ):=Matrix.of fun i j=>X (i,j)
  let w:U→MvPolynomial U ℂ:=fun z=>(M.map (C:ℂ→+*MvPolynomial U ℂ)*X0) z.1 z.2
  let p:=MvPolynomial.bind₁ w q
  have read (Z:Matrix (Rows34 K R B) (Fin e) ℂ) :
      eval (fun z=>Z z.1 z.2) p=eval (fun z=>(M*Z) z.1 z.2) q:=by
    let v:U→ℂ:=fun z=>Z z.1 z.2
    have hv:(eval v).comp (MvPolynomial.bind₁ w)=eval (fun z:U=>(M*Z) z.1 z.2):=by
      ext z
      · simp
      change eval v (MvPolynomial.bind₁ w (X z))=_
      rw [bind₁_X_right,eval_X]
      simp only [w,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,eval_C,X0,Matrix.of_apply,eval_X,v]
    exact DFunLike.congr_fun hv q
  have h:eval (fun z=>Y z.1 z.2) p≠0:=by rw [read];exact good
  obtain ⟨Q,ne,yes⟩:=lift41 _ _ l (slotsInj42 i u) (slotsDiff42 ik u) Y same
    (fun Z=>eval (fun z=>(M*Z) z.1 z.2) q≠0) p h (fun Z hZ=>by rw [read] at hZ;exact hZ)
  exact ⟨M,Q,pr,ne,yes⟩
#print axioms restrict43
#print axioms lift43
end
end RectangularH3.U2Jan
