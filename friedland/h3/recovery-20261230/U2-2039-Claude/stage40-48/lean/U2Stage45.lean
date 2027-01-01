import U2Stage44
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
variable {K R B J S : Type} {a b c r E j t m : ℕ}
variable [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] [DecidableEq R] [DecidableEq B]

/-- A bank at m=r−t produces independent arm tests at r.
    The appended rows impose actual product constraints. -/
theorem physical45 [Fintype S] (p:Neighbors34 K J) (sz:a*b-r≤2*Fintype.card (B⊕R))
    (rest:a*b-r≤2*Fintype.card S) (rb:r≤a*b)
    (lab:Labels40 m t r) (l:Labels40 t (a*b-r) (a*b-m))
    {h k:K} (ik:h≠k) (u0:Fin t↪R) (d:S↪B⊕R) (avoid:∀a s,d a≠.inr (u0 s))
    (mark0:K↪Fin m) (bank:Paper721ActualWholeAliasedBank1753 a b m (Fin (r-c)) K R B mark0)
    (q:MvPolynomial (Home34 K R B J×Fin (a*b-r)) ℂ) (nq:q≠0) :
    ∃ (P:Matrix (Home34 K R B J) (Fin a×Fin b) (MvPolynomial (HighS2135 a b r (Fin (r-c))) ℂ))
      (u:HighS2135 a b r (Fin (r-c))→ℂ) (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
      (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).rank=r ∧
      Function.Injective N.mulVec ∧
      LinearMap.range N.mulVecLin=LinearMap.ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin ∧
      eval (fun t=>(P.map (eval u)*N) t.1 t.2) q≠0 ∧
      (∀ (u':HighS2135 a b r (Fin (r-c))→ℂ) (i:K) (s:Arm33 (B⊕R) J),
        ∀ z∈paperRawPairK1716 u' (mark44 lab mark0 i),(P.map (eval u') *ᵥ z) (.inl (i,s))=0) := by
  obtain ⟨f,g,Q,ne,hq⟩:=pull35 p sz q nq
  obtain ⟨W,T,pres,nt,ht⟩:=lift43 ik u0 d avoid rest l Q ne
  obtain ⟨dy,dx,v0,N0,_,ni0,ran0,nz0⟩:=bank T nt
  let mark:=mark44 lab mark0
  let u:=append44 lab mark0 u0 h k dx v0
  let A:=alias44 mark0 dy dx v0
  let D:=frame40 (slots42 h u0) (slots42 k u0) l (A*N0)
  let N:=N0*proj40 l D
  obtain ⟨det,nz⟩:=ht (A*N0) nz0
  have dim:Fintype.card (Fin a×Fin b)=r+(a*b-r):=by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];omega
  obtain ⟨hr,ni,ran⟩:=restrict43 _ _ l (radial44 u) N0 A ni0 dim
    (restrict44 lab mark0 u0 h k dy dx v0 N0 ran0) det
  have ready:alias44 mark dy dx u=A:=(appendRows44 lab mark0 u0 h k dy dx v0).1
  let Y:Matrix (Rows34 K R B) (Fin a×Fin b) (MvPolynomial (HighS2135 a b r (Fin (r-c))) ℂ):=
    high_real_alias_poly2227 mark dy dx
  let M:=mix34 p f g * W
  let P:=M.map (C:ℂ→+*MvPolynomial (HighS2135 a b r (Fin (r-c))) ℂ)*Y
  have formula (v:HighS2135 a b r (Fin (r-c))→ℂ) :
      P.map (eval v)=M*(Y.map (eval v)):=by
    have iden : (M.map (C:ℂ→+*MvPolynomial (HighS2135 a b r (Fin (r-c))) ℂ)).map (eval v)=M:=by
      ext i t
      simp only [Matrix.map_apply,eval_C]
    unfold P
    rw [Matrix.map_mul,iden]
  refine ⟨P,u,N,hr,ni,ran,?_,?_⟩
  · rw [formula]
    change eval (fun z=>((mix34 p f g * W * alias44 mark dy dx u) * (N0*proj40 l D)) z.1 z.2) q≠0
    rw [ready,Matrix.mul_assoc,←Matrix.mul_assoc A,Matrix.mul_assoc]
    exact hq _ nz
  intro v i s z hz
  rw [formula,←Matrix.mulVec_mulVec]
  let y0:=Y.map (eval v)*ᵥ z
  let y:=W *ᵥ y0
  obtain ⟨b0,r0,o0,i0⟩:=high_true_arm_rows_annihilate2227 (⇑mark) dy dx v i z hz
  have zero0 (s:B⊕R) : y0 (own34 i s)=0:=by
    cases s with
    | inl b' => exact b0 b'
    | inr r' => exact r0 r'
  have zero (s:B⊕R):y (own34 i s)=0:=pres.1 i y0 zero0 s
  have out (t:J):y (share34 (out34 p i t))=0:=(pres.2 y0 _).trans (o0 (p i t).val)
  have inc (t:J):y (share34 (in34 p i t))=0:=(pres.2 y0 _).trans (i0 (p i t).val)
  obtain ⟨base,left,right⟩:=action34 p f g y i
  unfold M
  rw [←Matrix.mulVec_mulVec]
  change (mix34 p f g *ᵥ y) (.inl (i,s))=0
  rcases s with s|(t|t)
  · rw [base,zero]
  · rw [left,out];simp [zero]
  rw [right,inc];simp [zero]

#print axioms physical45
end
end RectangularH3.U2Jan
