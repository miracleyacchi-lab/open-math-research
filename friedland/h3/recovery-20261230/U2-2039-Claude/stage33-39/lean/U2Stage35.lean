import U2Stage34
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
variable {K R B J : Type} {a b c r E j : ℕ}
variable [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] [DecidableEq R] [DecidableEq B]

/-- Density survives the row operations. The ring of the source and that
    of the output have different variable sets. -/
theorem pull35 (p:Neighbors34 K J) (sz:E≤2*Fintype.card (B⊕R))
    (q:MvPolynomial (Home34 K R B J×Fin E) ℂ) (nq:q≠0) :
    ∃ (f g:off33 K→B⊕R→ℂ) (Q:MvPolynomial (Rows34 K R B×Fin E) ℂ), Q≠0 ∧
      ∀ Y:Matrix (Rows34 K R B) (Fin E) ℂ,
        eval (fun t=>Y t.1 t.2) Q≠0 →
        eval (fun t=>(mix34 p f g * Y) t.1 t.2) q≠0 := by
  obtain ⟨x,hx,nx⟩:=test33 (pairGen33 sz) q nq
  obtain ⟨f,g,Y,hit⟩:=realize34 p x hx
  let W:=Rows34 K R B×Fin E
  let A:Matrix (Rows34 K R B) (Fin E) (MvPolynomial W ℂ):=Matrix.of (fun i t=>X (i,t))
  let F:Home34 K R B J×Fin E→MvPolynomial W ℂ:=
    fun i=>((mix34 p f g).map (C:ℂ→+*MvPolynomial W ℂ) * A) i.1 i.2
  have read (v:W→ℂ) (i:Home34 K R B J×Fin E) :
      eval v (F i)=(mix34 p f g * (Matrix.of fun z t=>v (z,t))) i.1 i.2:=by
    simp only [F,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,eval_C,A,Matrix.of_apply,eval_X]
  have good:eval (fun i=>eval (fun t:W=>Y t.1 t.2) (F i)) q≠0:=by
    have eq:(fun i=>eval (fun t:W=>Y t.1 t.2) (F i))=x:=by
      funext z;rcases z with ⟨i,t⟩
      rw [read]
      exact hit _ _
    rwa [eq]
  obtain ⟨Q,ne,yes⟩:=smallVPull F (T:=fun y=>eval y q≠0) _ q good (fun _ h=>h)
  refine ⟨f,g,Q,ne,?_⟩
  intro V h
  have z:=yes (fun t=>V t.1 t.2) h
  simp only [read] at z
  exact z

/-- One new independent row for each occurrence of each shared cell.
    All added rows are private to the point whose reading is changed. -/
theorem physical35 (p:Neighbors34 K J) (sz:a*b-r≤2*Fintype.card (B⊕R))
    (mark:K↪Fin r) (bank:Paper721ActualWholeAliasedBank1753 a b r (Fin (r-c)) K R B mark)
    (q:MvPolynomial (Home34 K R B J×Fin (a*b-r)) ℂ) (nq:q≠0) :
    ∃ (P:Matrix (Home34 K R B J) (Fin a×Fin b) (MvPolynomial (HighS2135 a b r (Fin (r-c))) ℂ))
      (u:HighS2135 a b r (Fin (r-c))→ℂ) (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
      (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).rank=r ∧
      Function.Injective N.mulVec ∧
      LinearMap.range N.mulVecLin=LinearMap.ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin ∧
      eval (fun t=>(P.map (eval u)*N) t.1 t.2) q≠0 ∧
      (∀ (u':HighS2135 a b r (Fin (r-c))→ℂ) (i:K) (s:Arm33 (B⊕R) J),
        ∀ z∈paperRawPairK1716 u' (mark i),(P.map (eval u') *ᵥ z) (.inl (i,s))=0) := by
  obtain ⟨f,g,Q,ne,hq⟩:=pull35 p sz q nq
  obtain ⟨dy,dx,u,N,hr,ni,ran,nz⟩:=bank Q ne
  let Y:Matrix (Rows34 K R B) (Fin a×Fin b) (MvPolynomial (HighS2135 a b r (Fin (r-c))) ℂ):=
    high_real_alias_poly2227 mark dy dx
  let M:=mix34 p f g
  let P:=M.map (C:ℂ→+*MvPolynomial (HighS2135 a b r (Fin (r-c))) ℂ)*Y
  have formula (v:HighS2135 a b r (Fin (r-c))→ℂ) :
      P.map (eval v)=M*(Y.map (eval v)):=by
    have iden : (M.map (C:ℂ→+*MvPolynomial (HighS2135 a b r (Fin (r-c))) ℂ)).map (eval v)=M:=by
      ext i t
      simp only [Matrix.map_apply,eval_C]
    unfold P
    rw [Matrix.map_mul,iden]
  refine ⟨P,u,N,hr,ni,ran,?_,?_⟩
  · rw [formula,Matrix.mul_assoc]
    exact hq _ nz
  intro v i s z hz
  rw [formula,←Matrix.mulVec_mulVec]
  let y:=Y.map (eval v)*ᵥ z
  obtain ⟨b0,r0,o0,i0⟩:=high_true_arm_rows_annihilate2227 (⇑mark) dy dx v i z hz
  have zero (s:B⊕R) : y (own34 i s)=0:=by
    cases s with
    | inl b' => exact b0 b'
    | inr r' => exact r0 r'
  have out (t:J):y (share34 (out34 p i t))=0:=o0 (p i t).val
  have inc (t:J):y (share34 (in34 p i t))=0:=i0 (p i t).val
  obtain ⟨base,left,right⟩:=action34 p f g y i
  change (mix34 p f g *ᵥ y) (.inl (i,s))=0
  rcases s with s|(t|t)
  · rw [base,zero]
  · rw [left,out];simp [zero]
  rw [right,inc];simp [zero]

theorem neighbors35 (j:ℕ):Nonempty (Neighbors34 (Fin (j+1)) (Fin j)) := by
  classical
  refine ⟨fun i=>Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_subtype_compl (fun t:Fin (j+1)=>t=i)]
  simp
#print axioms pull35
#print axioms physical35
#print axioms neighbors35
end
end RectangularH3.U2Jan
