import WidthSecuredB1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators
variable {A B C E : Type*}
  [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def physicalRow1338 (q : NewTen A B C→ℂ) (i : A) : RowIndex B C→ℂ
  | .inl b=>extendStress1140 q (i,.inl b,.inr 1)
  | .inr (.inl c)=>extendStress1140 q (i,.inr 1,.inl c)
  | .inr (.inr _) =>extendStress1140 q (i,.inr 1,.inr 1)

/-- The physical conormal tests are exported before assuming that the
row matrices have full rank. This is the actual residual row family
needed by the one-direction exception. -/
theorem physical_residual_tests1338
    (f g : E→A) (hfg : ∀ e,f e≠g e)
    (s : A→ℂ) (hs : Function.Injective s)
    (v : WidthRaw E A B C→ℂ) (q : NewTen A B C→ℂ)
    (hq : ((quotientTangent1140 s).map (eval (fromEdges1140 f g v)))ᵀ.mulVec q=0) :
    ∀ i, (physicalRow1338 q i) ᵥ* ((rowMatrix1140 (fun i e=>i=f e∨i=g e) s i).map (eval v))=0 := by
  classical
  let w := fromEdges1140 f g v
  let M := (fullTangent1140 s).map (eval w)
  let x : E⊕A→A→ℂ := fun e i=>eval w (rawX1140 e i)
  let y : E⊕A→Plus B→ℂ := fun e j=>eval w (rawY1140 s e j)
  let z : E⊕A→Plus C→ℂ := fun e k=>eval w (rawZ1140 s e k)
  have hM : M=tangent1140 x y z := by
    change (fullTangent1140 s).map (eval w)=_
    rw [fullTangent1140,tangent_map1140]
  have hQmat : ((quotientTangent1140 s).map (eval w)) = M.submatrix newTenEmbed1140 id := rfl
  have hxOld (e : E) (i : A) :
      x (.inl e) i = if i=f e then 1 else if i=g e then 1 else 0 := by
    simp [x,w,rawX1140,fromEdges1140]
  have hxNew (h i : A) : x (.inr h) i = if h=i then 1 else 0 := by
    simp [x,rawX1140]
  have hyOld (e : E) (j : Plus B) :
      y (.inl e) j=Sum.elim (oldYEval1140 v e) (fun _=>0) j := by
    cases j <;> simp [y,w,rawY1140,fromEdges1140,oldYEval1140]
  have hzOld (e : E) (k : Plus C) :
      z (.inl e) k=Sum.elim (oldZEval1140 v e) (fun _=>0) k := by
    cases k <;> simp [z,w,rawZ1140,fromEdges1140,oldZEval1140]
  have hyNew (i : A) (j : Plus B) :
      y (.inr i) j=addSlope1140 (newUEval1140 v i) (s i) j := by
    cases j with
    | inl j => simp [y,w,rawY1140,fromEdges1140,newUEval1140,addSlope1140]
    | inr j =>
      by_cases h : j=0 <;> simp [y,rawY1140,addSlope1140,h]
  have hzNew (i : A) (k : Plus C) :
      z (.inr i) k=addSlope1140 (newVEval1140 v i) (s i) k := by
    cases k with
    | inl k => simp [z,w,rawZ1140,fromEdges1140,newVEval1140,addSlope1140]
    | inr k =>
      by_cases h : k=0 <;> simp [z,rawZ1140,addSlope1140,h]
  let Q := extendStress1140 q
  have hOld (i : A) (b : B) (c : C) : Q (i,.inl b,.inl c)=0 := rfl
  have hzFull : ((tangent1140 x y z)ᵀ).mulVec Q=0 := by
    rw [←hM,show Q=extendStress1140 q from rfl,extendStress_transpose1140,←hQmat]
    exact hq
  have hOwnY (i : A) (j : Plus B) :
      ∑ k, addSlope1140 (newVEval1140 v i) (s i) k * Q (i,j,k)=0 := by
    have hh := congrFun hzFull (.inr i,.inr (.inl j))
    rw [transpose_second1140] at hh
    rw [Finset.sum_eq_single i] at hh
    · simpa [hxNew,hzNew] using hh
    · intro i' _ hi'
      simp [hxNew,Ne.symm hi']
    · intro hi'
      exact (hi' (Finset.mem_univ i)).elim
  have hOwnZ (i : A) (k : Plus C) :
      ∑ j, addSlope1140 (newUEval1140 v i) (s i) j * Q (i,j,k)=0 := by
    have hh := congrFun hzFull (.inr i,.inr (.inr k))
    rw [transpose_third1140] at hh
    rw [Finset.sum_eq_single i] at hh
    · simpa [hxNew,hyNew] using hh
    · intro i' _ hi'
      simp [hxNew,Ne.symm hi']
    · intro hi'
      exact (hi' (Finset.mem_univ i)).elim
  have hEB (e : E) (k : Fin 2) :
      (∑ i,(if i=f e then 1 else if i=g e then 1 else 0) *
       (∑ b,oldYEval1140 v e b*Q (i,.inl b,.inr k)))=0 := by
    have hh := congrFun hzFull (.inl e,.inr (.inr (Sum.inr k)))
    rw [transpose_third1140] at hh
    simp only [hxOld,hyOld,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      zero_mul,Finset.sum_const_zero,add_zero,mul_assoc,←Finset.mul_sum,Pi.zero_apply] at hh
    exact hh
  have hEC (e : E) (j : Fin 2) :
      (∑ i,(if i=f e then 1 else if i=g e then 1 else 0) *
       (∑ c,oldZEval1140 v e c*Q (i,.inr j,.inl c)))=0 := by
    have hh := congrFun hzFull (.inl e,.inr (.inl (Sum.inr j)))
    rw [transpose_second1140] at hh
    simp only [hxOld,hzOld,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      zero_mul,Finset.sum_const_zero,add_zero,mul_assoc,←Finset.mul_sum,Pi.zero_apply] at hh
    exact hh
  have hBQ (i : A) (e : E) (he : i=f e∨i=g e) :
      ∑ b,oldYEval1140 v e b*Q (i,.inl b,.inr 1)=0 := by
    have hh:=strip_edge_B1140 Q (fun i=>newVEval1140 v i) s hs
      (f e) (g e) (hfg e) (oldYEval1140 v e) hOld hOwnY (hEB e)
    rcases he with rfl|rfl
    · exact hh.1
    · exact hh.2
  have hCQ (i : A) (e : E) (he : i=f e∨i=g e) :
      ∑ c,oldZEval1140 v e c*Q (i,.inr 1,.inl c)=0 := by
    have hh:=strip_edge_C1140 Q (fun i=>newUEval1140 v i) s hs
      (f e) (g e) (hfg e) (oldZEval1140 v e) hOld hOwnZ (hEC e)
    rcases he with rfl|rfl
    · exact hh.1
    · exact hh.2
  have hNQ (i j : A) :
      (s j-s i)*(∑ b,(newUEval1140 v j b-newUEval1140 v i b)*Q (i,.inl b,.inr 1)) +
      (s j-s i)*(∑ c,(newVEval1140 v j c-newVEval1140 v i c)*Q (i,.inr 1,.inl c)) +
      (s j-s i)^2*Q (i,.inr 1,.inr 1)=0 := by
    have hh := congrFun hzFull (.inr j,.inl i)
    rw [transpose_first1140] at hh
    simp only [hyNew,hzNew,Pi.zero_apply] at hh
    have hr := foreign_read1140 (fun b c=>Q (i,b,c))
      (newUEval1140 v i) (newUEval1140 v j) (newVEval1140 v i) (newVEval1140 v j)
      (s i) (s j) (hOld i) (hOwnY i) (hOwnZ i)
    rw [←hr]
    exact hh
  intro i
  let F : B→ℂ := fun b=>Q (i,.inl b,.inr 1)
  let G : C→ℂ := fun c=>Q (i,.inr 1,.inl c)
  let k : ℂ := Q (i,.inr 1,.inr 1)
  let R := (rowMatrix1140 (fun i e=>i=f e∨i=g e) s i).map (eval v)
  let u : RowIndex B C→ℂ := Sum.elim F (Sum.elim G (fun _=>k))
  have hU : physicalRow1338 q i=u := by
    funext j
    rcases j with b|c|⟨⟩ <;> rfl
  rw [hU]
  change u ᵥ* R=0
  funext j
  change (∑ a,u a*R a j)=0
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  rcases j with e|e|j
  · by_cases he : i=f e∨i=g e
    · simpa [R,rowMatrix1140,u,he,oldYEval1140,mul_comm,F] using hBQ i e he
    · simp [R,rowMatrix1140,u,he]
  · by_cases he : i=f e∨i=g e
    · simpa [R,rowMatrix1140,u,he,oldZEval1140,mul_comm,G] using hCQ i e he
    · simp [R,rowMatrix1140,u,he]
  · simp only [R,Matrix.map_apply,rowMatrix1140,u,Sum.elim_inl,Sum.elim_inr,
      map_mul,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X,Fintype.sum_unique]
    simp_rw [mul_comm (F _) _,mul_comm (G _) _,mul_assoc,←Finset.mul_sum]
    simpa [newUEval1140,newVEval1140,mul_comm,add_assoc,F,G,k] using hNQ i j

/-- The original physical stress is determined by the actual residual
rows once it annihilates the own arms. -/
theorem physical_rows_zero1338
    (s : A→ℂ) (w : FullRaw E A B C→ℂ) (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s w)ᵀ.mulVec q=0)
    (h : ∀ i,physicalRow1338 q i=0) : q=0 := by
  let Q := extendStress1140 q
  let U (i : A) (b : B) := eval w (rawY1140 s (.inr i) (.inl b))
  let V (i : A) (c : C) := eval w (rawZ1140 s (.inr i) (.inl c))
  have hOld (i : A) (b : B) (c : C) : Q (i,.inl b,.inl c)=0 := rfl
  have hY (i : A) (b : Plus B) :
      eval w (rawY1140 s (.inr i) b)=addSlope1140 (U i) (s i) b := by
    cases b with
    | inl b=>rfl
    | inr b=>by_cases h : b=0 <;> simp [rawY1140,addSlope1140,h]
  have hZ (i : A) (c : Plus C) :
      eval w (rawZ1140 s (.inr i) c)=addSlope1140 (V i) (s i) c := by
    cases c with
    | inl c=>rfl
    | inr c=>by_cases h : c=0 <;> simp [rawZ1140,addSlope1140,h]
  obtain ⟨hOY,hOZ⟩ := own_from_quotient_zero1302 s w q hq
  have hAll (i : A) : ∀ b c,Q (i,b,c)=0 := by
    apply row_zero_of_residual1140 (fun b c=>Q (i,b,c)) (U i) (V i) (s i) (hOld i)
    · intro b
      simpa only [Q,hZ] using hOY i b
    · intro c
      simpa only [Q,hY] using hOZ i c
    · intro b
      exact congrFun (h i) (.inl b)
    · intro c
      exact congrFun (h i) (.inr (.inl c))
    · exact congrFun (h i) (.inr (.inr ()))
  funext ⟨i,j⟩
  rcases j with ⟨b,k⟩|⟨j,c⟩|⟨j,k⟩
  · exact hAll i (.inl b) (.inr k)
  · exact hAll i (.inr j) (.inl c)
  · exact hAll i (.inr j) (.inr k)

#print axioms physical_residual_tests1338
#print axioms physical_rows_zero1338
end RectangularH3.WidthStep
