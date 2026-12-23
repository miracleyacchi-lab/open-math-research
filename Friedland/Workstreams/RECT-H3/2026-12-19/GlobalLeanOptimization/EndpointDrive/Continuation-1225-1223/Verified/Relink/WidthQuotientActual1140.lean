import WidthOldEdgeRead1140
import WidthRowZero1140
import Mathlib.LinearAlgebra.Matrix.Rank
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators
variable {A B C E : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def fromEdges1140 (f g : E→A) (v : WidthRaw E A B C→ℂ) :
    FullRaw E A B C→ℂ
  | .inl (e,i) => if i=f e then 1 else if i=g e then 1 else 0
  | .inr (.inl p) => v (.inl p)
  | .inr (.inr (.inl p)) => v (.inr (.inl p))
  | .inr (.inr (.inr q)) => v (.inr (.inr q))

theorem surj_of_transpose_zero1140 {I J : Type*}
    [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : ∀ q, Mᵀ.mulVec q=0 → q=0) :
    Function.Surjective M.mulVec := by
  classical
  have hi : Function.Injective Mᵀ.mulVec := by
    intro q r he
    have hh : Mᵀ.mulVec (q-r)=0 := by rw [Matrix.mulVec_sub,he,sub_self]
    exact sub_eq_zero.mp (h _ hh)
  change Function.Surjective M.mulVecLin
  change Function.Injective Mᵀ.mulVecLin at hi
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change M.rank = Module.finrank ℂ (I→ℂ)
  rw [←Matrix.rank_transpose M]
  exact LinearMap.finrank_range_of_inj hi

/-- All the reduced rows are evaluated at one edge configuration. Their
solved residuals force the literal extended stress to vanish, and thus
give the projected corner/strip tangent its actual onto witness. -/
theorem quotient_actual_of_rows1140
    (f g : E→A) (hfg : ∀ e,f e≠g e)
    (s : A→ℂ) (hs : Function.Injective s)
    (v : WidthRaw E A B C→ℂ)
    (hRows : ∀ i, Function.Surjective
      ((rowMatrix1140 (fun i e=>i=f e ∨ i=g e) s i).map (eval v)).mulVec) :
    Function.Surjective
      ((quotientTangent1140 s).map (eval (fromEdges1140 f g v))).mulVec := by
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
  apply surj_of_transpose_zero1140
  intro q hq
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
  have hall (i : A) : ∀ j k,Q (i,j,k)=0 := by
    obtain ⟨hB,hC,hK⟩ := row_zero_of_tests1140 s i v (hRows i)
      (fun b=>Q (i,.inl b,.inr 1)) (fun c=>Q (i,.inr 1,.inl c))
      (Q (i,.inr 1,.inr 1)) (hBQ i) (hCQ i) (hNQ i)
    exact row_zero_of_residual1140 (fun j k=>Q (i,j,k))
      (newUEval1140 v i) (newVEval1140 v i) (s i) (hOld i) (hOwnY i) (hOwnZ i)
      (fun b=>congrFun hB b) (fun c=>congrFun hC c) hK
  funext ⟨i,j⟩
  rcases j with ⟨b,k⟩|⟨j,c⟩|⟨j,k⟩
  · exact hall i (.inl b) (.inr k)
  · exact hall i (.inr j) (.inl c)
  · exact hall i (.inr j) (.inr k)

#print axioms surj_of_transpose_zero1140
#print axioms quotient_actual_of_rows1140
end RectangularH3.WidthStep
