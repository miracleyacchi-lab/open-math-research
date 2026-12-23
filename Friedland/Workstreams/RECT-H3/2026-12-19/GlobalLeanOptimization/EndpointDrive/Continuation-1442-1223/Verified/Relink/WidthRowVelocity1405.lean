import WidthOwnNormal1405
import WidthPhysicalResidual1338
import WidthEdgeLabels1405
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

variable {E A B C : Type*}
  [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq E] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Explicit physical velocity for every active row-matrix column:
old Y/Z columns use the original two-arm normalization; foreign
columns use the literal new-centre x-coordinate. -/
noncomputable def rowVelocity1405 (f g : E→A) (s : A→ℂ) (i : A) :
    Matrix (AllArms E A B C) (ActiveRowCol1338 (edgeInc1405 f g) i) ℂ :=
  fun a j=>match j with
    | .inl e=>normalBVelocity1302 s e.val i (otherEnd1405 f g i e.val) a
    | .inr (.inl e)=>normalCVelocity1302 s e.val i (otherEnd1405 f g i e.val) a
    | .inr (.inr j)=>(Pi.single (.inr j.val,.inl i) (1:ℂ) : AllArms E A B C→ℂ) a

theorem normal_B_edge_own1405 (f g : E→A) (hfg : ∀ e,f e≠g e)
    (s : A→ℂ) (hs : Function.Injective s) (v : WidthRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v)*ownVelocitySelector1302)ᵀ.mulVec q=0)
    (i : A) (e : {e // edgeInc1405 f g i e}) :
    dotProduct q ((quotientAt1302 s (fromEdges1140 f g v)).mulVec
      (normalBVelocity1302 s e.val i (otherEnd1405 f g i e.val)))=
        ∑ b,oldYEval1140 v e.val b*physicalRow1338 q i (.inl b) := by
  let w := fromEdges1140 f g v
  rw [normal_B_velocity_read1302]
  have h := normal_B_shift_pair_own1405 s w q hq (fun _ _=>0) 0 e.val i (otherEnd1405 f g i e.val)
  have hShift : shiftRaw1302 w (fun _ _=>0) 0=w := by
    funext j
    rcases j with ⟨e',i'⟩|j <;> simp [shiftRaw1302]
  rw [hShift] at h
  simp only [zero_mul,add_zero] at h
  change normalBPair1302 (quotientAt1302 s w) q s e.val i _=_
  rw [h]
  have hx (j : A) : eval w (rawX1140 (.inl e.val) j)=
      if j=f e.val then 1 else if j=g e.val then 1 else 0 := by simp [w,rawX1140,fromEdges1140]
  simp only [hx]
  simp_rw [mul_assoc]
  rw [edge_normalized_sum1405 f g hfg s hs i e]
  simp [edgeBResidual1302,w,fromEdges1140,rawY1140,oldYEval1140,physicalRow1338]

theorem normal_C_edge_own1405 (f g : E→A) (hfg : ∀ e,f e≠g e)
    (s : A→ℂ) (hs : Function.Injective s) (v : WidthRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v)*ownVelocitySelector1302)ᵀ.mulVec q=0)
    (i : A) (e : {e // edgeInc1405 f g i e}) :
    dotProduct q ((quotientAt1302 s (fromEdges1140 f g v)).mulVec
      (normalCVelocity1302 s e.val i (otherEnd1405 f g i e.val)))=
        ∑ c,oldZEval1140 v e.val c*physicalRow1338 q i (.inr (.inl c)) := by
  let w := fromEdges1140 f g v
  rw [normal_C_velocity_read1302]
  have h := normal_C_shift_pair_own1405 s w q hq (fun _ _=>0) 0 e.val i (otherEnd1405 f g i e.val)
  have hShift : shiftRaw1302 w (fun _ _=>0) 0=w := by
    funext j
    rcases j with ⟨e',i'⟩|j <;> simp [shiftRaw1302]
  rw [hShift] at h
  simp only [zero_mul,add_zero] at h
  change normalCPair1302 (quotientAt1302 s w) q s e.val i _=_
  rw [h]
  have hx (j : A) : eval w (rawX1140 (.inl e.val) j)=
      if j=f e.val then 1 else if j=g e.val then 1 else 0 := by simp [w,rawX1140,fromEdges1140]
  simp only [hx]
  simp_rw [mul_assoc]
  rw [edge_normalized_sum1405 f g hfg s hs i e]
  simp [edgeCResidual1302,w,fromEdges1140,rawZ1140,oldZEval1140,physicalRow1338]

/-- Foreign row columns have the exact original first-arm readback
through the two own strips and last corner. -/
theorem foreign_arm_own1405 (f g : E→A) (s : A→ℂ) (v : WidthRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v)*ownVelocitySelector1302)ᵀ.mulVec q=0)
    (i j : A) :
    ((quotientAt1302 s (fromEdges1140 f g v))ᵀ).mulVec q (.inr j,.inl i)=
      (s j-s i)*(∑ b,(newUEval1140 v j b-newUEval1140 v i b)*physicalRow1338 q i (.inl b))+
      (s j-s i)*(∑ c,(newVEval1140 v j c-newVEval1140 v i c)*physicalRow1338 q i (.inr (.inl c)))+
      (s j-s i)^2*physicalRow1338 q i (.inr (.inr ())) := by
  let w := fromEdges1140 f g v
  let Q := extendStress1140 q
  let x : E⊕A→A→ℂ := fun e i=>eval w (rawX1140 e i)
  let y : E⊕A→Plus B→ℂ := fun e j=>eval w (rawY1140 s e j)
  let z : E⊕A→Plus C→ℂ := fun e k=>eval w (rawZ1140 s e k)
  have hM : ((fullTangent1140 s).map (eval w))=tangent1140 x y z := by
    rw [fullTangent1140,tangent_map1140]
  have hy (i : A) (j : Plus B) : y (.inr i) j=addSlope1140 (newUEval1140 v i) (s i) j := by
    cases j with
    | inl j=>simp [y,w,rawY1140,fromEdges1140,newUEval1140,addSlope1140]
    | inr j=>by_cases h : j=0 <;> simp [y,rawY1140,addSlope1140,h]
  have hz (i : A) (k : Plus C) : z (.inr i) k=addSlope1140 (newVEval1140 v i) (s i) k := by
    cases k with
    | inl k=>simp [z,w,rawZ1140,fromEdges1140,newVEval1140,addSlope1140]
    | inr k=>by_cases h : k=0 <;> simp [z,rawZ1140,addSlope1140,h]
  obtain ⟨hOY,hOZ⟩ := own_test_readback1405 s w q hq
  have hOwnY (j : Plus B) : ∑ k,addSlope1140 (newVEval1140 v i) (s i) k*Q (i,j,k)=0 := by
    simpa only [Q,z,hz] using hOY i j
  have hOwnZ (k : Plus C) : ∑ j,addSlope1140 (newUEval1140 v i) (s i) j*Q (i,j,k)=0 := by
    simpa only [Q,y,hy] using hOZ i k
  have hOld (b : B) (c : C) : Q (i,.inl b,.inl c)=0 := rfl
  change ((quotientAt1302 s w)ᵀ).mulVec q (.inr j,.inl i)=_
  change ((((fullTangent1140 s).map (eval w)).submatrix newTenEmbed1140 id)ᵀ).mulVec q (.inr j,.inl i)=_
  rw [←extendStress_transpose1140 ((fullTangent1140 s).map (eval w)),hM,transpose_first1140]
  simp only [hy,hz]
  exact foreign_read1140 (fun b c=>Q (i,b,c))
      (newUEval1140 v i) (newUEval1140 v j) (newVEval1140 v i) (newVEval1140 v j)
      (s i) (s j) hOld hOwnY hOwnZ

#print axioms normal_B_edge_own1405
#print axioms normal_C_edge_own1405
#print axioms foreign_arm_own1405
end RectangularH3.WidthStep
