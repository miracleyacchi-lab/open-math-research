import WidthOwnArmTests1405
import WidthSecuredB1302
import WidthSecuredC1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators
variable {E A B C : Type*} [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq E] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Exact reserved old-velocity pairing for a stress that annihilates
only the actual own columns. This stronger domain is necessary for
the high-row kernel compensation, before the full physical kernel
has been constructed. -/
theorem normal_B_shift_pair_own1405 (s : A→ℂ) (v : FullRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ) (hq : (quotientAt1302 s v*ownVelocitySelector1302)ᵀ.mulVec q=0)
    (d : E→A→ℂ) (t : ℂ) (e : E) (p g : A) :
    normalBPair1302 (quotientAt1302 s (shiftRaw1302 v d t)) q s e p g =
      ∑ i,(eval v (rawX1140 (.inl e) i)+t*d e i)*
        ((s g-s i)/(s g-s p))*edgeBResidual1302 s v q e i := by
  let Q := extendStress1140 q
  let w := shiftRaw1302 v d t
  let x : E⊕A→A→ℂ := fun e i => eval w (rawX1140 e i)
  let y : E⊕A→Plus B→ℂ := fun e j => eval w (rawY1140 s e j)
  let z : E⊕A→Plus C→ℂ := fun e k => eval w (rawZ1140 s e k)
  have hFull : ((quotientAt1302 s w)ᵀ).mulVec q =
      ((tangent1140 x y z)ᵀ).mulVec Q := by
    have hM : ((fullTangent1140 s).map (eval w))=tangent1140 x y z := by
      rw [fullTangent1140,tangent_map1140]
    rw [←hM,show Q=extendStress1140 q by rfl]
    exact (extendStress_transpose1140 ((fullTangent1140 s).map (eval w)) q).symm
  let Y : B→ℂ := fun j=>eval v (rawY1140 s (.inl e) (.inl j))
  have hB (u : Plus B) : y (.inl e) u = Sum.elim Y (fun _=>0) u := by
    cases u <;> simp [y,w,Y,rawY1140,shiftRaw1302]
  let F (k : Fin 2) (i : A) : ℂ := ∑ j,Y j*Q (i,.inl j,.inr k)
  have hArm (k : Fin 2) :
      ((quotientAt1302 s w)ᵀ).mulVec q (.inl e,.inr (.inr (.inr k))) =
        ∑ i,(eval v (rawX1140 (.inl e) i)+t*d e i)*F k i := by
    rw [hFull,transpose_third1140]
    simp [F,x,w,rawX1140,shiftRaw1302,hB,Fintype.sum_sum_type,mul_assoc,←Finset.mul_sum]
  let O (i : A) (u : C) := eval v (rawZ1140 s (.inr i) (.inl u))
  have hO (i : A) (u : Plus C) :
      eval v (rawZ1140 s (.inr i) u)=addSlope1140 (O i) (s i) u := by
    cases u with
    | inl j => rfl
    | inr j => by_cases hj : j=0 <;> simp [rawZ1140,addSlope1140,hj]
  have ho := (own_test_readback1405 s v q hq).1
  have hOwn : ∀ i j,∑ k,addSlope1140 (O i) (s i) k*Q (i,j,k)=0 := by
    intro i j
    simpa only [Q,hO] using ho i j
  have hOld (i : A) (b : B) (c : C) : Q (i,.inl b,.inl c)=0 := rfl
  have hSlope (i : A) : F 0 i=-(s i)*F 1 i :=
    old_B_sum_slope1302 s Q O hOld hOwn Y i
  unfold normalBPair1302
  change _ = ∑ i,(eval v (rawX1140 (.inl e) i)+t*d e i)*
      ((s g-s i)/(s g-s p))*F 1 i
  rw [hArm 0,hArm 1]
  exact normalised_edge_sum1302 s p g _ (F 0) (F 1) hSlope


theorem normal_C_shift_pair_own1405 (s : A→ℂ) (v : FullRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ) (hq : (quotientAt1302 s v*ownVelocitySelector1302)ᵀ.mulVec q=0)
    (d : E→A→ℂ) (t : ℂ) (e : E) (p g : A) :
    normalCPair1302 (quotientAt1302 s (shiftRaw1302 v d t)) q s e p g =
      ∑ i,(eval v (rawX1140 (.inl e) i)+t*d e i)*
        ((s g-s i)/(s g-s p))*edgeCResidual1302 s v q e i := by
  let Q := extendStress1140 q
  let w := shiftRaw1302 v d t
  let x : E⊕A→A→ℂ := fun e i => eval w (rawX1140 e i)
  let y : E⊕A→Plus B→ℂ := fun e j => eval w (rawY1140 s e j)
  let z : E⊕A→Plus C→ℂ := fun e k => eval w (rawZ1140 s e k)
  have hFull : ((quotientAt1302 s w)ᵀ).mulVec q =
      ((tangent1140 x y z)ᵀ).mulVec Q := by
    have hM : ((fullTangent1140 s).map (eval w))=tangent1140 x y z := by
      rw [fullTangent1140,tangent_map1140]
    rw [←hM,show Q=extendStress1140 q by rfl]
    exact (extendStress_transpose1140 ((fullTangent1140 s).map (eval w)) q).symm
  let Y : C→ℂ := fun j=>eval v (rawZ1140 s (.inl e) (.inl j))
  have hC (u : Plus C) : z (.inl e) u = Sum.elim Y (fun _=>0) u := by
    cases u <;> simp [z,w,Y,rawZ1140,shiftRaw1302]
  let F (k : Fin 2) (i : A) : ℂ := ∑ j,Y j*Q (i,.inr k,.inl j)
  have hArm (k : Fin 2) :
      ((quotientAt1302 s w)ᵀ).mulVec q (.inl e,.inr (.inl (.inr k))) =
        ∑ i,(eval v (rawX1140 (.inl e) i)+t*d e i)*F k i := by
    rw [hFull,transpose_second1140]
    simp [F,x,w,rawX1140,shiftRaw1302,hC,Fintype.sum_sum_type,mul_assoc,←Finset.mul_sum]
  let O (i : A) (u : B) := eval v (rawY1140 s (.inr i) (.inl u))
  have hO (i : A) (u : Plus B) :
      eval v (rawY1140 s (.inr i) u)=addSlope1140 (O i) (s i) u := by
    cases u with
    | inl j => rfl
    | inr j => by_cases hj : j=0 <;> simp [rawY1140,addSlope1140,hj]
  have ho := (own_test_readback1405 s v q hq).2
  have hOwn : ∀ i j,∑ k,addSlope1140 (O i) (s i) k*Q (i,k,j)=0 := by
    intro i j
    simpa only [Q,hO] using ho i j
  have hOld (i : A) (b : B) (c : C) : Q (i,.inl b,.inl c)=0 := rfl
  have hSlope (i : A) : F 0 i=-(s i)*F 1 i :=
    old_C_sum_slope1302 s Q O hOld hOwn Y i
  unfold normalCPair1302
  change _ = ∑ i,(eval v (rawX1140 (.inl e) i)+t*d e i)*
      ((s g-s i)/(s g-s p))*F 1 i
  rw [hArm 0,hArm 1]
  exact normalised_edge_sum1302 s p g _ (F 0) (F 1) hSlope


#print axioms normal_B_shift_pair_own1405
#print axioms normal_C_shift_pair_own1405
end RectangularH3.WidthStep
