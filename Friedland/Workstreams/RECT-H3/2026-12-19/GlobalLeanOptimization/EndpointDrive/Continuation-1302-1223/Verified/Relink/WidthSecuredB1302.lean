import WidthEdgeScalar1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

variable {E A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The two actual added-coordinate old velocity columns are combined
with the slope of the other endpoint, then divided by its slope gap. -/
noncomputable def normalBPair1302 (M : Matrix (NewTen A B C) (AllArms E A B C) ℂ) (q : NewTen A B C→ℂ)
    (s : A→ℂ) (e : E) (p g : A) : ℂ :=
  ((Mᵀ.mulVec q (.inl e,.inr (.inr (.inr 0))))+
    s g*(Mᵀ.mulVec q (.inl e,.inr (.inr (.inr 1)))))/(s g-s p)

/-- The actual normalised old velocity, supported solely in the two new
coordinates of its original old arm. -/
noncomputable def normalBVelocity1302 (s : A→ℂ) (e : E) (p g : A) :
    AllArms E A B C→ℂ := by
  classical
  exact (s g-s p)⁻¹ • (Pi.single (.inl e,.inr (.inr (.inr 0))) 1 +
    s g • Pi.single (.inl e,.inr (.inr (.inr 1))) 1)

theorem normal_B_velocity_read1302 [Fintype E]
    (M : Matrix (NewTen A B C) (AllArms E A B C) ℂ) (q : NewTen A B C→ℂ)
    (s : A→ℂ) (e : E) (p g : A) :
    dotProduct q (M.mulVec (normalBVelocity1302 s e p g)) =
      normalBPair1302 M q s e p g := by
  classical
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
  unfold normalBVelocity1302 normalBPair1302
  rw [dotProduct_smul,dotProduct_add,dotProduct_smul,dotProduct_single_one,
    dotProduct_single_one]
  simp only [smul_eq_mul,div_eq_mul_inv]
  ring

noncomputable def edgeBResidual1302 (s : A→ℂ) (v : FullRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ) (e : E) (i : A) : ℂ :=
  ∑ j,eval v (rawY1140 s (.inl e) (.inl j))*extendStress1140 q (i,.inl j,.inr 1)

/-- At any parameter, the literal normalised old-edge pair reads the
original row residuals with their actual perturbed endpoint weights. -/
theorem normal_B_shift_pair1302 (s : A→ℂ) (v : FullRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ) (hq : (quotientAt1302 s v)ᵀ.mulVec q=0)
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
  have ho := (own_from_quotient_zero1302 s v q hq).1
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

/-- Genuine first-order coefficient on a secured old edge: changing only
its old first-factor entries cannot create any other row coefficient. -/
theorem normal_B_derivative1302 (s : A→ℂ) (v : FullRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ) (hq : (quotientAt1302 s v)ᵀ.mulVec q=0)
    (d : E→A→ℂ) (e : E) (p g : A) :
    normalBPair1302 (quotientAt1302 s (shiftRaw1302 v d 1)-quotientAt1302 s v) q s e p g =
      ∑ i,d e i*((s g-s i)/(s g-s p))*edgeBResidual1302 s v q e i := by
  have h0 := normal_B_shift_pair1302 s v q hq d 0 e p g
  have h1 := normal_B_shift_pair1302 s v q hq d 1 e p g
  have hv : shiftRaw1302 v d 0=v := by
    funext j
    rcases j with ⟨e,i⟩|j <;> simp [shiftRaw1302]
  rw [hv] at h0
  have hh : normalBPair1302 (quotientAt1302 s v) q s e p g=0 := by
    simp [normalBPair1302,hq]
  rw [hh] at h0
  simp only [zero_mul,add_zero] at h0
  have hZ : ((quotientAt1302 s (shiftRaw1302 v d 1)-quotientAt1302 s v)ᵀ).mulVec q =
      (quotientAt1302 s (shiftRaw1302 v d 1))ᵀ.mulVec q := by
    rw [Matrix.transpose_sub,Matrix.sub_mulVec,hq,sub_zero]
  calc
    _ = normalBPair1302 (quotientAt1302 s (shiftRaw1302 v d 1)) q s e p g := by
      unfold normalBPair1302
      rw [hZ]
    _ = _ := by
      rw [h1]
      simp only [one_mul,add_mul,Finset.sum_add_distrib,←h0,zero_add]

theorem secured_B_one_slot1302 (s : A→ℂ) (v : FullRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ) (hq : (quotientAt1302 s v)ᵀ.mulVec q=0)
    (d : E→A→ℂ) (e : E) (p g l : A) (hd : ∀ i,d e i=if i=l then 1 else 0) :
    normalBPair1302 (quotientAt1302 s (shiftRaw1302 v d 1)-quotientAt1302 s v) q s e p g =
      ((s g-s l)/(s g-s p))*edgeBResidual1302 s v q e l := by
  rw [normal_B_derivative1302 s v q hq d e p g]
  simp [hd,ite_mul]

#print axioms normal_B_velocity_read1302
#print axioms normal_B_shift_pair1302
#print axioms normal_B_derivative1302
#print axioms secured_B_one_slot1302
end RectangularH3.WidthStep
