import ContactOpen

/-!
PROJECTIVE_RECORD §1.  Constructive interpolation at a coordinate frame and
extra marks.  Instead of taking a Gale basis or appealing to a general-position
argument, eliminate the parameters for the frame, then solve one disjoint set
of scalar parameters per extra point.
-/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K I J V D : Type*} [Field K] [Fintype J]

/-- Arbitrary prescribed values, modulo a separate scalar multiple of the
actual projected mark.  In particular the same matrix acts on every mark. -/
def Interpolates (F : Matrix D J K) (x : I → J → K) : Prop :=
  ∀ y : I → D → K, ∃ A : Matrix D J K, ∃ s : I → K,
    ∀ i d, (A *ᵥ x i) d + s i * (F *ᵥ x i) d = y i d

/-- Forgetting unused labels never destroys interpolation. -/
theorem Interpolates.restrict {I' : Type*} {F : Matrix D J K} {x : I → J → K}
    (h : Interpolates F x) (e : I' ↪ I) : Interpolates F (x ∘ e) := by
  classical
  intro y
  obtain ⟨A,s,hs⟩ := h (Function.extend e y 0)
  refine ⟨A,s ∘ e,fun i d => ?_⟩
  simpa only [Function.comp_apply,e.injective.extend_apply] using hs (e i) d

variable [DecidableEq J] [Fintype D]

/-- One corner and one disjoint row of d-1 coordinate positions per excess
label; unused positions are allowed. -/
def marks (e : Option (V × D) ↪ J) : J ⊕ V → J → K :=
  Sum.elim (fun j => Pi.single j 1)
    (fun v => Pi.single (e none) 1 - ∑ t, Pi.single (e (some (v,t))) 1)

theorem eval_extra (e : Option (V × D) ↪ J) {O : Type*}
    (A : Matrix O J K) (v : V) (i : O) :
    (A *ᵥ marks e (.inr v)) i = A i (e none) - ∑ t, A i (e (some (v,t))) := by
  simp only [marks,Sum.elim_inr,mulVec_sub,mulVec_sum,mulVec_single_one,Pi.sub_apply,
    Finset.sum_apply,Matrix.col_apply]

/-- The image of the corner is the all-ones vector. At every surplus
mark only the missing coordinate remains. -/
theorem coordinate_interpolation (K : Type*) [Field K]
    (e : Option (V × D) ↪ J) :
    ∃ F : Matrix (Option D) J K, Interpolates F (marks e) := by
  classical
  let f : Option (V × D) → Option D → K := fun z i =>
    z.elim 1 (fun p => if i = some p.2 then 1 else 0)
  let F : Matrix (Option D) J K := of fun i j => Function.extend e f 0 j i
  have hF (i : Option D) (p : Option (V × D)) : F i (e p) = f p i :=
    congrFun (e.injective.extend_apply f 0 p) i
  have hnone (v : V) : (F *ᵥ marks e (.inr v)) none = 1 := by
    simp [eval_extra,hF,f]
  have hsome (v : V) (i : D) : (F *ᵥ marks e (.inr v)) (some i) = 0 := by
    simp [eval_extra,hF,f]
  refine ⟨F,?_⟩
  intro y
  let w (v : V) (i : Option D) :=
    y (.inr v) i - y (.inl (e none)) i + ∑ t, y (.inl (e (some (v,t)))) i
  let z : Option (V × D) → K := fun p => p.elim 0 (fun q => w q.1 (some q.2))
  let s : J → K := Function.extend e z 0
  have hs (p : Option (V × D)) : s (e p) = z p := e.injective.extend_apply z 0 p
  let A : Matrix (Option D) J K := of fun i j => y (.inl j) i - s j * F i j
  refine ⟨A,Sum.elim s (fun v => w v none),?_⟩
  rintro (j|v) i
  · simp [marks,A]
  · cases i with
    | none =>
      rw [hnone,eval_extra]
      simp only [A,of_apply,hs,hF,z,f,Option.elim_none,Option.elim_some,reduceCtorEq,
        if_false,mul_zero,sub_zero,Sum.elim_inr,mul_one,w]
      abel
    | some i =>
      rw [hsome,eval_extra]
      simp only [A,of_apply,hs,hF,z,f,Option.elim_none,Option.elim_some,
        Option.some.injEq,zero_mul,sub_zero,mul_zero,add_zero,Finset.sum_sub_distrib]
      simp only [mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]
      unfold w
      abel

#print axioms coordinate_interpolation
end
end RectangularH3.Projective
