import ResearchVerification.Friedland.CommonBorderGlue
import ResearchVerification.Friedland.GenericSquareGrowth

/-! Common-factor parameter space for the grouped collision construction
in odd-axis-complete-rank-strata/PROOF.md, §§2,6, and
even-grouped-closure/PROOF.md. Every column is an actual radial or own
long arm, or the difference of two actual arms on a receiver group.
Only the existence of the individual local full-rank witnesses is
left as a premise; no additional compatibility assumption is needed. -/

namespace ResearchVerification.Friedland.GroupedPolynomialAssembly

open MvPolynomial GroupedCollisionGlue
open scoped BigOperators

variable {I J C R G : Type}

abbrev P (I J C R G : Type) := ((G × I) ⊕ (G × I)) ⊕ (R × (J ⊕ C))
abbrev EqCol (I J C R : Type) := (R × (I ⊕ (J ⊕ C))) ⊕ (R × R)
abbrev Cell (I J C : Type) := I × J × C
abbrev LocalCell (block : I → ℕ) (b : ℕ) (J C : Type) :=
  {q : Cell I J C // block q.1 = b}

/-- The receiver vector is identical on a group. On the preceding block
its coefficient is the fixed label scalar times the group's sender
vector. No component in another block is allowed. -/
noncomputable def xp (block : I → ℕ) (owner : R → ℕ) (group : R → G)
    (scale : R → ℂ) (t : R) (i : I) : MvPolynomial (P I J C R G) ℂ :=
  if block i = owner t then X (.inl (.inl (group t,i)))
  else if block i+1 = owner t then
    MvPolynomial.C (scale t)*X (.inl (.inr (group t,i)))
  else 0

noncomputable def yp (t : R) (j : J) : MvPolynomial (P I J C R G) ℂ :=
  X (.inr (t,.inl j))

noncomputable def zp (t : R) (k : C) : MvPolynomial (P I J C R G) ℂ :=
  X (.inr (t,.inr k))

/-- Actual equations, coefficient by coefficient. This definition also
makes sense over the common polynomial ring. -/
noncomputable def atom {K : Type*} [CommRing K] (owner : R → ℕ)
    (group : R → G) (b : ℕ)
    (x : R → I → K) (y : R → J → K) (z : R → C → K)
    (q : Cell I J C) (c : EqCol I J C R) : K := by
  classical
  exact match c with
  | .inl (t,.inl i) => if i=q.1 then y t q.2.1*z t q.2.2 else 0
  | .inl (t,.inr (.inl j)) =>
    if owner t=b ∧ j=q.2.1 then x t q.1*z t q.2.2 else 0
  | .inl (t,.inr (.inr k)) =>
    if owner t=b ∧ k=q.2.2 then x t q.1*y t q.2.1 else 0
  | .inr (s,t) =>
    if owner s=b+1 ∧ owner t=b+1 ∧ group s=group t then
      (x s q.1-x t q.1)*y t q.2.1*z s q.2.2
    else 0

noncomputable def localMatrix (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ) (b : ℕ) :
    Matrix (LocalCell block b J C) (EqCol I J C R)
      (MvPolynomial (P I J C R G) ℂ) :=
  fun q c => atom owner group b (xp block owner group scale)
    yp zp q.val c

theorem eval_atom (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ) (b : ℕ)
    (v : P I J C R G → ℂ) (q : Cell I J C) (c : EqCol I J C R) :
    eval v (atom owner group b (xp block owner group scale) yp zp q c) =
      atom owner group b (fun t i => eval v (xp block owner group scale t i))
        (fun t j => eval v (yp t j)) (fun t k => eval v (zp t k)) q c := by
  classical
  rcases c with ⟨t,i|j|k⟩|⟨s,t⟩ <;>
    simp only [atom] <;> split <;> simp

theorem supported (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ)
    (v : P I J C R G → ℂ) (t : R) (i : I)
    (h₁ : block i ≠ owner t) (h₂ : block i+1 ≠ owner t) :
    eval v (xp block owner group scale t i)=0 := by
  simp [xp,h₁,h₂]

theorem equal_receiver (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ)
    (v : P I J C R G → ℂ) (s t : R) (b : ℕ) (i : I)
    (hs : owner s=b+1) (ht : owner t=b+1)
    (hg : group s=group t) (hi : block i=b+1) :
    eval v (xp block owner group scale s i)=eval v (xp block owner group scale t i) := by
  simp [xp,hs,ht,hi,hg]

section Linear

variable [Fintype I] [Fintype J] [Fintype C] [Fintype R]

/-- A surjective column matrix has no nonzero row annihilator. -/
theorem annihilator_zero {A B : Type} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) (hM : Function.Surjective M.mulVec)
    (f : A → ℂ) (hf : ∀ b, (∑ a,f a*M a b)=0) : f=0 := by
  classical
  obtain ⟨N,hN⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hM
  have hL : N.transpose*M.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hN
  have hzero : M.transpose.mulVec f=0 := by
    funext b
    simpa [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm] using hf b
  calc
    f=(1 : Matrix A A ℂ).mulVec f := by simp
    _=(N.transpose*M.transpose).mulVec f := by rw [hL]
    _=N.transpose.mulVec (M.transpose.mulVec f) := by rw [Matrix.mulVec_mulVec]
    _=0 := by rw [hzero]; simp

/-- The full actual local detector follows from the polynomial local
matrix evaluated on the same factor tuple. -/
theorem detector_of_surj (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ) (b : ℕ)
    (v : P I J C R G → ℂ)
    (hs : Function.Surjective ((localMatrix (J:=J) (C:=C)
      block owner group scale b).map (eval v)).mulVec) :
    LocalDetector block owner
      (fun t i => eval v (xp block owner group scale t i))
      (fun t j => eval v (yp t j))
      (fun t k => eval v (zp t k)) b := by
  classical
  let x (t : R) (i : I) : ℂ := eval v (xp block owner group scale t i)
  let y (t : R) (j : J) : ℂ := eval v (yp t j)
  let z (t : R) (k : C) : ℂ := eval v (zp t k)
  intro F hsup hrad hown hcross
  have hh (c : EqCol I J C R) :
      (∑ q : Cell I J C,F q*atom owner group b x y z q c)=0 := by
    rcases c with ⟨t,i|j|k⟩|⟨s,t⟩
    · have H := hrad t (fun l => if i=l then 1 else 0)
      unfold eval3 at H
      calc
        _ = ∑ q : Cell I J C,F q*(if i=q.1 then 1 else 0)*y t q.2.1*z t q.2.2 := by
          apply Finset.sum_congr rfl
          intro q _
          by_cases he : i=q.1
          · simp [atom,he]; ring
          · simp [atom,he]
        _ = 0 := H
    · by_cases ho : owner t=b
      · have H := (hown t ho).1 (fun l => if j=l then 1 else 0)
        unfold eval3 at H
        calc
          _ = ∑ q : Cell I J C,F q*x t q.1*(if j=q.2.1 then 1 else 0)*z t q.2.2 := by
            apply Finset.sum_congr rfl
            intro q _
            by_cases he : j=q.2.1
            · simp [atom,ho,he]; ring
            · simp [atom,ho,he]
          _ = 0 := H
      · simp [atom,ho]
    · by_cases ho : owner t=b
      · have H := (hown t ho).2 (fun l => if k=l then 1 else 0)
        unfold eval3 at H
        calc
          _ = ∑ q : Cell I J C,F q*x t q.1*y t q.2.1*(if k=q.2.2 then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro q _
            by_cases he : k=q.2.2
            · simp [atom,ho,he]; ring
            · simp [atom,ho,he]
          _ = 0 := H
      · simp [atom,ho]
    · by_cases h : owner s=b+1 ∧ owner t=b+1 ∧ group s=group t
      · have H := hcross s t h.1 h.2.1
          (fun i hi => equal_receiver block owner group scale v s t b i h.1 h.2.1 h.2.2 hi)
        unfold eval3 at H
        calc
          _ = ∑ q : Cell I J C,F q*(x s q.1-x t q.1)*y t q.2.1*z s q.2.2 := by
            apply Finset.sum_congr rfl
            intro q _
            simp [atom,h]
            ring
          _ = 0 := H
      · simp [atom,h]
  have hsum (c : EqCol I J C R) :
      (∑ q : LocalCell block b J C,
        F q.val*((localMatrix (J:=J) (C:=C) block owner group scale b).map (eval v)) q c)=0 := by
    let d (q : Cell I J C) := F q*atom owner group b x y z q c
    have H := Fintype.sum_subtype_add_sum_subtype
      (fun q : Cell I J C => block q.1=b) d
    have hother : (∑ q : {q : Cell I J C // block q.1 ≠ b},d q.val)=0 := by
      apply Finset.sum_eq_zero
      intro q _
      simp [d,hsup q.val q.property]
    rw [hother,add_zero] at H
    have hsum' := H.trans (hh c)
    simpa only [d,Matrix.map_apply,localMatrix,eval_atom,x,y,z] using hsum'
  have hf := annihilator_zero _ hs (fun q : LocalCell block b J C => F q.val) hsum
  funext q
  by_cases h : block q.1=b
  · exact congrFun hf ⟨q,h⟩
  · exact hsup q h

/-- The finite product of actual nonzero minors gives a common tuple.
This is the precise simultaneous-specialization step of the existing
paper proof, with the original three arms at the endpoint. -/
theorem assemble (B : ℕ) (block : I → ℕ) (owner : R → ℕ)
    (group : R → G) (scale : R → ℂ) (hb : ∀ i,block i < B)
    (hlocal : ∀ b : Fin B, ∃ v : P I J C R G → ℂ,
      Function.Surjective ((localMatrix (J:=J) (C:=C)
        block owner group scale b.val).map (eval v)).mulVec) :
    ∃ x : R → I → ℂ, ∃ y : R → J → ℂ, ∃ z : R → C → ℂ,
      ∀ T : I → J → C → ℂ,
        ∃ u : R → I → ℂ, ∃ w : R → J → ℂ, ∃ s : R → C → ℂ,
          ∀ i j k,T i j k=∑ t,(u t i*(y t j*z t k)+
            x t i*(w t j*z t k)+x t i*(y t j*s t k)) := by
  classical
  choose v hv using hlocal
  choose Q hQ hgood using fun b : Fin B =>
    CommonBorderGlue.surjectivity_polynomial
      (localMatrix (J:=J) (C:=C) block owner group scale b.val) (v b) (hv b)
  have hprod : (∏ b,Q b) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun b _ => hQ b)
  have hex : ∃ v : P I J C R G → ℂ,eval v (∏ b,Q b) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro v
    rw [hn v,map_zero]
  obtain ⟨p,hp⟩ := hex
  have hvalues : (∏ b,eval p (Q b)) ≠ 0 := by simpa only [map_prod] using hp
  refine ⟨fun t i => eval p (xp block owner group scale t i),
    fun t j => eval p (yp t j),fun t k => eval p (zp t k),?_⟩
  apply spans_of_detectors block owner
  · exact supported block owner group scale p
  · intro b
    by_cases hh : b < B
    · let bb : Fin B := ⟨b,hh⟩
      exact detector_of_surj block owner group scale b p
        (hgood bb p (Finset.prod_ne_zero_iff.mp hvalues bb (Finset.mem_univ bb)))
    · intro F hsup _ _ _
      funext q
      exact hsup q (by have H := hb q.1; omega)

end Linear

#print axioms detector_of_surj
#print axioms assemble

end ResearchVerification.Friedland.GroupedPolynomialAssembly
