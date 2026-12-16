import HWitnessTransport
import MarkRectangular

namespace RectangularH3.OneSided
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {P Q T U : Type*} [Fintype P] [Fintype Q] [Fintype T] [Fintype U]

def markFirst (v : SharedVar P → ℂ) (j : Option P) (f : P → ℂ) : ℂ :=
  sharedDot (sharedRel v j) f

def markSecond (v : SharedVar P → ℂ) (lam : P → ℂ) (j : Option P) (f : P → ℂ) : ℂ :=
  sharedDot (fun p => lam p * sharedRel v j p) f

def markThird (v : SharedVar P → ℂ) (s : Option P → ℂ) (j : Option P) (f : P → ℂ) : ℂ :=
  ∑ k, (sharedV v k - sharedV v j) / (s k - s j) * sharedDot (sharedRel v k) f

def MarkBlock (recv : T → Option P) (s : Option P → ℂ) (lam : P → ℂ)
    (v : SharedVar P → ℂ) : Prop :=
  ∀ f : P → ℂ,
    (∀ i, markFirst v (recv i) f=0) →
    (∀ i, markSecond v lam (recv i) f=0) →
    (∀ i, markThird v s (recv i) f=0) → f=0

def markPolyRel (j : Option P) (p : P) : MvPolynomial (SharedVar P) ℂ :=
  j.elim (-(∑ k : P, X (.inl (k,p)))) (fun k => X (.inl (k,p)))

def markPolyV (j : Option P) : MvPolynomial (SharedVar P) ℂ :=
  X (.inr j)

@[simp] theorem eval_markPolyRel (v : SharedVar P → ℂ) (j : Option P) (p : P) :
    eval v (markPolyRel j p) = sharedRel v j p := by
  cases j <;> simp [markPolyRel,sharedRel,sharedY]

omit [Fintype P] in
@[simp] theorem eval_markPolyV (v : SharedVar P → ℂ) (j : Option P) :
    eval v (markPolyV j) = sharedV v j := by simp [markPolyV,sharedV]

def allMarkMatrix (recv : T → Option P) (s : Option P → ℂ) (lam : P → ℂ) :
    Matrix (Fin 3 × T) P (MvPolynomial (SharedVar P) ℂ) :=
  Matrix.of fun (d,i) p =>
    if d=0 then markPolyRel (recv i) p else
    if d=1 then C (lam p) * markPolyRel (recv i) p else
      ∑ j, (markPolyV j - markPolyV (recv i)) *
        C ((s j - s (recv i))⁻¹) * markPolyRel j p

omit [Fintype T] in
theorem all_mark_matrix_rows (recv : T → Option P) (s : Option P → ℂ)
    (lam : P → ℂ) (v : SharedVar P → ℂ) (f : P → ℂ) (i : T) :
    let a := ((allMarkMatrix recv s lam).map (eval v)).mulVec f
    a (0,i) = markFirst v (recv i) f ∧
    a (1,i) = markSecond v lam (recv i) f ∧
    a (2,i) = markThird v s (recv i) f := by
  constructor
  · simp [allMarkMatrix,Matrix.mulVec,dotProduct,markFirst,sharedDot]
  constructor
  · simp [allMarkMatrix,Matrix.mulVec,dotProduct,markSecond,sharedDot]
  · classical
    simp only [allMarkMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false,
      map_sum,map_mul,map_sub,eval_C,eval_markPolyRel,eval_markPolyV,markThird,sharedDot]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [div_eq_mul_inv]
    ring

theorem mark_block_open (recv : T → Option P) (s : Option P → ℂ) (lam : P → ℂ)
    (h : ∃ v, MarkBlock recv s lam v) : Contact.Generic (MarkBlock recv s lam) := by
  suffices eqrank : ∀ v, MarkBlock recv s lam v ↔
      Function.Injective (((allMarkMatrix recv s lam).map (eval v)).mulVec) by
    obtain ⟨v,hv⟩ := h
    exact (Contact.generic_injective _ ⟨v,(eqrank v).mp hv⟩).mono
      (fun x hx => (eqrank x).mpr hx)
  intro v
  constructor
  · intro h f g hfg
    have hz : ((allMarkMatrix recv s lam).map (eval v)).mulVec (f-g)=0 := by
      rw [Matrix.mulVec_sub,hfg,sub_self]
    apply sub_eq_zero.mp
    exact h (f-g)
      (fun i => (all_mark_matrix_rows recv s lam v (f-g) i).1.symm.trans (congrFun hz (0,i)))
      (fun i => (all_mark_matrix_rows recv s lam v (f-g) i).2.1.symm.trans (congrFun hz (1,i)))
      (fun i => (all_mark_matrix_rows recv s lam v (f-g) i).2.2.symm.trans (congrFun hz (2,i)))
  · intro h f hf₀ hf₁ hf₂
    apply h
    rw [Matrix.mulVec_zero]
    funext ⟨d,i⟩
    obtain ⟨a,b,c⟩ := all_mark_matrix_rows recv s lam v f i
    fin_cases d
    · exact a.trans (hf₀ i)
    · exact b.trans (hf₁ i)
    · exact c.trans (hf₂ i)

#print axioms mark_block_open
end
end RectangularH3.OneSided
