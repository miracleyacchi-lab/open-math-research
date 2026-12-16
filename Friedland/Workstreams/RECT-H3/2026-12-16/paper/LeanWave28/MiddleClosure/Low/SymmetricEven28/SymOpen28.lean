import SymTest28

namespace RectangularH3.OneSided.Many.Symmetric
open scoped Matrix BigOperators
open MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P R : Type*} [Fintype P] [Fintype R]

abbrev J (P : Type*) := SharedVar P ⊕ SharedVar P
abbrev Row (m : ℕ) (P R : Type*) := Labels P m ⊕ (Fin m × Fin 3 × R)

def polyMiddle (g : P → Fin m) (j : Labels P m) (p : P) : MvPolynomial (SharedVar P) ℂ :=
  j.elim (fun q => X (.inl (q,p)))
    (fun d => bind₁ (polyMask g d) (markPolyRel none p))

theorem eval_middle (g : P → Fin m) (j : Labels P m) (p : P) (v : SharedVar P → ℂ) :
    eval v (polyMiddle g j p)=middle g v j p := by
  cases j <;> simp [polyMiddle,middle,sharedY,eval_mask]

def joint (g : P → Fin m) (recv : R → P) (s lam : Option P → ℂ) :
    Matrix (Row m P R) (P ⊕ P) (MvPolynomial (J P) ℂ) := Matrix.of fun j =>
  j.elim (fun k => Sum.elim
    (fun p => rename Sum.inr (polyMiddle g k p))
    (fun p => C (lam (forget k))*rename Sum.inr (polyMiddle g k p)))
    (fun r => Sum.elim
      (fun p => if r.2.1=1 then rename Sum.inl
        (multiMatrix g (some ∘ recv) s 0 (r.1,0,r.2.2) p) else 0)
      (fun p => if r.2.1=1 then 0 else rename Sum.inl
        (multiMatrix g (some ∘ recv) s 0 r p)))

def lhs (q : P ⊕ P → ℂ) := q ∘ Sum.inl
def rhs (q : P ⊕ P → ℂ) := q ∘ Sum.inr
def v0 (z : J P → ℂ) := z ∘ Sum.inl
def v1 (z : J P → ℂ) := z ∘ Sum.inr

variable (g : P → Fin m) (recv : R → P) (s lam : Option P → ℂ) (z : J P → ℂ) (q : P ⊕ P → ℂ)

abbrev product (g : P → Fin m) (recv : R → P) (s lam : Option P → ℂ)
    (z : J P → ℂ) (q : P ⊕ P → ℂ) :=
  ((joint g recv s lam).map (eval z)).mulVec q

theorem product_radial (j : Labels P m) :
    product g recv s lam z q (.inl j)=
      sharedDot (middle g (v1 z) j) (lhs q) + lam (forget j)*sharedDot (middle g (v1 z) j) (rhs q) := by
  simp only [product,joint,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,eval_rename,eval_middle,map_mul,eval_C,
    sharedDot,Finset.mul_sum,mul_assoc,v1,lhs,rhs,Function.comp_apply]

theorem product_mark (d : Fin m) (i : R) :
    product g recv s lam z q (.inr (d,0,i))=
      markFirst (mask g d (v0 z)) (some (recv i)) (rhs q) ∧
    product g recv s lam z q (.inr (d,1,i))=
      markFirst (mask g d (v0 z)) (some (recv i)) (lhs q) ∧
    product g recv s lam z q (.inr (d,2,i))=
      markThird (mask g d (v0 z)) s (some (recv i)) (rhs q) := by
  refine ⟨Eq.trans ?_ (rows g (some ∘ recv) s 0 (v0 z) (rhs q) d i).1,
    Eq.trans ?_ (rows g (some ∘ recv) s 0 (v0 z) (lhs q) d i).1,
    Eq.trans ?_ (rows g (some ∘ recv) s 0 (v0 z) (rhs q) d i).2.2⟩ <;>
    simp only [product,joint,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
      Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,eval_rename,
      show (0:Fin 3)≠1 from by decide,show (2:Fin 3)≠1 from by decide,if_false,if_true,map_zero,
      zero_mul,Finset.sum_const_zero,zero_add,add_zero,v0,lhs,rhs,Function.comp_apply]

theorem joint_equiv :
    Slice g recv s lam (v0 z) (v1 z) ↔ Function.Injective (product g recv s lam z) := by
  constructor
  · intro h u v he
    unfold product at he
    have hz : product g recv s lam z (u-v) = 0 := by rw [product,Matrix.mulVec_sub,he,sub_self]
    have hmark (d : Fin m) (i : R) := product_mark g recv s lam z (u-v) d i
    obtain ⟨hx,hy⟩ := h (lhs (u-v)) (rhs (u-v))
      (fun j => (product_radial g recv s lam z (u-v) j).symm.trans (congrFun hz (.inl j)))
      (fun d i => (hmark d i).1.symm.trans (congrFun hz (.inr (d,0,i))))
      (fun d i => (hmark d i).2.1.symm.trans (congrFun hz (.inr (d,1,i))))
      (fun d i => (hmark d i).2.2.symm.trans (congrFun hz (.inr (d,2,i))))
    apply sub_eq_zero.mp
    funext p
    cases p with
    | inl p => exact congrFun hx p
    | inr p => exact congrFun hy p
  · intro h f r hr h0 h1 h2
    let w := Sum.elim f r
    have hz : w=0 := by
      apply h
      change _= ((joint g recv s lam).map (eval z)).mulVec 0
      rw [Matrix.mulVec_zero]
      funext j
      cases j with
      | inl j => exact (product_radial g recv s lam z w j).trans (hr j)
      | inr j =>
        obtain ⟨d,p,i⟩ := j
        obtain ⟨a,b,c⟩ := product_mark g recv s lam z w d i
        fin_cases p
        · exact a.trans (h0 d i)
        · exact b.trans (h1 d i)
        · exact c.trans (h2 d i)
    exact ⟨funext fun p => congrFun hz (.inl p),funext fun p => congrFun hz (.inr p)⟩

theorem slice_generic (h : ∃ v w, Slice g recv s lam v w) :
    Contact.Generic (fun z : J P → ℂ => Slice g recv s lam (v0 z) (v1 z)) := by
  obtain ⟨v,w,H⟩ := h
  have hi := (joint_equiv g recv s lam (Sum.elim v w)).mp H
  exact (Contact.generic_injective (joint g recv s lam) ⟨_,hi⟩).mono
    (fun z hz => (joint_equiv g recv s lam z).mpr hz)

#print axioms product_radial
#print axioms product_mark
#print axioms joint_equiv
#print axioms slice_generic
end
end RectangularH3.OneSided.Many.Symmetric
