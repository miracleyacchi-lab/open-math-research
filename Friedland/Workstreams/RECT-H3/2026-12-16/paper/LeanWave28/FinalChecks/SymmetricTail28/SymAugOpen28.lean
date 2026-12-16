import SymAug28

namespace RectangularH3.OneSided.Many.Symmetric
open scoped Matrix BigOperators
open MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P R : Type*} [Fintype P] [Fintype R]
variable (g : P → Fin m) (rec : R → P) (a : Mark m P) (s lam : Option P → ℂ)
    (z : J P → ℂ) (q : P ⊕ P → ℂ)

def augJoint : Matrix (Option (Row m P R)) (P ⊕ P) (MvPolynomial (J P) ℂ) :=
  Matrix.of fun j => j.elim
    (Sum.elim (fun _ => 0)
      (fun p => rename Sum.inl (multiMatrix g id s 0 (a.1,0,a.2) p)))
    (joint g rec s lam)

abbrev augProduct :=
  ((augJoint g rec a s lam).map (eval z)).mulVec q

theorem product_last :
    augProduct g rec a s lam z q none=
      markFirst (mask g a.1 (v0 z)) a.2 (rhs q) := by
  refine Eq.trans ?_ (rows g id s 0 (v0 z) (rhs q) a.1 a.2).1
  simp only [augProduct,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_sum_type]
  change (∑ i : P, eval z (0 : MvPolynomial (J P) ℂ) * q (.inl i)) +
      (∑ i : P, eval z (rename Sum.inl (multiMatrix g id s 0 (a.1,0,a.2) i)) * q (.inr i)) = _
  simp only [eval_rename,map_zero,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

theorem aug_equiv :
    Aug g rec a s lam (v0 z) (v1 z) ↔ Function.Injective (augProduct g rec a s lam z) := by
  constructor
  · intro h u v he
    unfold augProduct at he
    have hz : augProduct g rec a s lam z (u-v) = 0 := by rw [augProduct,Matrix.mulVec_sub,he,sub_self]
    have hn (j) : product g rec s lam z (u-v) j=0 := congrFun hz (some j)
    have hmark (d : Fin m) (i : R) := product_mark g rec s lam z (u-v) d i
    obtain ⟨hx,hy⟩ := h (lhs (u-v)) (rhs (u-v))
      (fun j => (product_radial g rec s lam z (u-v) j).symm.trans (hn (.inl j)))
      (fun d i => (hmark d i).1.symm.trans (hn (.inr (d,0,i))))
      (fun d i => (hmark d i).2.1.symm.trans (hn (.inr (d,1,i))))
      (fun d i => (hmark d i).2.2.symm.trans (hn (.inr (d,2,i))))
      ((product_last g rec a s lam z (u-v)).symm.trans (congrFun hz none))
    apply sub_eq_zero.mp
    funext p
    cases p with
    | inl p => exact congrFun hx p
    | inr p => exact congrFun hy p
  · intro h f r hr h0 h1 h2 h3
    let w := Sum.elim f r
    have hz : w=0 := by
      apply h
      change _= ((augJoint g rec a s lam).map (eval z)).mulVec 0
      rw [Matrix.mulVec_zero]
      funext j
      cases j with
      | none => exact (product_last g rec a s lam z w).trans h3
      | some j =>
        change product g rec s lam z w j=0
        cases j with
        | inl j => exact (product_radial g rec s lam z w j).trans (hr j)
        | inr j =>
          obtain ⟨d,p,i⟩ := j
          obtain ⟨A,B,C⟩ := product_mark g rec s lam z w d i
          fin_cases p
          · exact A.trans (h0 d i)
          · exact B.trans (h1 d i)
          · exact C.trans (h2 d i)
    exact ⟨funext fun p => congrFun hz (.inl p),funext fun p => congrFun hz (.inr p)⟩

theorem aug_generic (h : ∃ v w, Aug g rec a s lam v w) :
    Contact.Generic (fun z : J P → ℂ => Aug g rec a s lam (v0 z) (v1 z)) := by
  obtain ⟨v,w,H⟩ := h
  have hi := (aug_equiv g rec a s lam (Sum.elim v w)).mp H
  exact (Contact.generic_injective (augJoint g rec a s lam) ⟨_,hi⟩).mono
    (fun z hz => (aug_equiv g rec a s lam z).mpr hz)

variable {n : ℕ} [NeZero m]

theorem aug_slices (hw : m≤2*n) (s : Option (Tail m n) → ℂ) (hs : Function.Injective s) :
    ∃ v w, Submodule.span ℂ (Set.range (sharedRel v))=⊤ ∧
      Submodule.span ℂ (Set.range (sharedRel w))=⊤ ∧
      (∀ k, Aug hue (recv k) (addMark k) s s v w) ∧
      (∀ k, Aug hue (recv k) (addMark k) s s w v) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have h1 := pull_generic (Sum.inl : SharedVar (Tail m n) → J (Tail m n)) Sum.inl_injective shared_y_span
  have h2 := pull_generic (Sum.inr : SharedVar (Tail m n) → J (Tail m n)) Sum.inr_injective shared_y_span
  have h3 := Contact.generic_forall (fun k => aug_generic hue (recv k) (addMark k) s s
    (by obtain ⟨v,hv⟩ := aug_witness k hw s s hs hs; exact ⟨v,base,hv⟩))
  have h4 := pull_generic (Equiv.sumComm (SharedVar (Tail m n)) (SharedVar (Tail m n)))
    (Equiv.sumComm _ _).injective h3
  obtain ⟨z,hu,hv,hx,hy⟩ := (h1.and (h2.and (h3.and h4))).nonempty
  exact ⟨v0 z,v1 z,hu,hv,hx,hy⟩

#print axioms aug_equiv
#print axioms aug_generic
#print axioms aug_slices
end
end RectangularH3.OneSided.Many.Symmetric
