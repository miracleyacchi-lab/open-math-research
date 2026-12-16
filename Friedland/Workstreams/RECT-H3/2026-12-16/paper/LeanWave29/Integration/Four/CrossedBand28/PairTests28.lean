import SymShare28

/-! Distinct plane sizes. A colour and a label are active in a given
quotient coordinate precisely when the actual marked third vector carries
that coordinate. The two direct rows and the derivative row are kept
together, even for a dependent (none) label. -/
namespace RectangularH3.OneSided.Many.Pair
open _root_.RectangularH3.OneSided.Many.Symmetric
open scoped Matrix BigOperators
open MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {m d : ℕ} {P : Type*} [Fintype P]

abbrev Tags (m : ℕ) (P : Type*) := Labels P m → Bucket m

def Tests (g : P → Fin m) (tag : Tags m P) (k : Bucket m)
    (s : Option P → ℂ) (v : SharedVar P → ℂ) (f h : P → ℂ) : Prop :=
  ∀ j i, tag (pick j i)=k →
    markFirst (mask g j v) i h=0 ∧
    markFirst (mask g j v) i f=0 ∧
    markThird (mask g j v) s i h=0

def Lock (g : P → Fin m) (G : P → Fin d) (tag : Tags m P) (k : Bucket m)
    (s lam : Option P → ℂ) (v w : SharedVar P → ℂ) : Prop :=
  ∀ f h : P → ℂ, Radial G lam w f h →
    Tests g tag k s v f h → f=0 ∧ h=0

abbrev Act (tag : Tags m P) (k : Bucket m) :=
  {r : Fin m × Option P // tag (pick r.1 r.2)=k}

abbrev Row (d : ℕ) (tag : Tags m P) (k : Bucket m) :=
  Labels P d ⊕ (Fin 3 × Act tag k)

variable (g : P → Fin m) (G : P → Fin d) (tag : Tags m P) (k : Bucket m)
    (s lam : Option P → ℂ) (z : J P → ℂ) (q : P ⊕ P → ℂ)

def joint : Matrix (Row d tag k) (P ⊕ P) (MvPolynomial (J P) ℂ) := Matrix.of fun j =>
  j.elim (fun l => Sum.elim
    (fun p => rename Sum.inr (polyMiddle G l p))
    (fun p => C (lam (forget l))*rename Sum.inr (polyMiddle G l p)))
    (fun r => Sum.elim
      (fun p => if r.1=1 then rename Sum.inl
        (multiMatrix g id s 0 (r.2.val.1,0,r.2.val.2) p) else 0)
      (fun p => if r.1=1 then 0 else rename Sum.inl
        (multiMatrix g id s 0 (r.2.val.1,r.1,r.2.val.2) p)))

abbrev product := ((joint g G tag k s lam).map (eval z)).mulVec q

theorem radial (j : Labels P d) :
    product g G tag k s lam z q (.inl j)=
      sharedDot (middle G (v1 z) j) (lhs q) + lam (forget j)*sharedDot (middle G (v1 z) j) (rhs q) := by
  simp only [product,joint,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,eval_rename,eval_middle,map_mul,eval_C,
    sharedDot,Finset.mul_sum,mul_assoc,v1,lhs,rhs,Function.comp_apply]

theorem mark (a : Act tag k) :
    product g G tag k s lam z q (.inr (0,a))=
      markFirst (mask g a.val.1 (v0 z)) a.val.2 (rhs q) ∧
    product g G tag k s lam z q (.inr (1,a))=
      markFirst (mask g a.val.1 (v0 z)) a.val.2 (lhs q) ∧
    product g G tag k s lam z q (.inr (2,a))=
      markThird (mask g a.val.1 (v0 z)) s a.val.2 (rhs q) := by
  refine ⟨Eq.trans ?_ (rows g id s 0 (v0 z) (rhs q) a.val.1 a.val.2).1,
    Eq.trans ?_ (rows g id s 0 (v0 z) (lhs q) a.val.1 a.val.2).1,
    Eq.trans ?_ (rows g id s 0 (v0 z) (rhs q) a.val.1 a.val.2).2.2⟩ <;>
    simp only [product,joint,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
      Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,eval_rename,
      show (0:Fin 3)≠1 from by decide,show (2:Fin 3)≠1 from by decide,if_false,if_true,map_zero,
      zero_mul,Finset.sum_const_zero,zero_add,add_zero,v0,lhs,rhs,Function.comp_apply]

theorem lock_iff : Lock g G tag k s lam (v0 z) (v1 z) ↔
    Function.Injective (product g G tag k s lam z) := by
  constructor
  · intro h u v he
    unfold product at he
    have hz : product g G tag k s lam z (u-v) = 0 := by rw [product,Matrix.mulVec_sub,he,sub_self]
    have ht : Tests g tag k s (v0 z) (lhs (u-v)) (rhs (u-v)) := by
      intro j i hi
      let a : Act tag k := ⟨(j,i),hi⟩
      obtain ⟨A,B,C⟩ := mark g G tag k s lam z (u-v) a
      exact ⟨A.symm.trans (congrFun hz (.inr (0,a))),B.symm.trans (congrFun hz (.inr (1,a))),
        C.symm.trans (congrFun hz (.inr (2,a)))⟩
    obtain ⟨hx,hy⟩ := h (lhs (u-v)) (rhs (u-v))
      (fun j => (radial g G tag k s lam z (u-v) j).symm.trans (congrFun hz (.inl j))) ht
    apply sub_eq_zero.mp
    funext p
    cases p with
    | inl p => exact congrFun hx p
    | inr p => exact congrFun hy p
  · intro h f r hr ht
    let w := Sum.elim f r
    have hz : w=0 := by
      apply h
      change _= ((joint g G tag k s lam).map (eval z)).mulVec 0
      rw [Matrix.mulVec_zero]
      funext j
      cases j with
      | inl j => exact (radial g G tag k s lam z w j).trans (hr j)
      | inr j =>
        obtain ⟨p,a⟩ := j
        obtain ⟨A,B,C⟩ := mark g G tag k s lam z w a
        obtain ⟨h0,h1,h2⟩ := ht a.val.1 a.val.2 a.property
        fin_cases p
        · exact A.trans h0
        · exact B.trans h1
        · exact C.trans h2
    exact ⟨funext fun p => congrFun hz (.inl p),funext fun p => congrFun hz (.inr p)⟩

theorem lock_generic (h : ∃ v w, Lock g G tag k s lam v w) :
    Contact.Generic (fun z : J P → ℂ => Lock g G tag k s lam (v0 z) (v1 z)) := by
  classical
  obtain ⟨v,w,H⟩ := h
  have hi := (lock_iff g G tag k s lam (Sum.elim v w)).mp H
  exact (Contact.generic_injective (joint g G tag k s lam) ⟨_,hi⟩).mono
    (fun z hz => (lock_iff g G tag k s lam z).mpr hz)

variable [DecidableEq P]

theorem simultaneous (tag' : Tags d P)
    (ha : ∀ i, ∃ v w, Lock g G tag i s lam v w)
    (hb : ∀ i, ∃ v w, Lock G g tag' i lam s v w) :
    ∃ v w, Submodule.span ℂ (Set.range (sharedRel v))=⊤ ∧
      Submodule.span ℂ (Set.range (sharedRel w))=⊤ ∧
      (∀ i, Lock g G tag i s lam v w) ∧ (∀ i, Lock G g tag' i lam s w v) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have h1 := pull_generic (Sum.inl : SharedVar P → J P) Sum.inl_injective shared_y_span
  have h2 := pull_generic (Sum.inr : SharedVar P → J P) Sum.inr_injective shared_y_span
  have h3 := Contact.generic_forall (fun i => lock_generic g G tag i s lam (ha i))
  have h4 := pull_generic (Equiv.sumComm (SharedVar P) (SharedVar P))
    (Equiv.sumComm _ _).injective
    (Contact.generic_forall (fun i => lock_generic G g tag' i lam s (hb i)))
  obtain ⟨z,hu,hv,hx,hy⟩ := (h1.and (h2.and (h3.and h4))).nonempty
  exact ⟨v0 z,v1 z,hu,hv,hx,hy⟩

#print axioms lock_iff
#print axioms lock_generic
#print axioms simultaneous
end
end RectangularH3.OneSided.Many.Pair
