import AxisGraphControl

/-! Colour charts of an arbitrary number of Gale rows.  We specialize
the *same* matrix M to a different indicator partition for each colour
only to prove that its respective determinant is nonzero. Then all
determinants hold at a single choice of both M and the pair weights. -/
namespace RectangularH3.AxisGraph
open MvPolynomial
noncomputable section
variable {I Q G : Type} [Fintype I] [Fintype Q] [Fintype G] [DecidableEq G]
variable (s : I ↪ Q) (p : Q → G) (v : Q → ℂ) (h : ℕ)

def MultiCapacity : Prop :=
  ∀ g, Fintype.card (Outside s p g) ≤ h*(Fintype.card (Slots p g)+1)

abbrev Params (I G : Type) (h : ℕ) := G ⊕ Fin h × I

def multiChart (g : G) :
    Matrix (Fin h × Option (Slots p g)) (Outside s p g) (MvPolynomial (Params I G h) ℂ) :=
  fun j i => X (.inr (j.1,i.val)) * j.2.elim 1 (fun q =>
    (X (.inl (p q.val))-X (.inl (p (s i.val)))) * C (v (s i.val)-v q.val)⁻¹)

omit [Fintype Q] [Fintype G] in
theorem multi_mul (g : G) (w : Params I G h → ℂ) (u : Outside s p g → ℂ)
    (k : Fin h) (j : Slots p g) :
    ((multiChart s p v h g).map (eval w)).mulVec u (k,some j) =
      ∑ i, w (.inr (k,i.val)) * weight p v (w ∘ Sum.inl) j.val (s i.val) * u i := by
  simp [Matrix.mulVec,dotProduct,multiChart,weight,div_eq_mul_inv]

omit [Fintype Q] [Fintype G] in
theorem multi_sum (g : G) (w : Params I G h → ℂ) (u : Outside s p g → ℂ)
    (k : Fin h) :
    ((multiChart s p v h g).map (eval w)).mulVec u (k,none) =
      ∑ i, w (.inr (k,i.val)) * u i := by
  simp [Matrix.mulVec,dotProduct,multiChart]

omit [Fintype G] in
theorem multi_open (hv : Function.Injective v) (hn : ∀ j, v j ≠ 0)
    (hc : MultiCapacity s p h) (g : G) :
    Contact.Generic (fun w : Params I G h → ℂ =>
      Function.Injective ((multiChart s p v h g).map (eval w)).mulVec) := by
  classical
  obtain ⟨e⟩ : Nonempty (Outside s p g ↪ Fin h × Option (Slots p g)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc g)
  let w : Params I G h → ℂ := Sum.elim (fun x => if x=g then 1 else 0)
    (fun a => if hi : p (s a.2) ≠ g then if (e ⟨a.2,hi⟩).1=a.1 then 1 else 0 else 0)
  apply Contact.generic_injective
  refine ⟨w, ?_⟩
  intro x y he
  have h0 : ((multiChart s p v h g).map (eval w)).mulVec (x-y) = 0 := by
    rw [Matrix.mulVec_sub,he,sub_self]
  apply sub_eq_zero.mp
  funext t
  let k := (e t).1
  let F := {i : Outside s p g // (e i).1 = k}
  let d : F ↪ Option (Slots p g) := ⟨fun i => (e i.val).2, fun i j he =>
    Subtype.ext (e.injective (Prod.ext (i.property.trans j.property.symm) he))⟩
  have hsize : Fintype.card F ≤ Fintype.card (Slots p g)+1 := by
    simpa using Fintype.card_le_of_embedding d
  have hw (i : Outside s p g) : w (.inr (k,i.val)) = if (e i).1=k then 1 else 0 := by
    simp [w,i.property]
  have split (f : Outside s p g → ℂ) :
      (∑ i : F, f i.val) = ∑ i : Outside s p g, w (.inr (k,i.val)) * f i := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro i hi
      have hk : (e i).1 ≠ k := fun h => hi ⟨⟨i,h⟩,rfl⟩
      rw [hw,if_neg hk,zero_mul]
    · intro i
      rw [hw,if_pos i.property,one_mul]
  let U (i : F) := v (s i.val.val)
  let V (j : Slots p g) := v j.val
  let Z (i : F) := (x-y) i.val
  have hd (i : F) (j : Slots p g) : U i ≠ V j :=
    fun h => i.val.property ((congrArg p (hv h)).trans j.property)
  have hsum : (∑ i, Z i) = 0 := (split (x-y)).trans
    ((multi_sum s p v h g w _ k).symm.trans (congrFun h0 _))
  have hz (j : Slots p g) : (∑ i, Z i/(U i - V j)) = 0 := by
    refine (split (fun i => (x-y) i/(v (s i.val)-V j))).trans ?_
    refine Eq.trans ?_ ((multi_mul s p v h g w (x-y) k j).symm.trans (congrFun h0 _))
    apply Finset.sum_congr rfl
    intro i _
    have heq : weight p v (w ∘ Sum.inl) j.val (s i.val) =
        1 / (v (s i.val)-V j) := by simp [weight,w,j.property,i.property,V]
    rw [heq,div_eq_mul_inv,div_eq_mul_inv]
    ring
  have hh := Packing.cauchyPlus_kernel U V
    (hv.comp (s.injective.comp (Subtype.val_injective.comp Subtype.val_injective)))
    (hv.comp Subtype.val_injective) (fun _ => hn _) (fun _ => hn _) hd hsize Z hsum hz
  exact hh ⟨t,rfl⟩

def SimultaneousRows (w : G → ℂ) (M : Fin h → I → ℂ) : Prop :=
  ∀ g (u : I → ℂ), (∀ i, p (s i) = g → u i = 0) →
    (∀ k, (∑ i, M k i*u i) = 0) →
    (∀ k j, p j = g → ∑ i, M k i * weight p v w j (s i) * u i = 0) →
    ∀ i, u i = 0

theorem simultaneous_rows (hv : Function.Injective v) (hn : ∀ j, v j ≠ 0)
    (hc : MultiCapacity s p h) : ∃ w M, SimultaneousRows s p v h w M := by
  let : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  obtain ⟨w, hw⟩ := (Contact.generic_forall (multi_open s p v h hv hn hc)).nonempty
  refine ⟨w ∘ Sum.inl,fun k i => w (.inr (k,i)), ?_⟩
  intro g u hsame hsum hrows i
  let f (t : Outside s p g) := u t.val
  have extSum (F : I → ℂ) :
      (∑ t : Outside s p g, F t.val * f t) = ∑ t : I, F t * u t := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro t ht
    have h : p (s t) = g := by
      by_contra h
      exact ht ⟨⟨t,h⟩,rfl⟩
    rw [hsame _ h, mul_zero]
  have hz : ((multiChart s p v h g).map (eval w)).mulVec f = 0 := by
    funext ⟨k,j⟩
    cases j with
    | none =>
      rw [multi_sum]
      exact (extSum (fun t => w (.inr (k,t)))).trans (hsum k)
    | some j =>
      rw [multi_mul]
      exact (extSum (fun t => w (.inr (k,t))*weight p v (w ∘ Sum.inl) j.val (s t))).trans
        (hrows k j.val j.property)
  have hu : f = 0 := hw g (hz.trans (Matrix.mulVec_zero _).symm)
  by_cases hi : p (s i) = g
  · exact hsame i hi
  · exact congrFun hu ⟨i,hi⟩

#print axioms simultaneous_rows
end
end RectangularH3.AxisGraph
