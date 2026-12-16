import A4SlotMark

/-! In residue one a single tail label is incident with two marks.
Keep the two paired slots in one matrix; intersect the two slice opens
only after proving simultaneous injectivity within each slice. -/
namespace RectangularH3.OneSided.Twin.Mixed
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {P : Type*} [Fintype P]

abbrev Tags (P : Type*) := Labels P → Fin 2
abbrev Weight (P : Type*) := Labels P → Fin 2 → ℂ
def mix (m : Weight P) (j : Labels P) (f : Fin 2 × P → ℂ) (p : P) :=
  ∑ k, m j k * f (k,p)

def Kills (g : P → Fin 2) (tag : Tags P) (m : Weight P) (w : Fin 2)
    (s : Option P → ℂ) (lam : P → ℂ) (v : SharedVar P → ℂ) : Prop :=
  ∀ f : Fin 2 × P → ℂ,
    (∀ d i, tag (pick d i)=w → markFirst (mask g d v) i (mix m (pick d i) f)=0) →
    (∀ d i, tag (pick d i)=w → markSecond (mask g d v) lam i (mix m (pick d i) f)=0) →
    (∀ d i, tag (pick d i)=w → markThird (mask g d v) s i (mix m (pick d i) f)=0) → f=0

abbrev Group (tag : Tags P) (w : Fin 2) :=
  { r : Fin 2 × Fin 3 × Option P // tag (pick r.1 r.2.2)=w }

def matrix (g : P → Fin 2) (tag : Tags P) (m : Weight P) (w : Fin 2)
    (s : Option P → ℂ) (lam : P → ℂ) :
    Matrix (Group tag w) (Fin 2 × P) (MvPolynomial (SharedVar P) ℂ) :=
  Matrix.of fun r (k,p) => C (m (pick r.1.1 r.1.2.2) k) * twinMatrix g id s lam r.1 p

theorem eval_rows (g : P → Fin 2) (tag : Tags P) (m : Weight P) (w : Fin 2)
    (s : Option P → ℂ) (lam : P → ℂ) (v : SharedVar P → ℂ) (f : Fin 2 × P → ℂ)
    (r : Group tag w) :
    ((matrix g tag m w s lam).map (eval v)).mulVec f r =
    ((twinMatrix g id s lam).map (eval v)).mulVec (mix m (pick r.1.1 r.1.2.2) f) r.1 := by
  simp only [matrix,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
    Fintype.sum_prod_type,map_mul,eval_C,mix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem open_kills (g : P → Fin 2) (tag : Tags P) (m : Weight P) (w : Fin 2)
    (s : Option P → ℂ) (lam : P → ℂ) (h : ∃ v, Kills g tag m w s lam v) :
    Contact.Generic (Kills g tag m w s lam) := by
  suffices eqrank : ∀ v, Kills g tag m w s lam v ↔
      Function.Injective (((matrix g tag m w s lam).map (eval v)).mulVec) by
    obtain ⟨v,hv⟩ := h
    exact (Contact.generic_injective _ ⟨v,(eqrank v).mp hv⟩).mono
      (fun x hx => (eqrank x).mpr hx)
  intro v
  constructor
  · intro h f q hfq
    have hz : ((matrix g tag m w s lam).map (eval v)).mulVec (f-q)=0 := by
      rw [Matrix.mulVec_sub,hfq,sub_self]
    have row (d : Fin 2) (r : Fin 3) (i : Option P) (hi : tag (pick d i)=w) :=
      (eval_rows g tag m w s lam v (f-q) ⟨(d,r,i),hi⟩).symm.trans (congrFun hz ⟨(d,r,i),hi⟩)
    apply sub_eq_zero.mp
    exact h (f-q)
      (fun d i hi => (rows g id s lam v (mix m (pick d i) (f-q)) d i).1.symm.trans (row d 0 i hi))
      (fun d i hi => (rows g id s lam v (mix m (pick d i) (f-q)) d i).2.1.symm.trans (row d 1 i hi))
      (fun d i hi => (rows g id s lam v (mix m (pick d i) (f-q)) d i).2.2.symm.trans (row d 2 i hi))
  · intro h f hf₀ hf₁ hf₂
    apply h
    rw [Matrix.mulVec_zero]
    funext ⟨⟨d,j,i⟩,hi⟩
    rw [eval_rows]
    obtain ⟨a,b,c⟩ := rows g id s lam v (mix m (pick d i) f) d i
    fin_cases j
    · exact a.trans (hf₀ d i hi)
    · exact b.trans (hf₁ d i hi)
    · exact c.trans (hf₂ d i hi)

#print axioms open_kills
end
end RectangularH3.OneSided.Twin.Mixed
