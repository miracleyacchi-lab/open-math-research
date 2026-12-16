import A4ManyLabels
import A4ManyFrame

/-! Allow either spare to be an actual receiver. A spare receives only
its own masked rows, whereas an ordinary receiver sees all masks. -/
namespace RectangularH3.OneSided.Many
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {m : ℕ} {P : Type*} [Fintype P]

def SlotClears (g : P → Fin m) (mark : Labels P m → Bucket m) (k : Bucket m)
    (s : Option P → ℂ) (lam : P → ℂ) (v : SharedVar P → ℂ) : Prop :=
  ∀ f : P → ℂ,
    (∀ d i, mark (pick d i)=k → markFirst (mask g d v) i f=0) →
    (∀ d i, mark (pick d i)=k → markSecond (mask g d v) lam i f=0) →
    (∀ d i, mark (pick d i)=k → markThird (mask g d v) s i f=0) → f=0

abbrev Slot (mark : Labels P m → Bucket m) (k : Bucket m) :=
  { r : Fin m × Fin 3 × Option P // mark (pick r.1 r.2.2)=k }

def slotMatrix (g : P → Fin m) (mark : Labels P m → Bucket m) (k : Bucket m)
    (s : Option P → ℂ) (lam : P → ℂ) :
    Matrix (Slot mark k) P (MvPolynomial (SharedVar P) ℂ) :=
  (multiMatrix g id s lam).submatrix Subtype.val id

theorem slot_open (g : P → Fin m) (mark : Labels P m → Bucket m) (k : Bucket m)
    (s : Option P → ℂ) (lam : P → ℂ) (h : ∃ v, SlotClears g mark k s lam v) :
    Contact.Generic (SlotClears g mark k s lam) := by
  suffices eqrank : ∀ v, SlotClears g mark k s lam v ↔
      Function.Injective (((slotMatrix g mark k s lam).map (eval v)).mulVec) by
    obtain ⟨v,hv⟩ := h
    exact (Contact.generic_injective _ ⟨v,(eqrank v).mp hv⟩).mono
      (fun x hx => (eqrank x).mpr hx)
  intro v
  constructor
  · intro h f q hfq
    have hz : ((slotMatrix g mark k s lam).map (eval v)).mulVec (f-q)=0 := by
      rw [Matrix.mulVec_sub,hfq,sub_self]
    apply sub_eq_zero.mp
    exact h (f-q)
      (fun d i hi => (rows g id s lam v (f-q) d i).1.symm.trans (congrFun hz ⟨(d,0,i),hi⟩))
      (fun d i hi => (rows g id s lam v (f-q) d i).2.1.symm.trans (congrFun hz ⟨(d,1,i),hi⟩))
      (fun d i hi => (rows g id s lam v (f-q) d i).2.2.symm.trans (congrFun hz ⟨(d,2,i),hi⟩))
  · intro h f hf₀ hf₁ hf₂
    apply h
    rw [Matrix.mulVec_zero]
    funext ⟨⟨d,j,i⟩,hi⟩
    obtain ⟨a,b,c⟩ := rows g id s lam v f d i
    fin_cases j
    · exact a.trans (hf₀ d i hi)
    · exact b.trans (hf₁ d i hi)
    · exact c.trans (hf₂ d i hi)

#print axioms slot_open
end
end RectangularH3.OneSided.Many
