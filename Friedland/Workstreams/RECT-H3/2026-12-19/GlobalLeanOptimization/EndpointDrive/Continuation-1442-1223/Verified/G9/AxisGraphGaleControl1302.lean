import AxisGraphControl
import GaleCells

namespace RectangularH3.AxisGraph
open MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {I Q G J : Type} [Fintype I] [Fintype Q] [Fintype G] [Fintype J]
    [DecidableEq G] [DecidableEq J]
variable (s : I ↪ Q) (p : Q → G) (v : Q → ℂ)

def GaleCapacity : Prop :=
  ∀ g, Fintype.card (Outside s p g) ≤ Fintype.card J*(Fintype.card (Slots p g)+1)

def galeChart1302 (g : G) : Matrix (J × Option (Slots p g)) (Outside s p g)
    (MvPolynomial (G ⊕ (J × I)) ℂ) :=
  fun r i => X (.inr (r.1,i.val)) * r.2.elim 1 (fun j =>
    (X (.inl (p j.val))-X (.inl (p (s i.val)))) * C (v (s i.val)-v j.val)⁻¹)

theorem gale_chart_open1302 (hv : Function.Injective v) (hn : ∀ j,v j≠0)
    (hcap : GaleCapacity (J:=J) s p) (g : G) :
    Contact.Generic (fun w : G ⊕ (J × I) → ℂ =>
      Function.Injective ((galeChart1302 s p v g).map (eval w)).mulVec) := by
  classical
  obtain ⟨e⟩ : Nonempty (Outside s p g ↪ J × Option (Slots p g)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcap g)
  let w : G → ℂ := fun k => if k=g then 1 else 0
  let Γ : J → I → ℂ := fun r i =>
    if h:p (s i)≠g then if (e ⟨i,h⟩).1=r then 1 else 0 else 0
  let ξ : G ⊕ (J × I) → ℂ := Sum.elim w (fun r_i=>Γ r_i.1 r_i.2)
  apply Contact.generic_injective
  refine ⟨ξ,?_⟩
  intro x y h
  have h0 : ((galeChart1302 s p v g).map (eval ξ)).mulVec (x-y)=0 := by
    rw [Matrix.mulVec_sub,h,sub_self]
  let O (r : J) := {i : Outside s p g // (e i).1=r}
  let f (r : J) (i : O r) : ℂ := (x-y) i.val
  have he (r : J) : Function.Injective (fun i : O r => (e i.val).2) := by
    intro i j hij
    apply Subtype.ext
    apply e.injective
    exact Prod.ext (i.property.trans j.property.symm) hij
  have hc (r : J) : Fintype.card (O r) ≤ Fintype.card (Slots p g)+1 := by
    simpa using Fintype.card_le_of_injective _ (he r)
  have hcol (r : J) (F : Outside s p g → ℂ) :
      ∑ i : O r, F i.val * f r i =
        ∑ i : Outside s p g, Γ r i.val*F i*(x-y) i := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro i hi
      have hn' : ¬(e i).1=r := fun hh=>hi ⟨⟨i,hh⟩,rfl⟩
      simp [Γ,i.property,hn']
    · intro i
      simp [Γ,i.val.property,i.property,f]
  have hsum (r : J) : ∑ i : O r,f r i=0 := by
    have hp := congrFun h0 (r,none)
    have heq : ∑ i : Outside s p g, Γ r i.val*1*(x-y) i=0 := by
      simpa [galeChart1302,ξ,Matrix.mulVec,dotProduct] using hp
    simpa using (hcol r (fun _=>1)).trans heq
  have hrows (r : J) (j : Slots p g) :
      ∑ i : O r, f r i/(v (s i.val.val)-v j.val)=0 := by
    have hp := congrFun h0 (r,some j)
    have heq : ∑ i : Outside s p g,
        Γ r i.val*(v (s i.val)-v j.val)⁻¹*(x-y) i=0 := by
      simpa [galeChart1302,ξ,w,j.property,Matrix.mulVec,dotProduct,
        show ∀ i : Outside s p g,p (s i.val)≠g from fun i=>i.property] using hp
    simpa only [div_eq_mul_inv,mul_comm] using
      (hcol r (fun i=>(v (s i.val)-v j.val)⁻¹)).trans heq
  have hz (r : J) (i : O r) : f r i=0 :=
    Packing.cauchyPlus_kernel (fun i : O r=>v (s i.val.val)) (fun j : Slots p g=>v j.val)
      (hv.comp (s.injective.comp (Subtype.val_injective.comp Subtype.val_injective)))
      (hv.comp Subtype.val_injective) (fun _=>hn _) (fun _=>hn _)
      (fun i j h=>i.val.property ((congrArg p (hv h)).trans j.property))
      (hc r) (f r) (hsum r) (hrows r) i
  apply sub_eq_zero.mp
  funext i
  exact hz (e i).1 ⟨i,rfl⟩

/-- Multi-row colouring uses exactly the same physical slots on each colour;
a different Γ for each colour is used only to exhibit a nonzero polynomial,
then all colours are intersected on one common raw Γ,w. -/
def GaleSimultaneous1302 (w : G → ℂ) (Γ : J → I → ℂ) : Prop :=
  ∀ g (u : I → ℂ), (∀ i,p (s i)=g→u i=0) →
    (∀ r,∑ i,Γ r i*u i=0) →
    (∀ r j,p j=g→∑ i,Γ r i*weight p v w j (s i)*u i=0) →
    ∀ i,u i=0

theorem gale_simultaneous1302 (hv : Function.Injective v) (hn : ∀ j,v j≠0)
    (hcap : GaleCapacity (J:=J) s p) :
    ∃ (w : G→ℂ) (Γ : J→I→ℂ), GaleSimultaneous1302 s p v w Γ := by
  classical
  let : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  obtain ⟨ξ,hξ⟩ := (Contact.generic_forall (gale_chart_open1302 s p v hv hn hcap)).nonempty
  let w (g : G) := ξ (.inl g)
  let Γ (r : J) (i : I) := ξ (.inr (r,i))
  refine ⟨w,Γ,?_⟩
  intro g u hsame hsum hrows i
  let f (t : Outside s p g) := u t.val
  have extSum (F : I → ℂ) :
      (∑ t : Outside s p g,F t.val*f t)=∑ t : I,F t*u t := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _=>rfl)
    intro t ht
    have h : p (s t)=g := by
      by_contra h
      exact ht ⟨⟨t,h⟩,rfl⟩
    rw [hsame _ h,mul_zero]
  have hz : ((galeChart1302 s p v g).map (eval ξ)).mulVec f=0 := by
    funext ⟨r,j⟩
    cases j with
    | none =>
      simpa [galeChart1302,Γ,Matrix.mulVec,dotProduct] using
        (extSum (Γ r)).trans (hsum r)
    | some j =>
      simpa [galeChart1302,Γ,w,weight,div_eq_mul_inv,Matrix.mulVec,dotProduct,mul_assoc] using
        (extSum (fun t=>Γ r t*weight p v w j.val (s t))).trans (hrows r j.val j.property)
  have hf : f=0 := hξ g (hz.trans (Matrix.mulVec_zero _).symm)
  by_cases hi : p (s i)=g
  · exact hsame i hi
  · exact congrFun hf ⟨i,hi⟩

end
#print axioms gale_chart_open1302
#print axioms gale_simultaneous1302
end RectangularH3.AxisGraph
