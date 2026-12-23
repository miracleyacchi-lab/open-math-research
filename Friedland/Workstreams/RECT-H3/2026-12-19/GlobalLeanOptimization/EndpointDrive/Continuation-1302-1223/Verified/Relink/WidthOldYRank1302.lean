import WidthRowActual1140
import WidthRowZero1140
import WidthCommonOpen1140
import Mathlib.Data.Matrix.ColumnRowPartitioned
namespace RectangularH3.WidthStep
open Matrix MvPolynomial

/-- Original old-B columns, indexed by the actual old edge labels. -/
noncomputable def oldYPoly1302 {E A B C F : Type*} (f : F→E) :
    Matrix B F (MvPolynomial (WidthRaw E A B C) ℂ) :=
  fun i j=>X (.inl (f j,i))

theorem old_Y_span_witness1302 {E A B C F : Type*}
    [Fintype B] [Fintype F] (f : F→E) (hf : Function.Injective f)
    (hcard : Fintype.card B≤Fintype.card F) :
    ∃ v : WidthRaw E A B C→ℂ,
      Function.Surjective ((oldYPoly1302 f).map (eval v)).mulVec := by
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let Y (e : E) (b : B) : ℂ := if e=f (emb b) then 1 else 0
  let v : WidthRaw E A B C→ℂ := fun q=>match q with
    | .inl (e,b)=>Y e b
    | _=>0
  refine ⟨v,surjective_of_unit_preimages1140 _ ?_⟩
  intro b
  refine ⟨Pi.single (emb b) 1,?_⟩
  rw [Matrix.mulVec_single_one]
  funext i
  simp [Matrix.col,oldYPoly1302,Matrix.map_apply,v,Y,hf.eq_iff,emb.injective.eq_iff,
    Pi.single_apply,eq_comm]

/-- Independent old edge columns are witnessed on the very same raw
space as the row tests; no new variables or independent pair labels. -/
theorem old_Y_independent_witness1302 {E A B C F : Type*}
    [Fintype B] [Fintype F] (f : F→E) (hf : Function.Injective f)
    (hcard : Fintype.card F≤Fintype.card B) :
    ∃ v : WidthRaw E A B C→ℂ,
      Function.Surjective (((oldYPoly1302 f).map (eval v))ᵀ).mulVec := by
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let Y (e : E) (b : B) : ℂ := if ∃ j : F, e=f j ∧ b=emb j then 1 else 0
  let v : WidthRaw E A B C→ℂ := fun q=>match q with
    | .inl (e,b)=>Y e b
    | _=>0
  refine ⟨v,surjective_of_unit_preimages1140 _ ?_⟩
  intro j
  refine ⟨Pi.single (emb j) 1,?_⟩
  rw [Matrix.mulVec_single_one]
  funext k
  simp [Matrix.col,Matrix.transpose_apply,Matrix.map_apply,oldYPoly1302,v,Y,hf.eq_iff,
    Pi.single_apply,eq_comm]

theorem inj_of_transpose_surjective1302 {I J : Type*}
    [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : Function.Surjective Mᵀ.mulVec) : Function.Injective M.mulVec := by
  intro q q' hh
  have hz : (q-q')ᵥ* Mᵀ=0 := by
    rw [Matrix.vecMul_transpose,Matrix.mulVec_sub,hh,sub_self]
  exact sub_eq_zero.mp (vecMul_zero_of_surj1140 Mᵀ h _ hz)

/-- One common old-row raw point realises the two augmented independent
banks (secured edge included) and the combined independent labels
excluding that edge. These are precisely the rank requirements for ω. -/
theorem old_Y_omega_rank_open1302 {E A B C P H : Type}
    [Fintype B] [Fintype P] [Fintype H] (e : E)
    (f : P→E) (g : H→E)
    (hF : Function.Injective (Sum.elim (fun _ : Unit=>e) f))
    (hG : Function.Injective (Sum.elim (fun _ : Unit=>e) g))
    (hD : Function.Injective (Sum.elim f g))
    (hcF : 1+Fintype.card P≤Fintype.card B)
    (hcG : 1+Fintype.card H≤Fintype.card B)
    (hcD : Fintype.card B≤Fintype.card P+Fintype.card H) :
    ∃ v : WidthRaw E A B C→ℂ,
      Function.Surjective ((oldYPoly1302 (Sum.elim f g)).map (eval v)).mulVec ∧
      Function.Injective ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec ∧
      Function.Injective ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) g)).map (eval v)).mulVec := by
  classical
  let I : Option Bool→Type := fun k=>match k with
    | none=>B
    | some false=>Unit⊕P
    | some true=>Unit⊕H
  let J : Option Bool→Type := fun k=>match k with
    | none=>P⊕H
    | some _=>B
  let : ∀ k,Fintype (I k) := fun k=>match k with
    | none=>inferInstanceAs (Fintype B)
    | some false=>inferInstanceAs (Fintype (Unit⊕P))
    | some true=>inferInstanceAs (Fintype (Unit⊕H))
  let : ∀ k,Fintype (J k) := fun k=>match k with
    | none=>inferInstanceAs (Fintype (P⊕H))
    | some _=>inferInstanceAs (Fintype B)
  let M (k : Option Bool) : Matrix (I k) (J k) (MvPolynomial (WidthRaw E A B C) ℂ) := by
    cases k with
    | none => exact oldYPoly1302 (Sum.elim f g)
    | some k =>
      cases k
      · exact (oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f))ᵀ
      · exact (oldYPoly1302 (Sum.elim (fun _ : Unit=>e) g))ᵀ
  have hw (k : Option Bool) : ∃ v,Function.Surjective ((M k).map (eval v)).mulVec := by
    cases k with
    | none => exact old_Y_span_witness1302 (Sum.elim f g) hD (by simpa using hcD)
    | some k =>
      cases k
      · obtain ⟨v,hv⟩ := old_Y_independent_witness1302 (A:=A) (C:=C)
          (Sum.elim (fun _ : Unit=>e) f) hF (B:=B) (by simpa using hcF)
        exact ⟨v,hv⟩
      · obtain ⟨v,hv⟩ := old_Y_independent_witness1302 (A:=A) (C:=C)
          (Sum.elim (fun _ : Unit=>e) g) hG (B:=B) (by simpa using hcG)
        exact ⟨v,hv⟩
  obtain ⟨v,hv⟩:=common_surjective1140 M hw
  exact ⟨v,hv none,inj_of_transpose_surjective1302 _ (hv (some false)),
    inj_of_transpose_surjective1302 _ (hv (some true))⟩

#print axioms old_Y_span_witness1302
#print axioms old_Y_independent_witness1302
#print axioms inj_of_transpose_surjective1302
#print axioms old_Y_omega_rank_open1302
end RectangularH3.WidthStep
