import ResearchVerification.Friedland.RectH2.PartialTangent
import ResearchVerification.Friedland.CommonBorderGlue

/-! Paper §6: split only the third axis and partition the owners.
Both local full-row minors are pulled back to the SAME unrestricted
first/second factor space. Reuse the existing exact nonzero-polynomial
specialization lemma. No compatibility premise on separate witnesses. -/
namespace ResearchVerification.Friedland.RectH2.SupportedGluing

open scoped BigOperators
open MvPolynomial PartialTangent

variable {I J C D R S : Type}

section Common
variable [Fintype I] [Fintype J] [Fintype C] [Fintype D] [Fintype R] [Fintype S]

/-- Common actual X,Y and separate third-axis coordinates at a single
specialization of the shared polynomial parameter space. -/
theorem common_factors
    (hl : Spans (I:=I) (J:=J) (K:=C) (leftOwner (R:=R) (S:=S)))
    (hr : Spans (I:=I) (J:=J) (K:=D) (rightOwner (R:=R) (S:=S))) :
    ∃ x : (R ⊕ S) → I → ℂ, ∃ y : (R ⊕ S) → J → ℂ,
      ∃ z₁ : (R ⊕ S) → C → ℂ, ∃ z₂ : (R ⊕ S) → D → ℂ,
        At leftOwner x y z₁ ∧ At rightOwner x y z₂ := by
  classical
  let P := Col I J (C ⊕ D) (R ⊕ S)
  let xp (t : R ⊕ S) (i : I) : MvPolynomial P ℂ := X (t,.inl i)
  let yp (t : R ⊕ S) (j : J) : MvPolynomial P ℂ := X (t,.inr (.inl j))
  let zp₁ (t : R ⊕ S) (k : C) : MvPolynomial P ℂ :=
    X (t,.inr (.inr (.inl k)))
  let zp₂ (t : R ⊕ S) (k : D) : MvPolynomial P ℂ :=
    X (t,.inr (.inr (.inr k)))
  let M₁ := matrix leftOwner xp yp zp₁
  let M₂ := matrix rightOwner xp yp zp₂
  have h₁ : ∃ p : P → ℂ, Function.Surjective (M₁.map (eval p)).mulVec := by
    obtain ⟨x,y,z,h⟩ := hl
    let p : P → ℂ := pack x y (fun t => Sum.elim (z t) (fun _ => 0))
    have hx : (fun t i => eval p (xp t i))=x := by
      funext t i
      simp [xp,p,pack]
    have hy : (fun t j => eval p (yp t j))=y := by
      funext t j
      simp [yp,p,pack]
    have hz : (fun t k => eval p (zp₁ t k))=z := by
      funext t k
      simp [zp₁,p,pack]
    refine ⟨p,?_⟩
    change Function.Surjective ((matrix leftOwner xp yp zp₁).map (eval p)).mulVec
    rw [eval_matrix,hx,hy,hz]
    exact (at_iff_surjective leftOwner x y z).mp h
  have h₂ : ∃ p : P → ℂ, Function.Surjective (M₂.map (eval p)).mulVec := by
    obtain ⟨x,y,z,h⟩ := hr
    let p : P → ℂ := pack x y (fun t => Sum.elim (fun _ => 0) (z t))
    have hx : (fun t i => eval p (xp t i))=x := by
      funext t i
      simp [xp,p,pack]
    have hy : (fun t j => eval p (yp t j))=y := by
      funext t j
      simp [yp,p,pack]
    have hz : (fun t k => eval p (zp₂ t k))=z := by
      funext t k
      simp [zp₂,p,pack]
    refine ⟨p,?_⟩
    change Function.Surjective ((matrix rightOwner xp yp zp₂).map (eval p)).mulVec
    rw [eval_matrix,hx,hy,hz]
    exact (at_iff_surjective rightOwner x y z).mp h
  obtain ⟨p,hleft,hright⟩ := CommonBorderGlue.common_specialization M₁ M₂ h₁ h₂
  change Function.Surjective ((matrix leftOwner xp yp zp₁).map (eval p)).mulVec at hleft
  change Function.Surjective ((matrix rightOwner xp yp zp₂).map (eval p)).mulVec at hright
  rw [eval_matrix] at hleft hright
  exact ⟨fun t i => eval p (xp t i),fun t j => eval p (yp t j),
    fun t k => eval p (zp₁ t k),fun t k => eval p (zp₂ t k),
    (at_iff_surjective _ _ _ _).mpr hleft,(at_iff_surjective _ _ _ _).mpr hright⟩

end Common

section Linear
variable [Fintype R] [Fintype S]

/-- Given common X,Y, the supported third factor has exactly one owner
block per point. Every other point contributes only a third arm to
that block. Assemble the actual original three-arm coefficients. -/
theorem glue_at (x : (R ⊕ S) → I → ℂ) (y : (R ⊕ S) → J → ℂ)
    (z₁ : (R ⊕ S) → C → ℂ) (z₂ : (R ⊕ S) → D → ℂ)
    (hl : At leftOwner x y z₁) (hr : At rightOwner x y z₂) :
    ActualSpan I J (C ⊕ D) (R ⊕ S) := by
  let z (t : R ⊕ S) (k : C ⊕ D) : ℂ :=
    match t,k with
    | .inl s,.inl l => z₁ (.inl s) l
    | .inr s,.inr l => z₂ (.inr s) l
    | _,_ => 0
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨u₁,v₁,w₁,h₁⟩ := hl (fun i j k => T i j (.inl k))
  obtain ⟨u₂,v₂,w₂,h₂⟩ := hr (fun i j k => T i j (.inr k))
  let u : (R ⊕ S) → I → ℂ := Sum.elim (fun t => u₁ (.inl t)) (fun t => u₂ (.inr t))
  let v : (R ⊕ S) → J → ℂ := Sum.elim (fun t => v₁ (.inl t)) (fun t => v₂ (.inr t))
  let w (t : R ⊕ S) : C ⊕ D → ℂ := Sum.elim (w₁ t) (w₂ t)
  refine ⟨u,v,w,?_⟩
  intro i j k
  rcases k with k | k
  · simpa [Fintype.sum_sum_type,leftOwner,u,v,w,z] using h₁ i j k
  · simpa [Fintype.sum_sum_type,rightOwner,u,v,w,z] using h₂ i j k

end Linear

theorem two_blocks {b T₁ T₂ p₁ p₂ : ℕ}
    (hl : Witness b T₁ (p₁+p₂) p₁)
    (hr : Witness b T₂ (p₁+p₂) p₂) :
    ComplexWitness b (T₁+T₂) (p₁+p₂) := by
  have hsub₁ : p₁+p₂-p₁=p₂ := by omega
  have hsub₂ : p₁+p₂-p₂=p₁ := by omega
  unfold Witness at hl hr
  rw [hsub₁] at hl
  rw [hsub₂] at hr
  have hright := reindex_labels (Equiv.sumComm (Fin p₁) (Fin p₂))
    (leftOwner (R:=Fin p₂) (S:=Fin p₁)) hr
  have he : (leftOwner (R:=Fin p₂) (S:=Fin p₁)) ∘
      Equiv.sumComm (Fin p₁) (Fin p₂)=rightOwner := by
    funext t
    rcases t with t | t <;> rfl
  rw [he] at hright
  obtain ⟨x,y,z₁,z₂,h₁,h₂⟩ := common_factors hl hright
  obtain ⟨X,Y,Z,h⟩ := glue_at x y z₁ z₂ h₁ h₂
  let eR : Fin (p₁+p₂) ≃ Fin p₁ ⊕ Fin p₂ := finSumFinEquiv.symm
  let eK : Fin (T₁+T₂) ≃ Fin T₁ ⊕ Fin T₂ := finSumFinEquiv.symm
  refine ⟨X ∘ eR,Y ∘ eR,fun t k => Z (eR t) (eK k),?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩ := h (fun i j k => T i j (eK.symm k))
  refine ⟨u ∘ eR,v ∘ eR,fun t k => w (eR t) (eK k),?_⟩
  intro i j k
  have H := ht i j (eK k)
  simp only [Equiv.symm_apply_apply] at H
  exact H.trans (eR.sum_comp (fun t => u t i*(Y t j*Z t (eK k))+
    X t i*(v t j*Z t (eK k))+X t i*(Y t j*w t (eK k)))).symm

#print axioms common_factors
#print axioms glue_at
#print axioms two_blocks
end ResearchVerification.Friedland.RectH2.SupportedGluing
