import CoreFanSameGramRationalWordArc605
import CoreFanFrozenSharedFlag607

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Polynomial RectangularH3.Projective.MotionLift
open RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ}

abbrev SharedFrozenSections613 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (x₀ : σ → ℂ) (x : ℂ → σ → ℂ) (e : Polynomial ℂ) (m : Mark293 a b c r) : Prop :=
        ∃ g : Polynomial ℂ, g.eval 0≠0 ∧ (∀ t, g.eval t≠0 → e.eval t≠0) ∧
        ∀ z : Fin a × Fin b → ℂ,
          dotProductEquiv ℂ (Fin a × Fin b) z∈(extendedContact308 inc word x₀).dualAnnihilator →
          (∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ), (atParam V 0).col ()=z ∧
            ∀ t, g.eval t≠0 →
              dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ())∈
                (extendedContact308 inc word (x t)).dualAnnihilator) ∧
          ∀ i, fixedPairMatrix364 m i *ᵥ z=0 →
            ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ), (atParam V 0).col ()=z ∧
              ∀ t, g.eval t≠0 →
                dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ())∈
                  (extendedContact308 inc word (x t)).dualAnnihilator ∧
                fixedPairMatrix364 m i *ᵥ ((atParam V t).col ())=0

abbrev FrozenFlagOpen613 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (x₀ : σ → ℂ) : Prop :=
      ∀ (x : ℂ → σ → ℂ) (p q : σ → Polynomial ℂ) (e : Polynomial ℂ)
        (m : Mark293 a b c r),
        x 0=x₀ → e.eval 0≠0 → (∀ j, (q j).eval 0≠0) →
        (∀ t, e.eval t≠0 → ∀ j, (q j).eval t*x t j=(p j).eval t) →
        (∀ t, e.eval t≠0 →
          (∀ i j, literalMarkPack294 m (i,.inl j)=(x t ∘ inc) (i,.inl j)) ∧
          (∀ i j, literalMarkPack294 m (i,.inr (.inl j))=(x t ∘ inc) (i,.inr (.inl j)))) →
        SharedFrozenSections613 inc word x₀ x e m

theorem frozen_flag_open_generic613 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ) :
    Generic (FrozenFlagOpen613 inc word) :=
  actual_frozen_shared_flag607 inc word

/-- A single polynomial border and support word come from the same
original fixed-pair motion, with a common scalar part in the first
coefficient. The raw Gram chart is recovered, not selected anew. -/
theorem same_gram_word_with_shared_sections613 {H I J : Type*}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J]
    (ρ : H ⊕ Fin c ≃ Fin r) (η : I ⊕ J ≃ Fiber293 a b c)
    (m : Mark293 a b c r) (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h : literalJac293 m *ᵥ (fun q => C q.1 q.2)=0)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hS : IsUnit ((literalThird343 ρ m).submatrix _root_.id Sum.inr).det)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hD : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 η)≠0)
    (hFlag : FrozenFlagOpen613 Sum.inl (fanRawWord307 (r:=r) η) (upperRawPoint447 η m C)) :
    let Z := literalThird343 ρ m
    let Γ := normalizedSeedGale341 Z
    let S := Z.submatrix _root_.id Sum.inr
    let D := fun i => Fin (finrank ℂ (seedPairSpace343 m (ρ i)))
    let B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ :=
      fun i j => (Module.finBasis ℂ (seedPairSpace343 m (ρ i)) j).val
    let f := fanRawWord307 (r:=r) η
    let x₀ := upperRawPoint447 η m C
    let A₀ := (extendedStack308 Sum.inl f).map (eval x₀)
    ∃ seed : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ,
      pairValues B seed=C*Z ∧
      ∀ g : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ,
      (∀ j, (fun p => (fixedPairGale B Γ*g) (j,p) ())∈Support131 B seed) →
      let W₀ := (pairValues B seed).submatrix _root_.id ρ.symm
      let v := (pairValues B g).submatrix _root_.id ρ.symm
      let V := (pairValues B g).submatrix _root_.id Sum.inr*S⁻¹
      let A₁ := frozenWordStack542 (literalPairMatrix362 m) V v
      ∃ (A : Matrix (Fin r × Row302 a b c) (Frame302 a b c r) ℂ[X])
        (W : Matrix (Fin a × Fin b) (Fin r) ℂ[X])
        (den guard : ℂ[X]) (x : ℂ → (Arm293 a b c r ⊕ J → ℂ)),
      ∃ p q : Arm293 a b c r ⊕ J → ℂ[X],
      guard.eval 0≠0 ∧ den.eval 0=1 ∧ x 0=x₀ ∧ (∀ j, (q j).eval 0≠0) ∧
      atParam A 0=A₀ ∧ atParam W 0=W₀ ∧
      pCoeff 1 A=den.coeff 1 • A₀+A₁ ∧ pCoeff 1 W=den.coeff 1 • W₀+v ∧
      SharedFrozenSections613 Sum.inl f x₀ x guard m ∧
      (∀ t, guard.eval t≠0 →
        let n := literalMarkOf294 (x t ∘ Sum.inl)
        let T := slices293 (fun p => eval (x t) (f p))
        eval (x t) (fanRawPolyDen307 η)≠0 ∧ den.eval t≠0 ∧
        (∀ i j, literalMarkPack294 m (i,.inl j) = (x t ∘ Sum.inl) (i,.inl j)) ∧
        (∀ i j, literalMarkPack294 m (i,.inr (.inl j)) = (x t ∘ Sum.inl) (i,.inr (.inl j))) ∧
        literalJac293 n *ᵥ (fun p => T p.1 p.2)=0 ∧
        atParam A t=(den.eval t) • (extendedStack308 Sum.inl f).map (eval (x t)) ∧
        atParam W t=(den.eval t) • (T*(Matrix.of n.z).transpose) ∧
        (∀ j, (q j).eval t*x t j=(p j).eval t)) := by
  dsimp only
  obtain ⟨seed,hs,hArc⟩ := same_gram_rational_word_arc605 ρ η m C h hMax hS hR hD
  refine ⟨seed,hs,fun g hg => ?_⟩
  obtain ⟨A,W,d,guard,x,p,q,hg0,hd,hx,hq,hA,hW,hdA,hdW,hPath⟩ := hArc g hg
  have hFlag' := hFlag x p q guard m hx hg0 hq (fun t ht => (hPath t ht).2.2.2.2.2.2.2)
    (fun t ht => ⟨(hPath t ht).2.2.1,(hPath t ht).2.2.2.1⟩)
  exact ⟨A,W,d,guard,x,p,q,hg0,hd,hx,hq,hA,hW,hdA,hdW,hFlag',hPath⟩

#print axioms same_gram_word_with_shared_sections613
end
end RectangularH3.FortyEight.SmallWide
