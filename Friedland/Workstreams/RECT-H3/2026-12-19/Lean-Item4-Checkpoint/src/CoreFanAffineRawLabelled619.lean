import CoreFanAffineOwnedSections580
import CoreFanFlagSymmetry460

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter RectangularH3.Contact
open RectangularH3.Projective.MotionLift
open scoped Topology
noncomputable section

abbrev AffineOwnedOpen619 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ) : Prop :=
  ∀ (v : σ → ℂ) (z : Fin a × Fin b → ℂ),
      dotProductEquiv ℂ (Fin a × Fin b) z∈(extendedContact308 inc word x).dualAnnihilator →
      ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
        (atParam V 0).col ()=z ∧
        (∀ᶠ t in 𝓝 (0:ℂ), dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ())∈
          (extendedContact308 inc word (x+t • v)).dualAnnihilator) ∧
        (∀ i : Fin r, fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) i *ᵥ z=0 →
          ∃ W : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
            (atParam W 0).col ()=z ∧
            ∀ᶠ t in 𝓝 (0:ℂ),
              dotProductEquiv ℂ (Fin a × Fin b) ((atParam W t).col ())∈
                (extendedContact308 inc word (x+t • v)).dualAnnihilator ∧
              fixedPairMatrix364 (literalMarkOf294 ((x+t • v) ∘ inc)) i *ᵥ
                ((atParam W t).col ())=0)

theorem affine_owned_open619 {a b c r : ℕ} {σ : Type*} [Fintype σ]
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ) :
    Generic (AffineOwnedOpen619 inc word) := actual_affine_owned_sections580 inc word

def ownerLabelSet619 {r : ℕ} (i : Option (Fin r)) : Finset (Fin r) :=
  i.elim ∅ (fun j => {j})

theorem owned_coeff_mem619 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (i : Option (Fin r)) (z : Fin a × Fin b → ℂ) :
    z∈actualCoefficient460 inc word x (ownerLabelSet619 i) ↔
      dotProductEquiv ℂ (Fin a × Fin b) z∈(extendedContact308 inc word x).dualAnnihilator ∧
      ∀ j, i=some j → fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) j *ᵥ z=0 := by
  classical
  simp only [actualCoefficient460,Submodule.mem_inf,Submodule.mem_comap,Submodule.mem_iInf,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    intro l hl
    subst i
    exact mem_ker.mp (h' ⟨l,Finset.mem_singleton_self l⟩)
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    rintro ⟨l,hl⟩
    cases i with
    | none => exact (Finset.notMem_empty _ hl).elim
    | some j =>
      have he : l=j := Finset.mem_singleton.mp hl
      exact mem_ker.mpr (h' l (congrArg some he.symm))

/-- Choose an actual outer or inner polynomial section on a stated
affine line of the raw Gram chart, retaining the complete coefficient
membership predicate at that same moving point. -/
theorem affine_owned_raw_polynomial619 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (Y : ℂ → σ → ℂ) (v : σ → ℂ) (hY : ∀ t, Y t=Y 0+t • v)
    (hOpen : AffineOwnedOpen619 inc word (Y 0))
    (i : Option (Fin r)) (z : Fin a × Fin b → ℂ)
    (hInit : z∈actualCoefficient460 inc word (Y 0) (ownerLabelSet619 i)) :
    ∃ W : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
      (atParam W 0).col ()=z ∧ ∀ᶠ t in 𝓝 (0:ℂ),
        (atParam W t).col ()∈actualCoefficient460 inc word (Y t) (ownerLabelSet619 i) := by
  have h0 := (owned_coeff_mem619 inc word (Y 0) i z).mp hInit
  obtain ⟨V,hV,hOuter,hInner⟩ := hOpen v z h0.1
  cases i with
  | none =>
    refine ⟨V,hV,?_⟩
    filter_upwards [hOuter] with t ht
    exact (owned_coeff_mem619 _ _ _ _ _).mpr ⟨by rwa [hY],by simp⟩
  | some j =>
    obtain ⟨W,hW,hW'⟩ := hInner j (h0.2 j rfl)
    refine ⟨W,hW,?_⟩
    filter_upwards [hW'] with t ⟨ht,hk⟩
    refine (owned_coeff_mem619 _ _ _ _ _).mpr ⟨by rwa [hY],fun l hl => ?_⟩
    have he := Option.some.inj hl
    subst l
    rwa [hY]

#print axioms affine_owned_raw_polynomial619
end
end RectangularH3.FortyEight.SmallWide
