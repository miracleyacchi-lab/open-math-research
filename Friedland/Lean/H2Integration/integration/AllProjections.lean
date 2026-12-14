import DonorProjection
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments CanonicalMatrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {s : I → ℕ} {l : K → ℕ} {t : ℕ}

abbrev Gives (l : K → ℕ) (s : I → ℕ) (t : ℕ) :=
  {p : K × I // l p.1=t ∧ s p.2=t+1}
abbrev Gets (l : K → ℕ) (s : I → ℕ) :=
  Σ b : K, Σ j : I, Fin (l b-s j)

def degree (r : Gets l s) := s r.2.1 + r.2.2.val

def projectAll (l : K → ℕ) (s : I → ℕ) :
    (Input l × Output s → ℂ) →ₗ[ℂ] (Gets l s → ℂ) :=
  LinearMap.pi fun r => (readDiag (l r.1) (s r.2.1) (degree r)).comp (outBlock l s r.1 r.2.1)

theorem killAll (l : K → ℕ) (s : I → ℕ) :
    (projectAll l s).comp (pathBase l s).mulVecLin=0 := by
  apply LinearMap.ext
  intro x
  funext r
  exact LinearMap.congr_fun (projection_kills l s r.1 r.2.1 (degree r)
    (Nat.le_add_right _ _) (by unfold degree;have hh := r.2.2.isLt;omega)) x

def fromOne (p : Gives l s t) : ℂ →ₗ[ℂ] ker (pathBase l s).mulVecLin where
  toFun x := ⟨emitDonor p.property.1 p.property.2 x,emit_ker _ _ _⟩
  map_add' x y := by
    apply Subtype.ext
    change emitDonor _ _ (x+y) = emitDonor _ _ x + emitDonor _ _ y
    simp [emitDonor,map_add,Pi.single_add,Finset.sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    change emitDonor _ _ (c • x) = c • emitDonor _ _ x
    unfold emitDonor
    rw [Finset.smul_sum,map_smul]
    apply Finset.sum_congr rfl
    intro u _
    exact Pi.single_smul' _ c _

def feedAll (l : K → ℕ) (s : I → ℕ) (t : ℕ) :
    (Gives l s t → ℂ) →ₗ[ℂ] ker (pathBase l s).mulVecLin :=
  ∑ p : Gives l s t,(fromOne p).comp (LinearMap.proj p)

def antiTable (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) :
    Matrix (Gets l s) (Gives l s t) ℂ :=
  fun r p => anti (degree r) (C p.val.1 r.1) (V p.val.2 r.2.1)

theorem table_eq (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) (hv : ∀ i j u,s j<u → V i j u=0) :
    (antiTable l s t C V).mulVecLin =
      (((projectAll l s).comp (changeMatrix l s t C V).mulVecLin).comp
        (ker (pathBase l s).mulVecLin).subtype).comp (feedAll l s t) := by
  apply LinearMap.ext
  intro x
  funext r
  simp only [LinearMap.comp_apply,feedAll,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  change (∑ p : Gives l s t, antiTable l s t C V r p * x p) = _
  apply Finset.sum_congr rfl
  intro p _
  exact (actual_anti p.property.1 p.property.2 (x p) C V r.1 r.2.1 (degree r)
    (by unfold degree; have hh := r.2.2.isLt;omega) (hv _ _)).symm

theorem base_deficit (l : K → ℕ) (s : I → ℕ) :
    finrank ℂ (Input l × Output s → ℂ) -
      finrank ℂ (range (pathBase l s).mulVecLin)=∑ a : K,∑ i : I, (l a-s i) := by
  have hd : Fintype.card (Input l × Output s) + (∑ a : K,∑ i : I, (s i-l a)) =
      Fintype.card (Output l × Input s) + (∑ a : K,∑ i : I, (l a-s i)) := by
    simp only [Fintype.card_prod,Input,Output,Fintype.card_sigma,Fintype.card_fin,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun i a => l a * (s i+1)),
      Finset.sum_comm (f:=fun i a => (l a+1) * s i)]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  have hr := finrank_range_add_finrank_ker (pathBase l s).mulVecLin
  rw [base_nullity,Module.finrank_pi] at hr
  rw [Module.finrank_pi]
  omega

theorem paths_of_table (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) (hv : ∀ i j u,s j<u → V i j u=0)
    (hr : (antiTable l s t C V).rank =
      min (∑ a : K,∑ i : I, (s i-l a)) (∑ a : K,∑ i : I, (l a-s i)))
    (bad : Set ℂ) (hb : bad.Finite) :
    ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧
      (pathBase l s + θ • changeMatrix l s t C V).rank =
       min (Fintype.card (Output l × Input s)) (Fintype.card (Input l × Output s)) := by
  obtain ⟨θ,hθ,ht,hh⟩ := projected_transfer (pathBase l s).mulVecLin
    (changeMatrix l s t C V).mulVecLin (projectAll l s) (killAll l s)
    (antiTable l s t C V).mulVecLin (feedAll l s t) LinearMap.id (table_eq l s t C V hv)
    (by rw [base_nullity,base_deficit];exact hr) bad hb
  refine ⟨θ,hθ,ht,?_⟩
  have sm : (θ • changeMatrix l s t C V).mulVecLin=θ • (changeMatrix l s t C V).mulVecLin := by
    apply LinearMap.ext
    intro x
    exact Matrix.smul_mulVec θ _ x
  rw [Matrix.rank,Matrix.mulVecLin_add,sm]
  simpa only [Module.finrank_pi] using hh
#print axioms table_eq
#print axioms paths_of_table
end
end ResearchVerification.Friedland.RectH2.Chain
