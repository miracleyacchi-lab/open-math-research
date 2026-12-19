import ProjectiveContactRanks110
import ProjectiveRecordCurve
/-! A physical Gale support arc can carry its actual contact flag on
the same regular parameters. Only the rank guards of the literal
bordered-kernel projection matrices are needed: selected tangent
domains and the ambient radial quotient stay fixed. -/
namespace RectangularH3.Projective
open Module LinearMap Polynomial
noncomputable section
set_option linter.unusedSectionVars false

variable {K U A V T H : Type*} [Field K] [Infinite K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T] [Fintype H]

def outerContactFlag (F : U →ₗ[K] A) (X : U →ₗ[K] V) :
    Submodule K (Module.Dual K V) :=
  ((LinearMap.ker F).map X).dualAnnihilator

def innerContactFlag (F : U →ₗ[K] A) (X : U →ₗ[K] V) (Y : T →ₗ[K] V) :
    Submodule K (Module.Dual K V) :=
  outerContactFlag F X ⊓ (LinearMap.range Y).dualAnnihilator

private theorem outer_rank_account (F : U →ₗ[K] A) (X : U →ₗ[K] V) :
    finrank K (outerContactFlag F X) + finrank K (LinearMap.range (F.prod X)) =
      finrank K V + finrank K (LinearMap.range F) := by
  have h1 := rank_projected_kernel F X
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq ((LinearMap.ker F).map X)
  change finrank K ((LinearMap.ker F).map X) + finrank K (outerContactFlag F X) = _ at h2
  omega

def markedFlagStack (F : U →ₗ[K] A) (X : U →ₗ[K] V) (Y : T →ₗ[K] V) :
    U × T →ₗ[K] A × V :=
  (F.comp (LinearMap.fst K U T)).prod (X.coprod Y)

private theorem inner_rank_account (F : U →ₗ[K] A) (X : U →ₗ[K] V) (Y : T →ₗ[K] V) :
    finrank K (innerContactFlag F X Y) + finrank K (LinearMap.range (markedFlagStack F X Y)) =
      finrank K V + finrank K (LinearMap.range F) := by
  have h := outer_rank_account (F.comp (LinearMap.fst K U T)) (X.coprod Y)
  have hf : LinearMap.range (F.comp (LinearMap.fst K U T)) = LinearMap.range F := by
    have htop : LinearMap.range (LinearMap.fst K U T) = ⊤ :=
      LinearMap.range_eq_top.mpr (fun u => ⟨(u,0),rfl⟩)
    rw [LinearMap.range_comp,htop,Submodule.map_top]
  rw [hf] at h
  unfold innerContactFlag outerContactFlag markedFlagStack
  rw [coflag_as_annihilator]
  exact h

/-- A regular-arc guard certifies a rank over the actual open, without
claiming that the rank holds on excluded points. -/
def ArcRankOpen (r : K → ℕ) : Prop :=
  ∃ q : K[X], q.eval 0 ≠ 0 ∧ ∀ t, q.eval t ≠ 0 → r t = r 0

/-- The flags are computed, not chosen independently, on the same arc
of actual support words. Only three kinds of ordinary rank guards
are used. There is no separate guard for the padded constraint matrix. -/
theorem same_arc_actual_flag_open (F : K → U →ₗ[K] A) (X : U →ₗ[K] V)
    (Y : H → T →ₗ[K] V) (P : K → Submodule K (Module.Dual K V))
    (d : K[X]) (hd : d.eval 0 ≠ 0)
    (hP : ∀ t, d.eval t ≠ 0 → P t ≤ outerContactFlag (F t) X)
    (hF : ArcRankOpen fun t => finrank K (LinearMap.range (F t)))
    (hX : ArcRankOpen fun t => finrank K (LinearMap.range ((F t).prod X)))
    (hY : ∀ h, ArcRankOpen fun t => finrank K (LinearMap.range (markedFlagStack (F t) X (Y h)))) :
    ∃ q : K[X], q.eval 0 ≠ 0 ∧ ∀ t, q.eval t ≠ 0 →
      d.eval t ≠ 0 ∧ P t ≤ outerContactFlag (F t) X ∧
      finrank K (outerContactFlag (F t) X) = finrank K (outerContactFlag (F 0) X) ∧
      ∀ h, innerContactFlag (F t) X (Y h) ≤ outerContactFlag (F t) X ∧
        finrank K (innerContactFlag (F t) X (Y h)) =
          finrank K (innerContactFlag (F 0) X (Y h)) := by
  classical
  obtain ⟨qF,hqF,hrF⟩ := hF
  obtain ⟨qX,hqX,hrX⟩ := hX
  choose qY hqY hrY using hY
  dsimp only at hrF hrX hrY
  let q := fun t : K => d.eval t * (qF.eval t * (qX.eval t * ∏ h, (qY h).eval t))
  have hv (t : K) : (d*(qF*(qX*∏ h,qY h))).eval t = q t := by
    simp only [Polynomial.eval_mul,show (∏ h, qY h : K[X]).eval t =
      ∏ h, (qY h).eval t by exact map_prod (evalRingHom t) ..,q]
  refine ⟨d*(qF*(qX*∏ h,qY h)),?_,fun t ht => ?_⟩
  · rw [hv]
    exact mul_ne_zero hd (mul_ne_zero hqF (mul_ne_zero hqX
      (Finset.prod_ne_zero_iff.mpr (fun h _ => hqY h))))
  rw [hv] at ht
  change d.eval t * (qF.eval t * (qX.eval t * ∏ h, (qY h).eval t)) ≠ 0 at ht
  simp only [mul_ne_zero_iff] at ht
  obtain ⟨htd,htF,htX,htY⟩ := ht
  refine ⟨htd,hP t htd,?_,fun h => ⟨inf_le_left,?_⟩⟩
  · have h0 := outer_rank_account (F 0) X
    have ht := outer_rank_account (F t) X
    rw [hrF t htF,hrX t htX] at ht
    omega
  · have h0 := inner_rank_account (F 0) X (Y h)
    have ht := inner_rank_account (F t) X (Y h)
    have hy := (Finset.prod_ne_zero_iff.mp htY) h (Finset.mem_univ h)
    rw [hrF t htF,hrY h t hy] at ht
    omega

/-- All entries in the incidence flag have the prescribed dimensions
and come from that state's actual contact kernel and pair tangents. -/
def actualFlagShape (X : U →ₗ[K] V) (Y : H → T →ₗ[K] V)
    (s : ℕ) (k : H → ℕ) (F : U →ₗ[K] A) (P : Submodule K (Module.Dual K V)) : Prop :=
  P ≤ outerContactFlag F X ∧ finrank K (outerContactFlag F X) = s ∧
  ∀ h, finrank K (innerContactFlag F X (Y h)) = k h

/-- Upgrade density of the selected support coordinates to density
with the actual contact flag on the very same fixed pair fibre.
The hypothesis 'real' is witnessed on the same physical support arc
as its rank guards. There is no invocation of separate record/flag
dominance, and no assertion that generic base coverage is automatic. -/
theorem same_arc_actual_fibre_separates {I : Type*} [Fintype I]
    (X : U →ₗ[K] V) (Y : H → T →ₗ[K] V) (s : ℕ) (k : H → ℕ)
    (real : (U →ₗ[K] A) → Submodule K (Module.Dual K V) → (I → K) → Prop)
    (b : I → K)
    (arcs : ∀ v : I → K, ∃ (N : I → K[X]) (d g : K[X])
      (F : K → U →ₗ[K] A) (P : K → Submodule K (Module.Dual K V)),
      d.eval 0 ≠ 0 ∧ g.eval 0 ≠ 0 ∧
      (∀ i, (N i).eval 0 = d.eval 0 * b i) ∧
      (∀ i, (N i).coeff 1 = d.coeff 1 * b i + d.eval 0 * v i) ∧
      (∀ t, g.eval t ≠ 0 → P t ≤ outerContactFlag (F t) X) ∧
      finrank K (outerContactFlag (F 0) X) = s ∧
      (∀ h, finrank K (innerContactFlag (F 0) X (Y h)) = k h) ∧
      (ArcRankOpen fun t => finrank K (LinearMap.range (F t))) ∧
      (ArcRankOpen fun t => finrank K (LinearMap.range ((F t).prod X))) ∧
      (∀ h, ArcRankOpen fun t => finrank K (LinearMap.range (markedFlagStack (F t) X (Y h)))) ∧
      ∀ t, d.eval t ≠ 0 → g.eval t ≠ 0 →
        real (F t) (P t) (fun i => (N i).eval t / d.eval t))
    (p : MvPolynomial I K) (hp : p ≠ 0) :
    ∃ (x : I → K) (F : U →ₗ[K] A) (P : Submodule K (Module.Dual K V)),
      real F P x ∧ actualFlagShape X Y s k F P ∧ MvPolynomial.eval x p ≠ 0 := by
  classical
  let S : Set (I → K) := {x | ∃ F P, real F P x ∧ actualFlagShape X Y s k F P}
  have hS (v : I → K) :
      ∃ (N : I → K[X]) (d q : K[X]), d.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 ∧
        (∀ i, (N i).eval 0 = d.eval 0 * b i) ∧
        (∀ i, (N i).coeff 1 = d.coeff 1 * b i + d.eval 0 * v i) ∧
        ∀ t, d.eval t ≠ 0 → q.eval t ≠ 0 → (fun i => (N i).eval t / d.eval t) ∈ S := by
    obtain ⟨N,d,g,F,P,hd,hg,h0,h1,hP,hZo,hZi,hF,hX,hY,hR⟩ := arcs v
    obtain ⟨q,hq,ht⟩ := same_arc_actual_flag_open F X Y P g hg hP hF hX hY
    refine ⟨N,d,q,hd,hq,h0,h1,fun t hdt hqt => ?_⟩
    obtain ⟨hgt,hPt,hZ,hZs⟩ := ht t hqt
    exact ⟨F t,P t,hR t hdt hgt,hPt,hZ.trans hZo,fun h => (hZs h).2.trans (hZi h)⟩
  obtain ⟨y,⟨F,P,hR,hshape⟩,he⟩ := regular_fraction_separates hS p hp
  exact ⟨y,F,P,hR,hshape,he⟩

/-- A finite list of physical flag charts covering a dense *fixed
fibre* contains a dense chart. This is the existential chart choice
of the hF premise in the finite-fibre counting theorem. -/
theorem actual_fibre_some_chart {I C₀ : Type*} [Fintype C₀]
    (S : Set (I → K)) (charts : C₀ → Set (I → K))
    (hS : ∀ p : MvPolynomial I K, p ≠ 0 → ∃ x ∈ S, MvPolynomial.eval x p ≠ 0)
    (hchart : ∀ x ∈ S, ∃ i, x ∈ charts i) :
    ∃ i, ∀ p : MvPolynomial I K, p ≠ 0 → ∃ x ∈ charts i, MvPolynomial.eval x p ≠ 0 := by
  classical
  by_contra! h
  choose p hp hz using h
  obtain ⟨x,hx,hprod⟩ := hS (∏ i,p i) (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i))
  obtain ⟨i,hi⟩ := hchart x hx
  rw [map_prod] at hprod
  exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (hz i x hi))

#print axioms same_arc_actual_fibre_separates
#print axioms actual_fibre_some_chart
#print axioms same_arc_actual_flag_open
end
end RectangularH3.Projective
