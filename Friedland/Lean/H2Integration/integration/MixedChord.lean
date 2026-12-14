import DonorLift

section
/- JointChord.lean -/

namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix Module WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart AlignedSingleProduct PoleCompression
open scoped BigOperators
noncomputable section
variable {A G B D I N : Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D] [Fintype I]
def readMix (r : Nodes A G → ℂ) (k : I → Nodes A G → ℂ) (α : Nodes A G → A ⊕ G → ℂ)
    (V : Matrix (Nodes A G) (Nodes A G) ℂ) (F : Reader A G) :
    I → Matrix G (Input (lengths (B:=A) (L:=G))) ℂ :=
  fun i => ((F*V)*diagonal (k i)*columns lengths 1 r α).submatrix lowRow id
set_option maxHeartbeats 1600000 in
theorem repair_mix (r : Nodes A G → ℂ) (lam : I → ℂ) (k : I → Nodes A G → ℂ)
    (α : Nodes A G → A ⊕ G → ℂ) (V : Matrix (Nodes A G) (Nodes A G) ℂ)
    (F H : Reader A G) (t : ℂ) (p : Param (paths B D) → ℂ) :
    let J := fun R => jointRepair (paths A G) (paths B D) (readMix r k α V R) lam p
    J ((1-t) • F+t • H)=(1-t) • J F+t • J H := by
  have h (i) : readMix r k α V ((1-t) • F+t • H) i=
      (1-t) • readMix r k α V F i+t • readMix r k α V H i := by
    unfold readMix
    simp only [Matrix.add_mul,Matrix.smul_mul]
    rfl
  dsimp only
  unfold jointRepair
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h]
  apply LinearMap.ext
  intro X
  funext q
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    actualPoleRepair,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_mul,Matrix.smul_mul,
    Matrix.add_apply,Matrix.smul_apply]

set_option maxHeartbeats 2000000 in
theorem mix_chord (r : Nodes A G → ℂ) (lam : I → ℂ) (k : I → Nodes A G → ℂ)
    (α : Nodes A G → A ⊕ G → ℂ) (V : Matrix (Nodes A G) (Nodes A G) ℂ)
    (p : Param (paths B D) → ℂ)
    (T : Residual (paths A G) (paths B D) →ₗ[ℂ] (N → ℂ))
    (h₀ : (FiniteDeformation.stack (pickRows (B:=A) (L:=G)*V)
      (pickRows (B:=A) (L:=G)*V*diagonal r)).rank=2*Fintype.card (Out A G))
    (H : Reader A G) (hh : Fixed H)
    (hinj : ∀ X,jointRepair (paths A G) (paths B D) (readMix r k α V H) lam p X=0 →
        T X=0 → X=0) :
    ∃ F : Reader A G, Fixed F ∧
      (FiniteDeformation.stack (F*V) (F*V*diagonal r)).rank=2*Fintype.card (Out A G) ∧
      ∀ X,jointRepair (paths A G) (paths B D) (readMix r k α V F) lam p X=0 →
        T X=0 → X=0 := by
  classical
  let F : Reader A G := pickRows
  let K := LinearMap.ker T
  let J := fun R => jointRepair (paths A G) (paths B D) (readMix r k α V R) lam p
  let S := fun R : Reader A G => FiniteDeformation.stack (R*V) (R*V*diagonal r)
  let restricted : Reader A G → (↥K →ₗ[ℂ] (G × Input (paths B D) → ℂ)) :=
    fun U => (J U).comp K.subtype
  have hj : Function.Injective (restricted H) := by
    intro X Y hxy
    apply sub_eq_zero.mp
    have ez : restricted H (X-Y)=0 := (map_sub (restricted H) X Y).trans (sub_eq_zero.mpr hxy)
    exact Subtype.ext (hinj (X-Y).val ez (LinearMap.mem_ker.mp (X-Y).property))
  obtain ⟨t,ht,hu⟩ := CrossOpen.compatible (E:=↥K) (N:=G × Input (paths B D)) (S F) (S H) (restricted F)
    (restricted H) hj
  let R := (1-t) • F+t • H
  refine ⟨R,fixed_chord F H pick_fixed hh t,?_,?_⟩
  · have e : S R=(1-t) • S F+t • S H := by
      unfold R S
      simp only [Matrix.add_mul,Matrix.smul_mul]
      ext i j
      cases i <;> rfl
    change (S R).rank=_
    refine le_antisymm ((Matrix.rank_le_card_height _).trans ?_) ?_
    · rw [Fintype.card_sum,two_mul]
    · rw [e,← h₀];exact ht
  · intro X hx hX
    have eq : restricted R = (1-t) • restricted F+t • restricted H := by
      unfold restricted
      have er : J R=(1-t) • J F+t • J H := repair_mix r lam k α V F H t p
      rw [er,LinearMap.add_comp,LinearMap.smul_comp,
        LinearMap.smul_comp]
    rw [← eq] at hu
    let Y : K := ⟨X,LinearMap.mem_ker.mpr hX⟩
    have hy : Y=0 := hu (show restricted R Y=restricted R 0 from hx.trans (map_zero _).symm)
    exact congrArg Subtype.val hy
#print axioms mix_chord
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart

end
