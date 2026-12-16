import FortyEightExactCoordinates
import FortyEightRankClosed
import FortyEightBoundedBalance

/-! Closedness with the *actual* varying quotient, all prescribed radial
vectors, and the same balanced coefficients for all incidence generators.
No fixed limiting plane or chart is presupposed. -/
namespace RectangularH3.FortyEight
open Module
variable {a b d N ρ r : ℕ} {X : Type*} [TopologicalSpace X]

def BalancedIncidence (d ρ : ℕ) (budget : ℝ)
    (w : Fin r → Fin b → Fin a → ℂ) (x : Fin N → Fin a → ℂ) : Prop :=
  ∃ (S : Submodule ℂ (Fin b → Fin a → ℂ)) (A : Matrix (Fin N) (Fin ρ) ℂ),
    finrank ℂ S = d ∧ (∀ t, w t ∈ S) ∧ MaximalBases A ∧
    (∀ i j, Complex.normSq (A i j) ≤ 1) ∧ (finrank ℂ (incidence S x A) : ℝ) ≤ budget

def chartPoint (t : Fin d ↪ Fin b × Fin a)
    (Y : Fin b × Fin a → Fin d → ℂ) (C : Fin N → Fin ρ → ℂ) (budget : ℝ)
    (w : Fin r → Fin b → Fin a → ℂ) (x : Fin N → Fin a → ℂ) : Prop :=
  (∀ i j, Y (t i) j = (1 : Matrix (Fin d) (Fin d) ℂ) i j) ∧
  (∀ i k, tensorChart t Y (w i) k = 0) ∧
  (finrank ℂ (Submodule.span ℂ
    (Set.range (chartRow (tensorChart t Y) x (Matrix.of C)))) : ℝ) ≤ budget

def parameterBox (a b d N ρ : ℕ) :=
    {Y : Fin b × Fin a → Fin d → ℂ | ∀ i j, Complex.normSq (Y i j) ≤ 1} ×ˢ
    {C : Fin N → Fin ρ → ℂ | MaximalBases (Matrix.of C) ∧
        ∀ i j, Complex.normSq (C i j) ≤ 1}

theorem balanced_iff_chart (budget : ℝ)
    (w : Fin r → Fin b → Fin a → ℂ) (x : Fin N → Fin a → ℂ) :
    BalancedIncidence d ρ budget w x ↔
    ∃ t : Fin d ↪ Fin b × Fin a, ∃ z ∈ parameterBox a b d N ρ,
      chartPoint t z.1 z.2 budget w x := by
  constructor
  · rintro ⟨S,A,hd,hw,hm,hb,hi⟩
    obtain ⟨t,Y,ht,hu,rfl⟩ := tensor_plane_chart S hd
    refine ⟨t,(Y,A),⟨hu,hm,hb⟩,fun i j => congrFun (congrFun ht i) j,
      fun i k => congrFun (LinearMap.mem_ker.mp (hw i)) k,?_⟩
    rw [incidence_chart_rank] at hi
    exact hi
  · rintro ⟨t,⟨Y,C⟩,⟨_,hm,hb⟩,ht,hw,hi⟩
    refine ⟨LinearMap.ker (tensorChart t Y), Matrix.of C,
      tensor_chart_dimension t Y (funext fun i => funext (ht i)),
      fun i => LinearMap.mem_ker.mpr (funext (hw i)),hm,hb,?_⟩
    rw [incidence_chart_rank]
    exact hi

theorem continuous_tensor_chart (t : Fin d ↪ Fin b × Fin a)
    (Y : X → Fin b × Fin a → Fin d → ℂ) (v : X → Fin b → Fin a → ℂ)
    (hY : ∀ i j, Continuous fun u => Y u i j)
    (hv : ∀ i j, Continuous fun u => v u i j) (k : Fin b × Fin a) :
    Continuous fun u => tensorChart t (Y u) (v u) k := by
  change Continuous fun u => v u k.1 k.2 - ∑ j, Y u k j * v u (t j).1 (t j).2
  exact (hv _ _).sub (continuous_finsetSum _ fun j _ => (hY _ _).mul (hv _ _))

theorem chart_point_closed (t : Fin d ↪ Fin b × Fin a)
    (Y : X → Fin b × Fin a → Fin d → ℂ) (C : X → Fin N → Fin ρ → ℂ)
    (w : X → Fin r → Fin b → Fin a → ℂ) (x : X → Fin N → Fin a → ℂ)
    (hY : ∀ i j, Continuous fun u => Y u i j)
    (hC : ∀ i j, Continuous fun u => C u i j)
    (hw : ∀ i j k, Continuous fun u => w u i j k)
    (hx : ∀ i j, Continuous fun u => x u i j) (budget : ℝ) :
    IsClosed {u : X | chartPoint t (Y u) (C u) budget (w u) (x u)} := by
  unfold chartPoint
  rw [Set.ofPred_and, Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (hY _ _) continuous_const
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq
      (continuous_tensor_chart t Y (fun u => w u i) hY (hw i) k) continuous_const
  · apply rank_closed
    intro v k
    apply (hC v.2 k.1).mul
    apply continuous_tensor_chart t Y (fun u => Pi.single v.1 (x u v.2)) hY
    intro i j
    by_cases hi : i = v.1
    · subst i
      simp only [Pi.single_eq_same]
      exact hx _ _
    · simp only [Pi.single_eq_of_ne hi]
      exact continuous_const

theorem balanced_incidence_closed (d ρ : ℕ) (budget : ℝ)
    (w : X → Fin r → Fin b → Fin a → ℂ) (x : X → Fin N → Fin a → ℂ)
    (hw : ∀ i j k, Continuous fun u => w u i j k)
    (hx : ∀ i j, Continuous fun u => x u i j) :
    IsClosed {u : X | BalancedIncidence d ρ budget (w u) (x u)} := by
  simp only [balanced_iff_chart]
  rw [Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro t
  have hp : IsCompact (parameterBox a b d N ρ) := entry_box_compact.prod balanced_compact
  apply compact_exists_closed _ hp
  apply chart_point_closed
  · exact fun i j => (continuous_apply_apply i j).comp (continuous_fst.comp continuous_snd)
  · exact fun i j => (continuous_apply_apply i j).comp (continuous_snd.comp continuous_snd)
  · exact fun i j k => (hw i j k).comp continuous_fst
  · exact fun i j => (hx i j).comp continuous_fst

#print axioms balanced_iff_chart
#print axioms continuous_tensor_chart
#print axioms chart_point_closed
#print axioms balanced_incidence_closed
end RectangularH3.FortyEight
