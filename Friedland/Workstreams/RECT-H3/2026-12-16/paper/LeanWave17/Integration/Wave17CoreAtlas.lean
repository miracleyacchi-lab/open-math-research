import Wave16TwinRoutes
import AxisUniformGrid
import A4SlotEven
import MidMonoAllAB

namespace RectangularH3.SubmissionWave17
open SubmissionWave14 SubmissionWave15 SubmissionWave16

def UniformCovered (a b c : ℕ) : Prop :=
  ∃ d g h u k : ℕ, deficit a b c=L a b+d ∧ 2≤g ∧ 1≤h ∧ 1≤u ∧ d=g*h ∧
    k+1=g*u ∧ L a b=k*(d+1)+1 ∧ deficit a b c≤g*b

theorem uniform_grid {a b c : ℕ} (hs : Strict a b c) (hu : UniformCovered a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨d,g,h,u,k,hE,hg,hh,hp,hd,hk,hL,hn⟩ := hu
  exact AxisGraph.strict_uniform hs hE hg hh hp hd hk hL hn

def EvenTwinCovered (a b c : ℕ) : Prop :=
  a=4 ∧ c=b+4 ∧ 2∣b

theorem even_twin_grid {a b c : ℕ} (hs : Strict a b c) (h : EvenTwinCovered a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨rfl,rfl,hd⟩ := h
  exact OneSided.Twin.second_gap_even b hs.ordered₁ hd

abbrev NearOpen17 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    ¬ FractionCovered a b c → ¬ RationalCovered a b c → ¬ PivotCovered a b c →
    ¬ TwinCovered a b c → ¬ UniformCovered a b c → ¬ EvenTwinCovered a b c →
    GridSpan a b c (expected a b c)

abbrev LongOpen17 : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → ¬ Packet.Rotor.Frozen a b c →
    ¬ FractionCovered a b c → ¬ Packet.Triple.TotalKeys a b c →
    ¬ RationalCovered a b c → ¬ MidWave16.Covered a b c →
    ¬ PivotCovered a b c → ¬ MidWave16.Additional a b c →
    ¬ UniformCovered a b c → ¬ Packet.Mono.KeysAB a b c →
    GridSpan a b c (expected a b c)

structure CoreAtlasResidual : Prop where
  small : SmallShort
  above12 : SubmissionWave10.ShortSeedsAbove 12
  near : NearOpen17
  long : LongOpen17

theorem exact_iff_core_atlas : H3Exact ↔ CoreAtlasResidual := by
  constructor
  · intro h
    have H := exact_iff_twin_residual.mp h
    exact ⟨H.small,H.above12,
      fun a b c hs hr hL hU h4 hS hA hF hR hp ht _ _ =>
        H.near a b c hs hr hL hU h4 hS hA hF hR hp ht,
      fun a b c hs hr hL hS hA hf hF hT hR hM hp ht _ _ =>
        H.long a b c hs hr hL hS hA hf hF hT hR hM hp ht⟩
  · intro h
    apply exact_iff_twin_residual.mpr
    refine ⟨h.small,h.above12,?_,?_⟩
    · intro a b c hs hr hL hU h4 hS hA hF hR hp ht
      by_cases hu : UniformCovered a b c
      · exact uniform_grid hs hu
      by_cases he : EvenTwinCovered a b c
      · exact even_twin_grid hs he
      · exact h.near a b c hs hr hL hU h4 hS hA hF hR hp ht hu he
    · intro a b c hs hr hL hS hA hf hF hT hR hM hp ht
      by_cases hu : UniformCovered a b c
      · exact uniform_grid hs hu
      by_cases hM' : Packet.Mono.KeysAB a b c
      · exact Packet.Mono.grid_keysAB hs hM'
      · exact h.long a b c hs hr hL hS hA hf hF hT hR hM hp ht hu hM'

#print axioms uniform_grid
#print axioms even_twin_grid
#print axioms exact_iff_core_atlas
end RectangularH3.SubmissionWave17
