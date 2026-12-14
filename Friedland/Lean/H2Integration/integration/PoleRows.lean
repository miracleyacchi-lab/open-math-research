import MomentShift

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments ActualSupportRank RationalPoleProjection
  PolynomialRightChart RegularRightChart ProjectedOwners OrderedPathWitness
  ActualPathBlocks ActualGenericCompletion
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800

variable {d a g : ℕ}
local notation "S" => OrderedPathWitness.balanced d a g

def CrossLaw (L:Matrix (Output S) (Input S) ℂ) (w:ℂ) :=
  ∀ (o : Fin g) (i : Fin a) (b j : Fin (d+1)),
    L (shortOut d o b) (longIn d i j) =
      w^(3*j.val) * L (shortOut d o b) (longIn d i 0)

theorem separated (o : Fin g) (i : Fin a) (b j : Fin (d+1)) :
    shortOut (b:=a) d o b ≠ high S (longIn d i j) := by
  intro h
  have := congrArg Sigma.fst h
  exact Sum.inr_ne_inl this

theorem prescribed_left
    (x:Index S 1→ℂ) (α:Index S 1→(Fin a ⊕ Fin g)→ℂ)
    (V:Matrix (Index S 1) (Index S 1) ℂ) (F:Reader S)
    (hn:∀ n,x n≠0) (hv:V*evaluation S 1 x α=1) (hf:Fixed S F)
    (w v:ℂ) (k:Index S 1→ℂ) (hk:∀ n,k n*(x n-w)=v) :
    CrossLaw ((F*V)*diagonal k*columns S 1 x α) w := by
  obtain ⟨h₀,h₁,_,h₂⟩:=free_preserves_moments S x α V hv hn F hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
  apply moving
  apply pole_step x α (F*V) w v k hk h₀ h₁
  intro o i j b
  rw [h₂]
  exact if_neg (separated o i b j)

theorem prescribed_right (p:Param S→ℂ) (w:ℂ)
    (hp:MvPolynomial.eval p (regularPolePoly S w)≠0) :
    CrossLaw (actualPoleMoment S p w) w := by
  obtain ⟨hr,hw⟩:=(regularPole_iff S p w).mp hp
  let V:=canonicalInverse S p
  let x:=node S p
  let α:=weight S p
  have hv:V*evaluation S 0 x α=1:=canonical_left_inverse S p hr
  have hk:∀ n,(x n-w)⁻¹*(x n-w)=1:=fun n => inv_mul_cancel₀ (sub_ne_zero.mpr (hw n))
  apply moving
  apply pole_step x α (projection S 0 V) w 1 _ hk
    (moment_zero S 0 x α V hv) (moment_one S 0 x α V hv)
  intro o i j b
  rw [moment_two S 0 x α V hv]
  exact if_neg (separated o i b j)
#print axioms prescribed_left
#print axioms prescribed_right
end
end ResearchVerification.Friedland.RectH2.CommonFloor
