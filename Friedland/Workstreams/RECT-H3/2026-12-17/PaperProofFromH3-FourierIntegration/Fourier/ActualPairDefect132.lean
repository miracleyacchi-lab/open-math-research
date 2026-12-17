import MixedContactStationary
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Strict excess nullity in the actual Jacobian, on a fixed transverse
point, produces a genuine moving pair in the common radial quotient. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Submodule Module
open scoped BigOperators
noncomputable section
variable {r a b c : ℕ}

def affineScales132 (z : Marks r a b c → ℂ) :
    (Fin r → ℂ × ℂ) →ₗ[ℂ] (Velocity r a b c → ℂ) where
  toFun lambda
    | (t,.inl i) => (lambda t).1 * xAt z t i
    | (t,.inr (.inl j)) => (lambda t).2 * yAt z t j
    | (t,.inr (.inr k)) => - ((lambda t).1 + (lambda t).2) * z (.inr (t,k))
  map_add' lambda μ := by
    funext v
    rcases v with ⟨t,i|j|k⟩
    all_goals
      simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add]
      ring
  map_smul' d lambda := by
    funext v
    rcases v with ⟨t,i|j|k⟩
    all_goals
      simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
      ring

theorem coordinates_nonzero_of_radial132 (z : Marks r a b c → ℂ)
    (hrad : LinearIndependent ℂ (fun i => radial (xAt z i) (yAt z i))) (i : Fin r) :
    xAt z i ≠ 0 ∧ yAt z i ≠ 0 := by
  constructor
  · intro h
    apply hrad.ne_zero i
    funext j k
    change yAt z i j * xAt z i k = 0
    rw [congrFun h k, Pi.zero_apply, mul_zero]
  · intro h
    apply hrad.ne_zero i
    funext j k
    change yAt z i j * xAt z i k = 0
    rw [congrFun h j, Pi.zero_apply, zero_mul]

theorem in_affineScales_of_zero_pair132 (z : Marks r a b c → ℂ)
    (hrad : LinearIndependent ℂ (fun i => radial (xAt z i) (yAt z i)))
    (htran : ∀ t, LinearMap.range (pairLift (xAt z t) (yAt z t)) ⊓ allRadials z =
      span ℂ {radial (xAt z t) (yAt z t)})
    (v : Velocity r a b c → ℂ) (hv : ((rawJac r a b c).map (eval z)).mulVec v = 0)
    (hpair : ∀ t, (allRadials z).mkQ (actual z t v) = 0) :
    v ∈ LinearMap.range (affineScales132 z) := by
  classical
  have hlocal (t : Fin r) : localPair v t ∈ scales (xAt z t) (yAt z t) := by
    obtain ⟨hx,hy⟩ := coordinates_nonzero_of_radial132 z hrad t
    rw [← exact_scales _ _ hx hy _ (htran t)]
    exact LinearMap.mem_ker.mpr (hpair t)
  choose lambda hlambda using hlocal
  have h1 (t : Fin r) (i : Fin a) : v (t,.inl i) = (lambda t).1 * xAt z t i :=
    (congrFun (hlambda t) (.inl i)).symm
  have h2 (t : Fin r) (j : Fin b) : v (t,.inr (.inl j)) = (lambda t).2 * yAt z t j :=
    (congrFun (hlambda t) (.inr j)).symm
  have hA (t : Fin r) :
      actual z t v = ((lambda t).1+(lambda t).2) • radial (xAt z t) (yAt z t) := by
    funext j i
    change yAt z t j * v (t,.inl i) + v (t,.inr (.inl j))*xAt z t i =
      ((lambda t).1+(lambda t).2) * (yAt z t j*xAt z t i)
    rw [h1,h2]
    ring
  have hV (t : Fin r) (k : Fin c) :
      v (t,.inr (.inr k)) = - ((lambda t).1+(lambda t).2) * z (.inr (t,k)) := by
    have hh := jac_slice z v k
    rw [hv] at hh
    have hh' : (∑ i, (v (i,.inr (.inr k)) +
      z (.inr (i,k))*((lambda i).1+(lambda i).2)) • radial (xAt z i) (yAt z i)) = 0 := by
      rw [show (fun j i => (0 : TensorIndex a b c → ℂ) (i,j,k)) =
        (0 : PairSpace a b) from rfl] at hh
      apply Eq.trans _ hh.symm
      apply Finset.sum_congr rfl
      intro l _
      rw [hA,smul_smul,add_smul,add_comm]
    have hzero := Fintype.linearIndependent_iff.mp hrad _ hh' t
    calc
      _ = -(z (.inr (t,k))*((lambda t).1+(lambda t).2)) := eq_neg_of_add_eq_zero_left hzero
      _ = _ := by ring
  refine ⟨lambda,?_⟩
  funext w
  rcases w with ⟨t,i|j|k⟩
  · exact (h1 t i).symm
  · exact (h2 t j).symm
  · exact (hV t k).symm

theorem actual_pair_of_excess_nullity132 (z : Marks r a b c → ℂ)
    (hrad : LinearIndependent ℂ (fun i => radial (xAt z i) (yAt z i)))
    (htran : ∀ t, LinearMap.range (pairLift (xAt z t) (yAt z t)) ⊓ allRadials z =
      span ℂ {radial (xAt z t) (yAt z t)})
    (hbig : 2*r < finrank ℂ (LinearMap.ker ((rawJac r a b c).map (eval z)).mulVecLin)) :
    ∃ v : Velocity r a b c → ℂ, ((rawJac r a b c).map (eval z)).mulVec v = 0 ∧
      ∃ i, (allRadials z).mkQ (actual z i v) ≠ 0 := by
  classical
  by_contra! hn
  have hsub : LinearMap.ker ((rawJac r a b c).map (eval z)).mulVecLin ≤
      LinearMap.range (affineScales132 z) := by
    intro v hv
    exact in_affineScales_of_zero_pair132 z hrad htran v (LinearMap.mem_ker.mp hv)
      (hn v (LinearMap.mem_ker.mp hv))
  have hle := (Submodule.finrank_mono hsub).trans
    (LinearMap.finrank_range_le (affineScales132 z))
  have hd : finrank ℂ (Fin r → ℂ × ℂ) = 2*r := by
    rw [Module.finrank_pi_fintype,Module.finrank_prod]
    simp [Nat.mul_comm]
  rw [hd] at hle
  exact (not_lt_of_ge hle) hbig

theorem actual_pair_of_rank_defect132 (z : Marks r a b c → ℂ)
    (hrad : LinearIndependent ℂ (fun i => radial (xAt z i) (yAt z i)))
    (htran : ∀ t, LinearMap.range (pairLift (xAt z t) (yAt z t)) ⊓ allRadials z =
      span ℂ {radial (xAt z t) (yAt z t)})
    (hexp : a*b*c ≤ r*(a+b+c-2))
    (hbad : Gale.rankC ((rawJac r a b c).map (eval z)) < a*b*c) :
    ∃ v : Velocity r a b c → ℂ, ((rawJac r a b c).map (eval z)).mulVec v = 0 ∧
      ∃ i, (allRadials z).mkQ (actual z i v) ≠ 0 := by
  apply actual_pair_of_excess_nullity132 z hrad htran
  have h := (((rawJac r a b c).map (eval z)).mulVecLin).finrank_range_add_finrank_ker
  change Gale.rankC ((rawJac r a b c).map (eval z)) + _ = finrank ℂ (Velocity r a b c → ℂ) at h
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  have hd : r*(a+(b+c)) = r*(a+b+c-2)+2*r := by
    by_cases hh : 2 ≤ a+b+c
    · have he : a+(b+c) = (a+b+c-2)+2 := by omega
      rw [he,Nat.mul_add,Nat.mul_comm r 2]
    · have hc : a*b*c=0 := by
        by_contra hne
        have hp := Nat.mul_ne_zero_iff.mp hne
        have hpp := Nat.mul_ne_zero_iff.mp hp.1
        omega
      omega
  omega

#print axioms in_affineScales_of_zero_pair132
#print axioms actual_pair_of_excess_nullity132
#print axioms actual_pair_of_rank_defect132
end
end RectangularH3.FortyEight.Mixed
