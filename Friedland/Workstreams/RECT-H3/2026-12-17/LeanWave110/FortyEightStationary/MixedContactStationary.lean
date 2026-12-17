import MixedContactProjective

/-!
# From the common quotient's coded pure arms to first nonstationarity

A finite list of third slices identifies (PairSpace / R) ⊗ C with
Fin c → (PairSpace / R). The map here uses actual pair/third marks.
Injectivity is required only on the direct sum of projected pure arms,
never on the affine second velocities which still contain scales.
-/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Submodule
open scoped Matrix
noncomputable section
variable {r a b c : ℕ}

def allRadials (z : Marks r a b c → ℂ) : Submodule ℂ (PairSpace a b) :=
  span ℂ (Set.range (fun t => radial (xAt z t) (yAt z t)))

def pureSecondMap (z : Marks r a b c → ℂ) (t : Fin r) :
    (Fin b → ℂ) →ₗ[ℂ] PairSpace a b where
  toFun v j i := v j * xAt z t i
  map_add' _ _ := by funext j i; simp [add_mul]
  map_smul' _ _ := by funext j i; simp [mul_assoc]

abbrev secondQuot (z : Marks r a b c → ℂ) (t : Fin r) :=
  (allRadials z).mkQ.comp (pureSecondMap z t)

abbrev secondArm (z : Marks r a b c → ℂ) (t : Fin r) :=
  LinearMap.range (secondQuot z t)

def codedSecond (z : Marks r a b c → ℂ) :
    ((t : Fin r) → secondArm z t) →ₗ[ℂ] (Fin c → PairSpace a b ⧸ allRadials z) where
  toFun v k := ∑ t, z (.inr (t,k)) • (v t).val
  map_add' _ _ := by
    funext k
    simp [smul_add,Finset.sum_add_distrib]
  map_smul' d u := by
    funext k
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun t _ => smul_comm (z (.inr (t,k))) d (u t).val)

theorem jac_slice (z : Marks r a b c → ℂ) (u : Velocity r a b c → ℂ) (k : Fin c) :
    (fun j i => ((rawJac r a b c).map (eval z)).mulVec u (i,j,k)) =
      ∑ t, (z (.inr (t,k)) • actual z t u +
        u (t,.inr (.inr k)) • radial (xAt z t) (yAt z t)) := by
  funext j i
  change (∑ s : Velocity r a b c, eval z (rawJac r a b c (i,j,k) s)*u s) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [rawJac,actual,lift,radial,xAt,yAt,apply_ite,ite_mul,Finset.sum_ite_eq']
  ring

/-- If all first velocities are stationary then every pair component
    of this true relation has zero class in the common radial quotient.
    No conormal or genericity hypothesis is used in this implication. -/
theorem stationary_of_codedSecond (z : Marks r a b c → ℂ)
    (hcode : Function.Injective (codedSecond z))
    (u : Velocity r a b c → ℂ) (hu : ((rawJac r a b c).map (eval z)).mulVec u = 0)
    (hu1 : ∀ t, (fun i => u (t,.inl i)) ∈ span ℂ {xAt z t}) :
    ∀ t, (allRadials z).mkQ (actual z t u) = 0 := by
  let Q := allRadials z
  have hrad (t : Fin r) : Q.mkQ (radial (xAt z t) (yAt z t)) = 0 :=
    LinearMap.mem_ker.mp (by rw [ker_mkQ]; exact subset_span (Set.mem_range_self t))
  let μ (t : Fin r) : secondArm z t :=
    ⟨secondQuot z t (fun j => u (t,.inr (.inl j))),⟨_,rfl⟩⟩
  have hpair (t : Fin r) : Q.mkQ (actual z t u) = (μ t).val := by
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (hu1 t)
    have he : actual z t u =
        d • radial (xAt z t) (yAt z t) + pureSecondMap z t (fun j => u (t,.inr (.inl j))) := by
      funext j i
      have hi : d * xAt z t i = u (t,.inl i) := congrFun hd i
      change yAt z t j * u (t,.inl i) + _ =
        d * (yAt z t j * xAt z t i) + _
      rw [← hi]
      simp only [pureSecondMap,LinearMap.coe_mk,AddHom.coe_mk]
      ring
    rw [he,map_add,map_smul,hrad,smul_zero,zero_add]
    rfl
  have hμ : codedSecond z μ = 0 := by
    funext k
    have h := jac_slice z u k
    rw [hu] at h
    have he := (congrArg Q.mkQ h).symm
    change (codedSecond z) μ k = 0
    simp only [map_sum,map_add,map_smul,hrad,hpair,smul_zero,add_zero] at he
    exact he
  have he : μ = 0 := hcode (hμ.trans (map_zero _).symm)
  intro t
  rw [hpair,he]
  rfl

theorem first_witness_of_codedSecond (z : Marks r a b c → ℂ)
    (hcode : Function.Injective (codedSecond z))
    (u : Velocity r a b c → ℂ) (hu : ((rawJac r a b c).map (eval z)).mulVec u = 0)
    (hnonzero : ∃ i, (allRadials z).mkQ (actual z i u) ≠ 0) :
    ∃ t, (fun i => u (t,.inl i)) ∉ span ℂ {xAt z t} := by
  classical
  obtain ⟨i,hi⟩ := hnonzero
  by_contra! hall
  exact hi (stationary_of_codedSecond z hcode u hu hall i)

#print axioms jac_slice
#print axioms stationary_of_codedSecond
#print axioms first_witness_of_codedSecond
end
end RectangularH3.FortyEight.Mixed
