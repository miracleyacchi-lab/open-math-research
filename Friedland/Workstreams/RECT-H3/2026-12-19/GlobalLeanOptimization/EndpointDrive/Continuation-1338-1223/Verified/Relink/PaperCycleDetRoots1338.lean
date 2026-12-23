import PaperCycleWeights1338
import PaperCycleRootFamily1338
namespace RectangularH3.EvenDivisor
open Matrix Polynomial Equiv
open scoped BigOperators Classical
noncomputable section

def paperCyclicMatrix1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ) :
    Matrix (Fin l) (Fin l) ℂ[X] :=
  cycleColumnMatrix1338 p (fun j=>C (cycleWeight1338 p d j)*X^d j)

theorem paperCyclic_component_factor1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ)
    (j : Fin l) (hj : j∈Finset.univ.image (cycleRep1338 p)) :
    1+Equiv.Perm.sign (cycleBlockPerm1338 p j) •
      (∏ i : {i // cycleRep1338 p i=j}, C (cycleWeight1338 p d i.val)*X^(d i.val)) =
      C (cycleScale1338 p d j)*cycleRootPoly1338 (cycleHeight1338 p d) j := by
  classical
  rw [cycle_component_binomial1338]
  have h : ((Equiv.Perm.sign (cycleBlockPerm1338 p j) : ℤ) •
      ∏ i : {i // cycleRep1338 p i=j},cycleWeight1338 p d i.val)=cycleScale1338 p d j := by
    simpa [cycleSign1338,zsmul_eq_mul] using cycleWeight_prod1338 p d hj
  rw [h]
  unfold cycleRootPoly1338
  rw [mul_sub,←map_mul]
  have h₀ : ((j.val+1 : ℕ) : ℂ)^(cycleHeight1338 p d j)≠0 := by
    exact pow_ne_zero _ (by exact_mod_cast (show j.val+1≠0 by omega))
  have hs : cycleScale1338 p d j * ((j.val+1 : ℕ) : ℂ)^(cycleHeight1338 p d j) = -1 := by
    unfold cycleScale1338
    field_simp [h₀]
  rw [hs,map_neg,map_one]
  simp [cycleHeight1338,add_comm]


theorem paperCyclic_det1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ) :
    (paperCyclicMatrix1338 p d).det =
      C (∏ j ∈ Finset.univ.image (cycleRep1338 p),cycleScale1338 p d j) *
      ∏ j ∈ Finset.univ.image (cycleRep1338 p),cycleRootPoly1338 (cycleHeight1338 p d) j := by
  classical
  unfold paperCyclicMatrix1338
  rw [cycle_det_factors1338,map_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  exact paperCyclic_component_factor1338 p d j hj

theorem paperCyclic_det_properties1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ)
    (hd : ∀ j,0<d j) :
    (paperCyclicMatrix1338 p d).det.Separable ∧
    (paperCyclicMatrix1338 p d).det.natDegree=∑ j,d j ∧
    (paperCyclicMatrix1338 p d).det.eval 0≠0 := by
  classical
  obtain ⟨hs,hn,h0⟩:=cycleRoot_family1338 (Finset.univ.image (cycleRep1338 p))
    (cycleHeight1338 p d) (fun j hj=>cycleHeight_positive1338 p d hd hj)
  rw [paperCyclic_det1338]
  have hu : (∏ j∈Finset.univ.image (cycleRep1338 p),cycleScale1338 p d j)≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _=>cycleScale_ne_zero1338 p d j)
  refine ⟨Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)) hs,?_,?_⟩
  · rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hu),hn,cycleHeight_sum1338]
  · rw [eval_mul,eval_C]
    exact mul_ne_zero hu h0

/-- Actual m' distinct nonzero evaluation roots of the paper's cyclic
polynomial matrix; the product factorization is in the original ℂ[X]. -/
theorem paperCyclic_root_roster1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ)
    (hd : ∀ j,0<d j) :
    ∃ (t : Fin (∑ j,d j)→ℂ) (a : ℂ),
      Function.Injective t ∧ (∀ j,t j≠0) ∧ a≠0 ∧
      (paperCyclicMatrix1338 p d).det=C a*∏ j,(X-C (t j)) := by
  classical
  let P := (paperCyclicMatrix1338 p d).det
  obtain ⟨hs,hn,h0⟩:=paperCyclic_det_properties1338 p d hd
  change P.Separable at hs
  change P.natDegree=∑ j,d j at hn
  change P.eval 0≠0 at h0
  have hp : P≠0 := fun h=>h0 (by simp [h])
  have hsplit : P.Splits := IsAlgClosed.splits P
  let roots := P.roots.toFinset
  have hcard : roots.card=∑ j,d j := by
    rw [show roots=P.roots.toFinset by rfl,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      ←hsplit.natDegree_eq_card_roots,hn]
  let n : ℕ := ∑ j,d j
  let e : Fin n ≃ roots := (Finset.equivFinOfCardEq hcard).symm
  let t : Fin n→ℂ := fun j=>(e j).val
  have he : Function.Injective t := fun i j h=>e.injective (Subtype.ext h)
  refine ⟨t,P.leadingCoeff,he,?_,leadingCoeff_ne_zero.mpr hp,?_⟩
  · intro j ht
    have hr : t j∈P.roots := Multiset.mem_toFinset.mp (e j).property
    have h := (mem_roots hp).mp hr
    exact h0 (by simpa [ht,IsRoot] using h)
  · change P = C P.leadingCoeff * (∏ j : Fin n, (X - C (t j)))
    calc
      P = C P.leadingCoeff * (P.roots.map (X - C ·)).prod := hsplit.eq_prod_roots
      _ = C P.leadingCoeff * (∏ j : Fin n, (X - C (t j))) := by
        congr 1
        have heq : (∏ j : Fin n, (X - C (t j))) = ∏ x ∈ roots, (X - C x) := by
          calc
            _ = ∏ x : roots,(X - C x.val) := Equiv.prod_comp e (fun x=>X - C x.val)
            _ = _ := Finset.prod_coe_sort roots (fun x : ℂ => (X : ℂ[X]) - C x)
        rw [heq]
        change (P.roots.map (X - C ·)).prod = (roots.val.map (X - C ·)).prod
        rw [show roots.val=P.roots from (Multiset.toFinset_val P.roots).trans (Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hs))]

#print axioms paperCyclic_det_properties1338
#print axioms paperCyclic_root_roster1338
end
end RectangularH3.EvenDivisor
