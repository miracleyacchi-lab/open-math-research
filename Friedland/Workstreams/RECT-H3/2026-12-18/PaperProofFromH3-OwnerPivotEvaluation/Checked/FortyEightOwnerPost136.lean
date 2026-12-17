import FortyEightCutBudget136
import FortyEightOwnerNecessary136
import FortyEightOwnerProduct136

/-! The post-specialization portion of the FORTYEIGHT mixed exit. -/
namespace RectangularH3.FortyEight
open Set Module Matrix
noncomputable section
variable {a b r H n q q₀ a₀ Q N ρ : ℕ}

theorem owner_post_specialization136
    (hb : 0<b) (hnb : n+1≤b) (hN : 0<N) (hρ : 0<ρ)
    (m : Fin b → ℕ) (hm : ∑ j, m j = r)
    (owner : Fin r → Fin b) (x : Fin N ↪ Fin r)
    (roster : ∀ j, Fin (m j) → Fin r) (hRoster : ∀ j i, owner (roster j i) = j)
    (z : Fin r × Fin a → ℂ) (hz : AlgebraicIndependent ℚ z)
    (hli : ∀ j, LinearIndependent ℂ (fun i k => z (roster j i,k)))
    (S : Submodule ℂ (Fin b → Fin a → ℂ)) (hS : finrank ℂ S = r+H)
    (hRad : ∀ i, (Pi.single (owner i) (fun k => z (i,k)) : Fin b → Fin a → ℂ) ∈ S)
    (A : Matrix (Fin N) (Fin ρ) ℂ)
    (hrank : finrank ℂ (LinearMap.range A.mulVecLin) = ρ)
    (hsupp : ∀ W : Submodule ℂ (Fin N → ℂ), W ≤ LinearMap.range A.mulVecLin →
      ∀ T : Finset (Fin N), (∀ w ∈ W, ∀ i ∉ T, w i = 0) →
        N * finrank ℂ W ≤ ρ * T.card)
    (Budget : ℝ) (hcost : (finrank ℂ (incidence S (fun i k => z (x i,k)) A) : ℝ) ≤ Budget)
    (f : Fin b → Fin q → Dual ℂ (Fin a → ℂ))
    (hf : ∀ j t, f j t ∈ (Submodule.span ℂ
      (range fun (i : Fin (m j)) (k : Fin a) => z (roster j i,k))).dualAnnihilator)
    (hg : Joint a f) (ha : a₀ ≤ a) (hq : q₀ ≤ q) (hq₀ : 0<q₀) (ha₀ : 0<a₀)
    (hQ : ∀ j, a-m j ≤ Q)
    (hT : 0 < sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : ℝ)
      ((lowChoices132 n q₀ a₀).card : ℝ) H N) :
    MixedNecessary134 (n+1) (ρ : ℝ) (distinctProbability133 ℝ (n+1) b)
      (sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : ℝ)
        ((lowChoices132 n q₀ a₀).card : ℝ) H N)
      ((((n+1 : ℕ):ℝ)/b)*(Q : ℝ)*H) (Budget/((b:ℝ)*ρ)) := by
  let v (j) (i : Fin (m j)) (k : Fin a) := z (roster j i,k)
  have hrad (j i) : (Pi.single j (v j i) : Fin b → Fin a → ℂ) ∈ S := by
    have h := hRad (roster j i)
    rwa [hRoster] at h
  let P (j : Fin b) := (Submodule.span ℂ (range (v j))).dualAnnihilator
  let C := gradedCut136 S
  have hC : ∀ j, C j ≤ P j := graded_cut_owner136 S m v hrad
  have hsum : (∑ j, ((Fintype.card (Fin a) - m j - finrank ℂ (C j) : ℕ) : ℝ)) = H := by
    simp_rw [Fintype.card_fin]
    rw [← Nat.cast_sum, graded_cut_budget136 S m v hrad hli hm hS]
  let D := fun j => (C j).map (columnEval136 (fun i k => z (x i,k)))
  have hp (j : Fin b) : finrank ℂ (P j) = a - m j := owner_ann_finrank136 _ (hli j)
  have hprod := owner_product_of_joint136 m P C hp hC f hf hg ha hq (n := n)
  have hc' : colRank D (LinearMap.range A.mulVecLin) ≤ Budget :=
    (graded_column_cost136 S _ A).trans hcost
  have hD (j) (g : C j) : (fun i => g.val (fun k => z (x i,k))) ∈ D j :=
    Submodule.mem_map.mpr ⟨g.val,g.property,rfl⟩
  have hh := owner_mixed_necessary136 hb hnb owner x m roster hRoster z hz hli C hC Q
    (by simpa only [Fintype.card_fin] using hQ)
    (by simpa only [Fintype.card_fin] using hprod)
    hq₀ ha₀ hN hρ _ hrank hsupp D hD Budget hc' (by rwa [hsum])
  rwa [hsum] at hh

#print axioms owner_post_specialization136
end
end RectangularH3.FortyEight
