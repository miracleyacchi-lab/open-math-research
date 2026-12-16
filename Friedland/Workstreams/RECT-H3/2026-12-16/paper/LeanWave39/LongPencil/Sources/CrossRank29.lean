import CrossOpen29

/-! Rank lower bound before quotienting the pair tangent sum:
    k*b + (a-k)*k + min(r-k,(a-k)*(b-k)).
    It automatically saturates both sides of the threshold. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b r k q : ℕ}

theorem cross_rank29 (t : Fin k ↪ Fin r) (hk : k ≤ a) (hb : k ≤ b)
    (hq : q ≤ r-k) (hcell : q ≤ (a-k)*(b-k)) :
    Contact.Generic (fun z : Marks25 r a b → ℂ =>
      k*b + (a-k)*k + q ≤ finrank ℂ (crossSpace29 z t)) := by
  classical
  obtain ⟨x,A,hx0⟩ := owner_partition28 hk
  have hx : (Set.range x)ᶜ = Set.range A := by rw [← hx0,compl_compl]
  obtain ⟨y,B,hy0⟩ := owner_partition28 hb
  have hy : (Set.range y)ᶜ = Set.range B := by rw [← hy0,compl_compl]
  obtain ⟨e⟩ : Nonempty (Fin q ↪ Fin (a-k) × Fin (b-k)) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_prod,Fintype.card_fin] using hcell)
  let D := (Set.range t)ᶜ
  have hd : Fintype.card D = r-k := by
    unfold D
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨v⟩ : Nonempty (Fin q ↪ D) :=
    Function.Embedding.nonempty_of_card_le (by rw [hd,Fintype.card_fin];exact hq)
  let u := v.trans (⟨Subtype.val,Subtype.val_injective⟩ : D ↪ Fin r)
  have hu (i j) : t i ≠ u j := fun h => (v j).property ⟨i,h⟩
  apply (cross_open29 t u hu x y A B e hx hy).mono
  intro z hz
  have hinj : Function.Injective (flat28 a b) := by
    intro f g he
    funext j ℓ
    exact congrFun he (j,ℓ)
  have he := (Submodule.equivMapOfInjective (flat28 a b) hinj (crossSpace29 z t)).finrank_eq
  have hm := Submodule.finrank_mono (cross_columns29 t u A z)
  rw [← he,Matrix.range_mulVecLin,finrank_span_eq_card hz] at hm
  simpa only [CrossIndex29,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc]
    using hm

theorem cross_quotient29 (z : Marks25 r a b → ℂ) (t : Fin k ↪ Fin r)
    (S : Submodule ℂ (Fin b → Fin a → ℂ)) (hR : ∀ i, Radial25 z i ∈ S) :
    finrank ℂ (crossSpace29 z t) ≤ finrank ℂ S +
      ∑ i, finrank ℂ ((LinearMap.range (pairMap28 z (t i))).map S.mkQ) := by
  let T := fun i => LinearMap.range (pairMap28 z (t i))
  let W := S ⊔ ⨆ i, T i
  have hw : crossSpace29 z t ≤ W := by
    apply sup_le_sup _ le_rfl
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hR i
  have hQ : W.map S.mkQ ≤ ⨆ i, (T i).map S.mkQ := by
    apply Submodule.map_le_iff_le_comap.mpr
    refine sup_le (Submodule.le_comap_mkQ _ _) (iSup_le ?_)
    intro i
    exact Submodule.map_le_iff_le_comap.mp (le_iSup (fun j => (T j).map S.mkQ) i)
  have h := (Submodule.finrank_mono hQ).trans (total_rank29 (fun i => (T i).map S.mkQ))
  have he := quotient_above28 W S le_sup_left
  rw [Nat.add_comm] at he
  exact (Submodule.finrank_mono hw).trans (he.ge.trans (Nat.add_le_add_left h _))

#print axioms cross_rank29
#print axioms cross_quotient29
end
end RectangularH3.FortyEight
