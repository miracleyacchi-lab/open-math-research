import AxisPivotPrep
import AxisPivotDescent

/-! Eliminate repeated group labels after common-open realization.
Every disjoint choice is made inside the actual ambient label list. -/
namespace RectangularH3.AxisGraph.Pivot
open Gale Nodal
noncomputable section
variable {a b q d R : ℕ}

def unkey : Keys q d ↪ Option (Fin q ⊕ Fin d) where
  toFun := Sum.elim (fun t => some (.inl t)) (Fin.cases none (fun i => some (.inr i)))
  inj' := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Sum.inl.inj (Option.some.inj h))
    · cases j using Fin.cases <;> simp at h
    · cases i using Fin.cases <;> simp at h
    · cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all

theorem available (p : Fin R) (U : Finset (Fin R)) (hp : p ∉ U)
    (h : q+d ≤ U.card) : ∃ e : Keys q d ↪ Fin R, e (.inr 0) = p ∧
      ∀ i : Fin d, ∀ t, group e i.succ t ∈ U := by
  obtain ⟨s⟩ : Nonempty ((Fin q ⊕ Fin d) ↪ ↥U) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let z : Option (Fin q ⊕ Fin d) ↪ Fin R :=
    ⟨fun i => i.elim p (fun k => (s k).val), by
      rintro (_|i) (_|j) h
      · rfl
      · exact False.elim (hp (show p ∈ U from (show p=(s j).val from h).symm ▸ (s j).property))
      · exact False.elim (hp (show p ∈ U from (show (s i).val=p from h) ▸ (s i).property))
      · exact congrArg some (s.injective (Subtype.ext h))⟩
  refine ⟨unkey.trans z,rfl,?_⟩
  intro i t
  cases t with
  | none => exact (s (.inr i)).property
  | some k => exact (s (.inl k)).property

theorem select (hd : 3 ≤ d) (hR : d*(q+1)+d ≤ R) (p : Fin R)
    (z : Vars (Fin a) (Fin b) (Fin R) → ℂ)
    (hN : Module.finrank ℂ (normal z p) ≤ d)
    (hD : ∀ s : Group q ↪ Fin R, Direct s (Xat z) (Yat z))
    (hO : ∀ e : Keys q d ↪ Fin R, GaleDirect (overlap e) charge (Xat z) (Yat z)) :
    ∃ e : Fan d (Group q) ↪ Fin R, GaleDirect e charge (Xat z) (Yat z) := by
  let W := fun s : Group q ↪ Fin R => normalSum z s
  let pool := Finset.univ.erase p
  have hsize : d*Fintype.card (Group q) + (d-1) ≤ pool.card := by
    unfold pool Group
    rw [Fintype.card_option,Fintype.card_fin,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    omega
  have hsep (U : Finset (Fin R)) (hu : U ⊆ pool) (hc : Fintype.card (Group q) + (d-1) ≤ U.card)
      (v : Forms (Fin a) (Fin b)) (hv : v ∈ normal z p)
      (hall : ∀ e : Group q ↪ Fin R, (∀ t, e t ∈ U) → v ∈ W e) : v=0 := by
    have hp : p ∉ U := fun h => (Finset.mem_erase.mp (hu h)).1 rfl
    rw [Fintype.card_option,Fintype.card_fin] at hc
    obtain ⟨e,he,heU⟩ := available p U hp (by omega : q+d ≤ U.card)
    have hG := hO e
    unfold overlap at hG
    rw [he] at hG
    exact fan_kernel hG v hv (fun i => hall _ (heU i))
  obtain ⟨s,hmem,hdis,hzero⟩ := descend W (d-1) d (normal z p) pool hsize hN hsep
  let e := tag (fun i t => s i t) p
  have hi : Function.Injective e := by
    rintro (⟨i,t⟩|_) (⟨j,u⟩|_) h
    · have he : i=j := hdis i j t u h
      subst j
      have hu : t=u := (s i).injective h
      rw [hu]
    · exact False.elim ((Finset.mem_erase.mp (hmem i t)).1 h)
    · exact False.elim ((Finset.mem_erase.mp (hmem j u)).1 h.symm)
    · rfl
  exact ⟨⟨e,hi⟩,fan_of_kernel (fun i => hD (s i)) hzero⟩

#print axioms select
end
end RectangularH3.AxisGraph.Pivot
