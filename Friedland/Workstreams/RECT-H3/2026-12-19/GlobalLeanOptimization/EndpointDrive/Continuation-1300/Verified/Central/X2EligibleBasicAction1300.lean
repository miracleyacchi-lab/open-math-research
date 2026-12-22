import X2ActualCountFibres0245
import Mathlib.Logic.Equiv.Fintype

namespace RectangularH3.X2
open RectangularH3.X1
variable {G : Type*} {B : G → Type*} [Fintype G] [DecidableEq G]
variable [∀ u,Fintype (B u)] [DecidableEq (rawBasic0134 (B:=B))]

private theorem eligible_perm_finset1300 {α : Type*} (R s t : Finset α)
    (hs : s⊆R) (ht : t⊆R) (hc : s.card=t.card) :
    ∃ π : Equiv.Perm α, (∀ i∉R, π i=i) ∧ s.map π.toEmbedding=t := by
  classical
  let αR := {x // x∈R}
  let sR : Finset αR := R.attach.filter (fun x => x.val∈s)
  let tR : Finset αR := R.attach.filter (fun x => x.val∈t)
  let em : αR ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  have mapS : sR.map em=s := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (Finset.mem_filter.mp hy).2
    · intro hx
      exact ⟨⟨x,hs hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hx⟩,rfl⟩
  have mapT : tR.map em=t := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (Finset.mem_filter.mp hy).2
    · intro hx
      exact ⟨⟨x,ht hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hx⟩,rfl⟩
  have hcR : sR.card=tR.card := by rw [← Finset.card_map em, mapS, hc, ← mapT, Finset.card_map]
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_map_finset_eq sR tR hcR
  let π : Equiv.Perm α := q.extendDomain (Equiv.refl αR)
  refine ⟨π,fun i hi => Equiv.Perm.extendDomain_apply_not_subtype _ _ hi,?_⟩
  rw [← mapS, ← mapT, Finset.map_map, ← hq, Finset.map_map]
  congr 1
  ext x
  exact Equiv.Perm.extendDomain_apply_image q (Equiv.refl αR) x

/-- Real relabeling for the two selected sets: every original basic label
outside the eligible roster is literally fixed. This includes marked pivot
labels omitted from the roster. -/
theorem actual_eligible_basic_action1300
    (roster s t : Finset (rawBasic0134 (B:=B))) (hs : s⊆roster) (ht : t⊆roster)
    (hc : ownerCounts0113 Sigma.fst s=ownerCounts0113 Sigma.fst t) :
    ∃ π : ∀ u, Equiv.Perm (B u),
      (∀ u b, (⟨u,b⟩ : rawBasic0134 (B:=B))∉roster → π u b=b) ∧
      s.map (Equiv.sigmaCongrRight π).toEmbedding=t := by
  classical
  have h (u : G) := eligible_perm_finset1300 (actualBasicFibre0245 roster u)
    (actualBasicFibre0245 s u) (actualBasicFibre0245 t u)
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a,hs (Finset.mem_filter.mp ha).2⟩)
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a,ht (Finset.mem_filter.mp ha).2⟩)
    (by simp only [card_actual_basic_fibre0245,congrFun hc u])
  choose π hfix hπ using h
  refine ⟨π,fun u b hb=>hfix u b (by simpa [actualBasicFibre0245] using hb),?_⟩
  simpa only [pack_actual_basic_fibres0245] using pack_basic_relabel0203 _ _ π hπ

#print axioms actual_eligible_basic_action1300
end RectangularH3.X2
