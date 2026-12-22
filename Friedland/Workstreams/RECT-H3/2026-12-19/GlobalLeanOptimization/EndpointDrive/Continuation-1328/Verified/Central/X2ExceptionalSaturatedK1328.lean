import X2OrdinaryFullFree0245
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.X2
open RectangularH3.X1 Module Submodule
variable {K G I J : Type*} [Field K] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- At the paper's exceptional owner, choose at most K actual basic
labels spanning B′ and pad inside that owner's eligible bank. The
K-bank then saturates the same H0, regardless of its projected Y rank. -/
theorem literal_exceptional_saturated_K_set1328
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (roster : Finset (rawBasic0134 (B:=B))) (k : ℕ)
    (hK : k ≤ (roster.filter (fun l => l.1=j)).card)
    (hDim : finrank K (Submodule.span K (A.freeBasicY ''
      (↑(roster.filter (fun l => l.1=j)) : Set (rawBasic0134 (B:=B))))) ≤ k)
    (hFull : let H0 := Submodule.span K (Set.range (A.core i j));
      H0 ⊔ (roster.filter (fun l => l.1=j)).sup
        (fun l => (freeThirdColumn0134 (J:=J) (A.freeBasicY l)).range) = ⊤) :
    ∃ s : Finset (rawBasic0134 (B:=B)), s⊆roster ∧ (∀ l∈s,l.1=j) ∧ s.card=k ∧
      finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))) ≤ literalAugProfile0245 A i j s := by
  classical
  let E := roster.filter (fun l => l.1=j)
  let y := A.freeBasicY
  let H0 := Submodule.span K (Set.range (A.core i j))
  let F := fun l => (freeThirdColumn0134 (J:=J) (y l)).range
  change H0 ⊔ E.sup F = ⊤ at hFull
  change k ≤ E.card at hK
  change finrank K (Submodule.span K (y '' (↑E : Set _))) ≤ k at hDim
  obtain ⟨b,hb,_,hSp,hInd⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K y) (Set.empty_subset (↑E : Set _))
  have hFin : b.Finite := E.finite_toSet.subset hb
  let _ : Fintype b := hFin.fintype
  let s := hFin.toFinset
  have hco : (↑s : Set _) = b := hFin.coe_toFinset
  have hs : s⊆E := fun l hl => hb (by rwa [← hco])
  have hc : s.card≤k := by
    rw [show s.card=Fintype.card b from hFin.card_toFinset]
    have hli : LinearIndependent K (fun m : b => y m) := hInd
    rw [← finrank_span_eq_card hli]
    apply (Submodule.finrank_mono ?_).trans hDim
    exact Submodule.span_mono (by
      rintro _ ⟨m,rfl⟩
      exact ⟨m,hb m.property,rfl⟩)
  have hNeed : k-s.card ≤ (E\s).card := by
    rw [Finset.card_sdiff_of_subset hs]
    omega
  obtain ⟨r,hr,hrc⟩ := Finset.exists_subset_card_eq hNeed
  have hrs : Disjoint r s := Finset.disjoint_left.mpr fun a har has =>
    (Finset.mem_sdiff.mp (hr har)).2 has
  let t := r ∪ s
  have ht : t⊆E := Finset.union_subset (hr.trans Finset.sdiff_subset) hs
  have hct : t.card=k := by
    change (r∪s).card=k
    rw [Finset.card_union_of_disjoint hrs,hrc]
    omega
  have hST : s⊆t := Finset.subset_union_right
  have hY (l : rawBasic0134 (B:=B)) (hl : l∈E) :
      y l ∈ Submodule.span K (Set.range (fun m : s => y m)) := by
    have he : Set.range (fun m : s => y m) = y '' b := by
      rw [← hco]
      ext v
      simp [Set.mem_range, Set.mem_image]
    rw [he]
    exact hSp ⟨l,hl,rfl⟩
  have hFree : E.sup F ≤ t.sup F := by
    apply Finset.sup_le
    intro l hl
    rintro _ ⟨z,rfl⟩
    have hm := hY l hl
    rw [← Fintype.range_linearCombination] at hm
    obtain ⟨c,hc⟩ := hm
    have hp : (∑ m : s, c m • freeThirdColumn0134 (y m) z) ∈ t.sup F := by
      apply Submodule.sum_mem
      intro m _
      exact (t.sup F).smul_mem _
        (Finset.le_sup (f:=F) (hST m.property) (LinearMap.mem_range_self _ _))
    have he : (∑ m : s, c m • freeThirdColumn0134 (y m) z) = freeThirdColumn0134 (y l) z := by
      funext ij
      have h := congrFun hc ij.1
      simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
      simp only [freeThirdColumn_apply0134, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← mul_assoc, ← Finset.sum_mul, h]
    rw [he] at hp
    exact hp
  have htop : H0 ⊔ t.sup F = ⊤ := top_unique (hFull.ge.trans (sup_le_sup_left hFree H0))
  refine ⟨t,ht.trans (Finset.filter_subset _ _),fun l hl => (Finset.mem_filter.mp (ht hl)).2,hct,?_⟩
  rw [literal_profile_quotient_read0245, finite_sup_map_mkQ0113]
  change finrank K ((I×J→K) ⧸ H0) ≤ finrank K ↑((t.sup F).map H0.mkQ)
  rw [(Submodule.map_mkQ_eq_top H0 _).mpr htop, finrank_top]

#print axioms literal_exceptional_saturated_K_set1328
end RectangularH3.X2
