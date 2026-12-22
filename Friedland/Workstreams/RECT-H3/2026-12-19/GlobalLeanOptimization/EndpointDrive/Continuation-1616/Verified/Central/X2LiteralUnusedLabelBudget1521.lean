import X2OriginalMaximalBasicHall1444
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sum

namespace RectangularH3.X2
open scoped BigOperators
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {B Q T : G → Type*}
variable [∀ u,Fintype (B u)] [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)]

/-- Actual unused basic labels: remove the two quotient owners and the
primary owner, whose entire basic bank is already in the literal core. -/
def paperBasicRoster1521 (B : G→Type*) [∀ u,Fintype (B u)] (g p i : G) :
    Finset (Sigma B) :=
  (((Finset.univ.erase g).erase p).erase i).sigma (fun _ => Finset.univ)

/-- Actual unused extras, including any unused stars. At the primary
owner i only its stars are already in H0; at the secondary owner j
both entire extra banks are already in H0. -/
def paperExtraRoster1521 (Q T : G→Type*) [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)]
    (g p i j : G) : Finset (Sigma (fun u => Q u⊕T u)) :=
  (((Finset.univ.erase g).erase p).erase j).sigma (fun u =>
    (Finset.univ : Finset (Q u)).disjSum (if u=i then ∅ else Finset.univ))

theorem mem_paper_basic_roster1521 (g p i : G) (l : Sigma B) :
    l∈paperBasicRoster1521 B g p i ↔ l.1≠g ∧ l.1≠p ∧ l.1≠i := by
  simp only [paperBasicRoster1521,Finset.mem_sigma,Finset.mem_erase,Finset.mem_univ,and_true]
  tauto

theorem paper_extra_owner_flags1521 (g p i j : G) (l : Sigma (fun u => Q u⊕T u))
    (hl : l∈paperExtraRoster1521 Q T g p i j) :
    l.1≠g ∧ l.1≠p ∧ l.1≠j := by
  have hh := (Finset.mem_sigma.mp hl).1
  simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hh
  tauto

theorem paper_extra_primary_star_excluded1521 (g p i j : G) (t : T i) :
    (⟨i,Sum.inr t⟩ : Sigma (fun u => Q u⊕T u))∉paperExtraRoster1521 Q T g p i j := by
  intro h
  have he := (Finset.mem_sigma.mp h).2
  rw [Finset.inr_mem_disjSum,if_pos rfl] at he
  exact Finset.notMem_empty _ he

/-- Original roster count (75),(78), before adding the extra ordinary
labels. This counts each available label once and does NOT demand that
the basic-only roster contain δ columns. The full count pays both
removed secondary extra banks and the protected primary stars. -/
theorem exact_paper_unused_label_count1521
    (g p i j : G) (hig : i≠g) (hip : i≠p) (hjg : j≠g) (hjp : j≠p) (hij : i≠j) :
    (paperBasicRoster1521 B g p i).card + (paperExtraRoster1521 Q T g p i j).card +
        (Fintype.card (B i) + Fintype.card (T i) + Fintype.card (Q j) + Fintype.card (T j)) =
      ∑ u ∈ (Finset.univ.erase g).erase p,
        (Fintype.card (B u) + Fintype.card (Q u) + Fintype.card (T u)) := by
  classical
  let O := (Finset.univ.erase g).erase p
  let b (u : G) := Fintype.card (B u)
  let q (u : G) := Fintype.card (Q u)
  let t (u : G) := Fintype.card (T u)
  have hi : i∈O := by simp [O,hig,hip]
  have hj : j∈O := by simp [O,hjg,hjp]
  have hij' : i∈O.erase j := Finset.mem_erase.mpr ⟨hij,hi⟩
  have hb : (paperBasicRoster1521 B g p i).card = ∑ u∈O.erase i,b u := by
    unfold paperBasicRoster1521
    rw [Finset.card_sigma]
    simp only [Finset.card_univ,b,O]
  have he : (paperExtraRoster1521 Q T g p i j).card =
      (∑ u∈O.erase j,q u)+(∑ u∈(O.erase j).erase i,t u) := by
    let f (u : G) := if u=i then 0 else t u
    have hEt : (∑ u∈(O.erase j).erase i,t u) = ∑ u∈O.erase j,f u := by
      have hSkip := Finset.sum_erase_add (O.erase j) f hij'
      rw [show f i=0 from if_pos rfl,add_zero] at hSkip
      rw [←hSkip]
      apply Finset.sum_congr rfl
      intro u hu
      exact (if_neg (Finset.mem_erase.mp hu).1).symm
    have hE0 : (paperExtraRoster1521 Q T g p i j).card =
        ∑ u∈O.erase j,(q u+f u) := by
      unfold paperExtraRoster1521
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro u _
      simp only [Finset.card_disjSum,Finset.card_univ,q]
      congr 1
      by_cases hu : u=i <;> simp [hu,f,t]
    rw [hE0,Finset.sum_add_distrib,hEt]
  change (paperBasicRoster1521 B g p i).card + (paperExtraRoster1521 Q T g p i j).card +
      (b i+t i+q j+t j) = ∑ u∈O,(b u+q u+t u)
  rw [hb,he,Finset.sum_add_distrib,Finset.sum_add_distrib]
  have eB := Finset.sum_erase_add O b hi
  have eQ := Finset.sum_erase_add O q hj
  have eT0 := Finset.sum_erase_add (O.erase j) t hij'
  have eT1 := Finset.sum_erase_add O t hj
  omega

#print axioms exact_paper_unused_label_count1521
end RectangularH3.X2
