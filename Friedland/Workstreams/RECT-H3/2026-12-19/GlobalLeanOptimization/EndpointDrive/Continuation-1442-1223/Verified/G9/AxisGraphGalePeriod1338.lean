import AxisGraphGaleSlotColour1338
import GaleVariablePeriod1225

namespace RectangularH3.AxisGraph
open Nodal Gale

/-- Pure integer conditions on a local period. The same colour assignment
provides all physical marked slots and auxiliary star rows. -/
def MultiColourBudget1338 (a b d t k : ℕ) : Prop :=
  ∃ mark : Fin t→Fin (d+1), ∃ D : Fin (d+1) → ℕ, (∑ g,D g ≤ b+(a-3)) ∧
    (∀ g,MarkCount1338 mark g≤D g ∧ 0<D g) ∧
    (t+UnmarkedCount1338 mark≤b) ∧
    (∀ g,t-MarkCount1338 mark g ≤ k*(D g+1))

theorem marked_gale_multi1338 {a b d t k R : ℕ}
    (ha : 4≤a) (hdb : d+1≤b) (_htb : t≤b)
    (hR : a*b=R+(L a b+d)) (hc : MultiColourBudget1338 a b d t k) :
    ∃ e : Fin t ↪ Fin R, ∃ Γ : Fin k→Fin t→ℂ,
      ∃ x : Fin R→Fin a→ℂ, ∃ y : Fin R→Fin b→ℂ,
      GaleDirect e Γ x y := by
  obtain ⟨mark,D,hslots,hroom,hbase,hbudget⟩:=hc
  obtain ⟨s,p,r,hr,hcap⟩:=slot_colour_multi1338 (by omega : 0<d+1) mark D hslots hroom hbase hbudget
  obtain ⟨Γ,x,y,hxy⟩:=gale_of_slots1302 s p r hcap
  let eR : Fin R ≃ Label p r := Fintype.equivOfCardEq (by
    rw [label_card p r hr,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have he : (a-3)*(b-1)+a+3*b=a*b+3 := by
      calc
        _ = (a-3)*(b-1)+((a-3)+3)+3*((b-1)+1) := by
          rw [Nat.sub_add_cancel (by omega : 3≤a),Nat.sub_add_cancel (by omega : 1≤b)]
        _ = ((a-3)+3)*((b-1)+1)+3 := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 3≤a),Nat.sub_add_cancel (by omega : 1≤b)]
    unfold L at hR
    omega)
  let eA : Fin a ≃ Row (Fin (a-3)) := Fintype.equivOfCardEq (by
    simp only [Row,Fintype.card_option,Fintype.card_fin]
    omega)
  let sel : Fin t ↪ Fin R := (labelMarks s p r).trans eR.symm.toEmbedding
  exact ⟨sel,Γ,fun p j=>x (eR p) (eA j),fun p j=>y (eR p) j,
    gale_relabel eA (Equiv.refl _) eR hxy⟩

/-- Actual variable-length period output. Only integer slot and row budgets
remain; the colour charts, common raw open, physical marks and Gale map are
all supplied by the above construction and the accepted period consumer. -/
theorem strict_grid_multi_colour_period1338 {a b c d q : ℕ}
    (hs : Strict a b c) (hE : deficit a b c=L a b+d) (hdb : d+1≤b)
    (w k : Fin q→ℕ) (hw : ∑ t,w t=expected a b c)
    (hk : (∑ t,k t)+c=expected a b c)
    (hc : ∀ t,w t≤b ∧ MultiColourBudget1338 a b d (w t) (k t)) :
    GridSpan a b c (expected a b c) := by
  classical
  have ha := hs.first
  have hb := hs.ordered₁
  have hR : a*b=expected a b c+(L a b+d) := by
    unfold deficit at hE
    unfold L at hE ⊢
    omega
  have hloc (t : Fin q) :
      ∃ e : Fin (w t) ↪ Fin (expected a b c),
      ∃ Γ : Fin (k t) → Fin (w t) → ℂ,
      ∃ x : Fin (expected a b c)→Fin a→ℂ,
      ∃ y : Fin (expected a b c)→Fin b→ℂ,
      GaleDirect e Γ x y :=
    marked_gale_multi1338 hs.first hdb (hc t).1 hR (hc t).2
  choose e Γ x y hg using hloc
  exact grid_of_gale_variable_period1225 w k hw hk e Γ (fun t=>⟨x t,y t,hg t⟩)

#print axioms marked_gale_multi1338
#print axioms strict_grid_multi_colour_period1338
end RectangularH3.AxisGraph
