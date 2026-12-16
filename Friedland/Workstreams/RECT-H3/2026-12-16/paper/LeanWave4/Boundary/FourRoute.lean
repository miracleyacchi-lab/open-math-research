import FourCounts
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Card

/-! Canonical axis partition and actual selected coefficient positions.
The two coefficients at the anchor are enrolled among the checked columns. -/
namespace RectangularH3.Four
noncomputable section

namespace GroupSizes

variable {x y b : ℕ}
variable (D : GroupSizes x y b)

abbrev Cols := Σ z : Fin 4, Fin (D.dim z)
abbrev Tests (z : Fin 4) := Option (Fin (D.dim z))
abbrev Checked := Σ z : Fin 4, D.Tests z

theorem cardCols : Fintype.card D.Cols = b := by
  simpa [Cols,Fintype.card_sigma] using D.hsum

theorem cardChecked : Fintype.card D.Checked = b+4 := by
  change Fintype.card (Σ z : Fin 4, D.Tests z) = _
  rw [Fintype.card_sigma]
  simp only [Tests,Fintype.card_option, Fintype.card_fin,Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [D.hsum]
  rfl

private theorem dim_pos (z : Fin 4) (hx : 0 < x) (hy : 0 < y) : 0 < D.dim z := by
  have hh : 0 < marks x y z := by fin_cases z <;> simp [marks,hx,hy]
  exact hh.trans_le (D.hmin z)

def rep (hx : 0 < x) (hy : 0 < y) (z : Fin 4) : D.Cols := ⟨z,⟨0,dim_pos D z hx hy⟩⟩

def selected : Stamps x y ↪ D.Cols :=
  ⟨fun ⟨z,k⟩ => ⟨z,Fin.castLE (D.hmin z) k⟩, by
    intro ⟨j,k⟩ ⟨j',k'⟩ he
    have hj : j = j' := congrArg Sigma.fst he
    subst j'
    have hk : Fin.castLE (D.hmin j) k = Fin.castLE (D.hmin j) k' := by
      exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
    exact congrArg (Sigma.mk j) ((Fin.castLEEmb (D.hmin j)).injective hk)⟩

def anchor (x y : ℕ) : Stamps x y := ⟨0,⟨0,by simp [marks]⟩⟩

def anchorSlot (x y : ℕ) (i : Fin 2) : Slots x y := (anchor x y,i)

theorem selected_anchor (hx : 0 < x) (hy : 0 < y) :
    D.selected (anchor x y) = D.rep hx hy 0 := rfl

private def picks0 (z : Fin 4) : D.Tests z ↪ Receives x y z :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [cardTarget]
    simpa only [Tests,Fintype.card_option,Fintype.card_fin] using D.hmax z))

def picks (z : Fin 4) : D.Tests z ↪ Receives x y z :=
  let f := picks0 D z
  if h : z = 2 then
    f.trans (Equiv.swap (f none) ⟨anchorSlot x y 0,h.symm⟩).toEmbedding
  else if h : z = 3 then
    f.trans (Equiv.swap (f none) ⟨anchorSlot x y 1,h.symm⟩).toEmbedding
  else f

def chosen : D.Checked ↪ Slots x y where
  toFun a := (D.picks a.1 a.2).val
  inj' := by
    intro ⟨k,i⟩ ⟨l,j⟩ he
    have hk : k = l := ((D.picks k i).property.symm.trans (congrArg slotTarget he)).trans
      (D.picks l j).property
    subst l
    exact congrArg (Sigma.mk k) ((D.picks k).injective (Subtype.ext he))

theorem anchor_chosen (i : Fin 2) : anchorSlot x y i ∈ Set.range D.chosen := by
  fin_cases i
  · refine ⟨⟨2,none⟩,?_⟩
    change (D.picks 2 none).val = _
    simp [picks,Function.Embedding.trans_apply]
  · refine ⟨⟨3,none⟩,?_⟩
    change (D.picks 3 none).val = _
    simp [picks,Function.Embedding.trans_apply, show (3:Fin 4) ≠ 2 by decide]

theorem slot_mark_injective (z : Fin 4) :
    Function.Injective (fun j : D.Tests z => (D.picks z j).val.1) := by
  intro i j h
  let p := D.picks z i
  let q := D.picks z j
  have hp : target p.val.1.1 p.val.2 = z := p.property
  have hq : target q.val.1.1 q.val.2 = z := q.property
  have ht : target p.val.1.1 p.val.2 = target p.val.1.1 q.val.2 := by
    have h' : p.val.1.1 = q.val.1.1 := congrArg Sigma.fst h
    rw [hp,h',hq]
  exact (D.picks z).injective (Subtype.ext (Prod.ext h (target_inj _ ht)))

theorem slot_mark_ne_col (z : Fin 4) (j : D.Tests z) (i : Fin (D.dim z)) :
    D.selected (D.picks z j).val.1 ≠ (⟨z,i⟩ : D.Cols) := by
  intro h
  have he : (D.picks z j).val.1.1 = z := congrArg Sigma.fst h
  exact target_ne _ _ ((D.picks z j).property.trans he.symm)

end GroupSizes
end
end RectangularH3.Four
