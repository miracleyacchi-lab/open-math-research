import SwapIso
import FourBuild

/-! One actual radial pair list realizes all three checked charts. Only
the marked exclusive changes; omitted coefficient readouts stay fixed. -/
namespace RectangularH3.Four.SwapChart
open Model Nodal MvPolynomial
noncomputable section

variable {x y b n : ℕ} (D : GroupSizes x y b)
variable (hx : 0 < x) (hy : 0 < y) (hd : 3 ≤ D.dim 1)

abbrev zeroChart := swapped D hx hy hd 0
abbrev Omitted := (zeroChart D hx hy hd).Missing
abbrev SharedCodes := (zeroChart D hx hy hd).Codes

theorem cardOmitted : Fintype.card (Omitted D hx hy hd) = 2*(x+y+2)-(b+4) := by
  change Fintype.card (↥((Set.range (zeroChart D hx hy hd).chosen)ᶜ) : Type) = _
  rw [Fintype.card_compl_set,Fintype.card_range,D.cardChecked,cardSlots]

variable (hn : n = 2*(x+y+2)-(b+4))

def omittedEquiv : Fin n ≃ Omitted D hx hy hd :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,cardOmitted,hn])

abbrev omitted (l : Fin n) : Slots x y := (omittedEquiv D hx hy hd hn l).val

theorem omitted_ne_anchor (l : Fin n) : (omitted D hx hy hd hn l).1 ≠ GroupSizes.anchor x y := by
  intro h
  let p := omittedEquiv D hx hy hd hn l
  have he : p.val = GroupSizes.anchorSlot x y p.val.2 := Prod.ext h rfl
  exact p.property (he ▸ D.anchor_chosenBoth hx hy p.val.2)

theorem omitted_ne_switch (l : Fin n) : (omitted D hx hy hd hn l).1 ≠ GroupSizes.switch x y := by
  intro h
  let p := omittedEquiv D hx hy hd hn l
  have he : p.val = GroupSizes.switchSlot x y p.val.2 := Prod.ext h rfl
  exact p.property (he ▸ D.switch_chosen hx hy p.val.2)

def rowVector (l : Fin n) (j : D.Cols) : ℂ :=
  unit (D.rep hx hy (slotTarget (omitted D hx hy hd hn l))) j -
    unit (D.selected (omitted D hx hy hd hn l).1) j

def rowSupport (l : Fin n) : Off (D.rep hx hy 0) :=
  ⟨D.selected (omitted D hx hy hd hn l).1, fun eq => omitted_ne_anchor D hx hy hd hn l
    (D.selected.injective (eq.trans (D.selected_anchor hx hy).symm))⟩

theorem row_sum (l : Fin n) : ∑ j, rowVector D hx hy hd hn l j = 0 := by
  simp [rowVector,unit,Finset.sum_sub_distrib]

theorem row_support_ne (l : Fin n) :
    rowVector D hx hy hd hn l (rowSupport D hx hy hd hn l).val ≠ 0 := by
  have hh : D.selected (omitted D hx hy hd hn l).1 ≠
      D.rep hx hy (slotTarget (omitted D hx hy hd hn l)) := by
    intro eq
    have he : (omitted D hx hy hd hn l).1.1 = slotTarget (omitted D hx hy hd hn l) :=
      congrArg Sigma.fst eq
    exact target_ne _ _ he.symm
  simp [rowVector,rowSupport,unit,hh]

def oldModel (g : D.Vars → ℂ) : Model D.Cols n where
  grp := Sigma.fst
  rep := D.rep hx hy
  hrep := fun _ => rfl
  w := fun j => g (.inl j)
  v := D.node
  hvinj := D.node_injective
  theta := fun j => chartTheta j.1 (g (.inr j))
  htheta := by
    change chartTheta 1 (g (.inr (D.rep hx hy 1))) ≠ 1
    simp [chartTheta]
  support := rowSupport D hx hy hd hn
  omega := rowVector D hx hy hd hn
  hsum := row_sum D hx hy hd hn
  hω := row_support_ne D hx hy hd hn

def stampReads (F : Bilin D.Cols n) (p : Slots x y) : ℂ :=
  R F (D.rep hx hy (slotTarget p))

def formCode (F : Bilin D.Cols n) (k : SharedCodes D hx hy hd) : ℂ :=
  k.elim (fun a => a.2.elim (R F (D.rep hx hy a.1)) (fun j => Q F ⟨a.1,j⟩))
    (fun o => F (D.rep hx hy 0) (extra ((omittedEquiv D hx hy hd hn).symm o)))

variable {g : D.Vars → ℂ}
variable (hg : ∀ j : D.Cols, g (.inr j) ≠ 0)
variable (s : Fin 3)

theorem R_expand (p : Stamps x y) (F : Bilin D.Cols n)
    (hF : (oldModel D hx hy hd hn g).MarkAnn (D.moved hd s p) F) (j : D.Cols) :
    R F j = ∑ l : Fin 2, rCoef p.1 (g (.inr (D.moved hd s p))) l j.1 *
      stampReads D hx hy F (p,l) := by
  let w (z : Fin 4) := R F (D.rep hx hy z)
  have hi : R F (D.moved hd s p) = 0 := marked_vanish hF (Γ 0)
  have h0 : w (D.moved hd s p).1 = 0 := (radial_R hF (D.moved hd s p)).symm.trans hi
  have h1 : w 1 = chartTheta (D.moved hd s p).1 (g (.inr (D.moved hd s p))) * w 0 :=
    marked_R_anchor hF
  have he := rCoef_expand (D.moved hd s p).1 w _ (hg (D.moved hd s p)) h0 h1 j.1
  simp_rw [D.moved_color hd s p] at he
  exact (radial_R hF j).trans he

theorem Q_weight (p : Stamps x y) (F : Bilin D.Cols n)
    (hF : (oldModel D hx hy hd hn g).MarkAnn (D.moved hd s p) F) (j : D.Cols) :
    Q F j = D.weight (fun z => g (.inl z)) (D.moved hd s p) j * R F j := by
  by_cases hj : j = D.moved hd s p
  · subst j
    have hq : Q F (D.moved hd s p) = 0 := marked_vanish hF (Γ 2)
    simp [GroupSizes.weight,hq]
  · simpa [GroupSizes.weight,div_eq_mul_inv,oldModel] using marked_Q hF j hj

theorem sum_base_code (F : Stamps x y → Bilin D.Cols n)
    (hF : ∀ p, (oldModel D hx hy hd hn g).MarkAnn (D.moved hd s p) (F p))
    (a : D.Checked) :
    (((swapped D hx hy hd s).basisM).map (eval g)).mulVec
      (fun p => stampReads D hx hy (F p.1) p) a =
      ∑ p, formCode D hx hy hd hn (F p) (.inl a) := by
  let P := swapped D hx hy hd s
  have harg : Sum.elim (fun z : Fin 4 => g (.inl z)) (fun j : D.Cols => g (.inr j)) = g := by
    funext z; cases z <;> rfl
  change (∑ p : Slots x y, eval g (P.basisM a p)*stampReads D hx hy (F p.1) p) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro p _
  have hb (l : Fin 2) := P.basis_eval (fun z => g (.inl z)) (fun j => g (.inr j)) a (p,l)
  simp only [harg] at hb
  simp only [hb]
  rcases a with ⟨z,j|j⟩
  · exact (R_expand D hx hy hd hn hg s p (F p) (hF p) (D.rep hx hy z)).symm
  · change _ = Q (F p) ⟨z,j⟩
    rw [Q_weight D hx hy hd hn s p (F p) (hF p), R_expand D hx hy hd hn hg s p (F p) (hF p),
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)

theorem sum_extra_code (F : Stamps x y → Bilin D.Cols n)
    (hF : ∀ p, (oldModel D hx hy hd hn g).MarkAnn (D.moved hd s p) (F p))
    (o : Omitted D hx hy hd) :
    stampReads D hx hy (F o.val.1) o.val = ∑ p, formCode D hx hy hd hn (F p) (.inr o) := by
  let l := (omittedEquiv D hx hy hd hn).symm o
  have ho : omitted D hx hy hd hn l = o.val :=
    congrArg Subtype.val ((omittedEquiv D hx hy hd hn).apply_symm_apply o)
  let M := oldModel D hx hy hd hn g
  have hm : D.moved hd s o.val.1 = (M.support l).val := by
    change D.moved hd s o.val.1 = D.selected (omitted D hx hy hd hn l).1
    rw [ho,D.moved_off_switch hd s]
    intro hh
    exact omitted_ne_switch D hx hy hd hn l (ho.symm ▸ hh)
  have hr (p : Stamps x y) : formCode D hx hy hd hn (F p) (.inr o) =
      if p = o.val.1 then readω M l (F p) else 0 := by
    have hq := extra_mark (hF p) l
    have he : D.moved hd s p = (M.support l).val ↔ p = o.val.1 :=
      hm ▸ (D.moved hd s).injective.eq_iff
    simpa only [he] using hq
  simp only [hr,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have H := marked_vanish (hF o.val.1) (Γ 0)
  change R (F o.val.1) (D.moved hd s o.val.1) = 0 at H
  rw [hm] at H
  change R (F o.val.1) (D.selected (omitted D hx hy hd hn l).1) = 0 at H
  simp only [readω,oldModel,rowVector,sub_mul,Finset.sum_sub_distrib,unit,ite_mul,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,H,sub_zero,ho]
  rfl

theorem codes_sum (F : Stamps x y → Bilin D.Cols n)
    (hF : ∀ p, (oldModel D hx hy hd hn g).MarkAnn (D.moved hd s p) (F p)) :
    (swapped D hx hy hd s).coeffMap g (fun p => stampReads D hx hy (F p.1) p) =
      ∑ p, formCode D hx hy hd hn (F p) := by
  funext k
  rw [Finset.sum_apply]
  rcases k with a|o
  · exact sum_base_code D hx hy hd hn hg s F hF a
  · exact sum_extra_code D hx hy hd hn s F hF o

#print axioms codes_sum
end
end RectangularH3.Four.SwapChart
