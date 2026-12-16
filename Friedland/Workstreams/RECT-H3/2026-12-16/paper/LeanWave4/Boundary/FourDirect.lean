import FourBuild

/-! Joint annihilator test on the original radial/tangent equations. The
chosen square block and the extra rows exhaust disjoint coefficient slots;
no arbitrary choice of a basis for a moving kernel is assumed. -/
namespace RectangularH3.Four.GroupSizes
open Model Nodal MvPolynomial
noncomputable section

variable {x y b n : ℕ} (D : GroupSizes x y b)
variable (hx : 0 < x) (hy : 0 < y) (hn : n = 2*(x+y+2)-(b+4))
variable {g : D.Vars → ℂ}

abbrev readSlot (a : Slots x y) (F : Bilin D.Cols n) :=
  R F (D.rep hx hy (slotTarget a))

theorem radial_read (hg : ∀ j : D.Cols, g (.inr j) ≠ 0)
    (p : Stamps x y) (F : Bilin D.Cols n)
    (hF : (D.model hx hy hn g).MarkAnn (D.selected p) F) (j : D.Cols) :
    R F j = ∑ l : Fin 2, rCoef p.1 (g (.inr (D.selected p))) l j.1 *
      D.readSlot hx hy (p,l) F := by
  let w (z : Fin 4) := R F (D.rep hx hy z)
  have hi : R F (D.selected p) = 0 := marked_vanish hF (Γ 0)
  have h0 : w p.1 = 0 := (radial_R hF (D.selected p)).symm.trans hi
  have h1 : w 1 = chartTheta p.1 (g (.inr (D.selected p))) * w 0 :=
    marked_R_anchor hF
  exact (radial_R hF j).trans
    (rCoef_expand p.1 w _ (hg (D.selected p)) h0 h1 j.1)

theorem marked_weight (p : Stamps x y) (F : Bilin D.Cols n)
    (hF : (D.model hx hy hn g).MarkAnn (D.selected p) F) (j : D.Cols) :
    Q F j = D.weight (fun z => g (.inl z)) (D.selected p) j * R F j := by
  by_cases hj : j = D.selected p
  · subst j
    have hq : Q F (D.selected p) = 0 := marked_vanish hF (Γ 2)
    simp [weight,hq]
  · simpa [weight,div_eq_mul_inv,model] using marked_Q hF j hj

theorem basis_eval_actual (a : D.Checked) (p : Slots x y) :
    eval g (D.basisM a p) =
      let c := rCoef p.1.1 (g (.inr (D.selected p.1))) p.2 a.1
      a.2.elim c (fun j => c * D.weight (fun z => g (.inl z)) (D.selected p.1) ⟨a.1,j⟩) := by
  have he : Sum.elim (fun z : Fin 4 => g (.inl z)) (fun j : D.Cols => g (.inr j)) = g := by
    funext z
    cases z <;> rfl
  have ht := D.basis_eval (fun z => g (.inl z)) (fun j => g (.inr j)) a p
  rw [he] at ht
  exact ht

theorem basis_expands (hg : ∀ j : D.Cols, g (.inr j) ≠ 0)
    (p : Stamps x y) (F : Bilin D.Cols n)
    (hF : (D.model hx hy hn g).MarkAnn (D.selected p) F) (a : D.Checked) :
    (∑ l : Fin 2, eval g (D.basisM a (p,l)) * D.readSlot hx hy (p,l) F) =
      a.2.elim (R F (D.rep hx hy a.1)) (fun j => Q F ⟨a.1,j⟩) := by
  rcases a with ⟨z,j|j⟩
  · simp only [basis_eval_actual,Option.elim_none]
    exact (D.radial_read hx hy hn hg p F hF (D.rep hx hy z)).symm
  · simp only [basis_eval_actual,Option.elim_some]
    rw [D.marked_weight hx hy hn p F hF, D.radial_read hx hy hn hg p F hF,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem omitted_read
    (p : Stamps x y) (F : Bilin D.Cols n)
    (hF : (D.model hx hy hn g).MarkAnn (D.selected p) F)
    (l : Fin n) (hp : p = (D.omitted hn l).1) :
    readω (D.model hx hy hn g) l F = D.readSlot hx hy (D.omitted hn l) F := by
  have h0 : R F (D.selected p) = 0 := marked_vanish hF (Γ 0)
  have he : (∑ j, (unit (D.rep hx hy (slotTarget (D.omitted hn l))) j -
      unit (D.selected (D.omitted hn l).1) j)*R F j) =
      R F (D.rep hx hy (slotTarget (D.omitted hn l))) - R F (D.selected (D.omitted hn l).1) := by
    simp [unit,sub_mul,Finset.sum_sub_distrib,ite_mul]
  change _ = D.readSlot hx hy (D.omitted hn l) F
  refine he.trans ?_
  rw [← hp,h0,sub_zero]

theorem actual_direct (hg : ∀ j : D.Cols, g (.inr j) ≠ 0)
    (hcheck : Function.Injective ((D.selectedM).map (eval g)).mulVec) :
    let M := D.model hx hy hn g
    Direct (fun p : Stamps x y => Sum.inl (D.selected p)) M.X M.Y := by
  classical
  let M := D.model hx hy hn g
  change Direct (fun p : Stamps x y => Sum.inl (D.selected p)) M.X M.Y
  intro F hF hsum t
  let u (p : Slots x y) := D.readSlot hx hy p (F p.1)
  have homit (l : Fin n) : u (D.omitted hn l) = 0 := by
    let p := D.omitted hn l
    have hp (q : Stamps x y) :
        F q M.g (extra l) = if q = p.1 then readω M l (F q) else 0 := by
      have hq := extra_mark (hF q) l
      have he : D.selected q = (M.support l).val ↔ q = p.1 :=
        D.selected.injective.eq_iff
      simpa only [he] using hq
    have hh := hsum M.g (extra l)
    simp only [hp,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
    exact (D.omitted_read hx hy hn (g := g) p.1 (F p.1) (hF p.1) l rfl).symm.trans hh
  have hc (a : D.Checked) : ((D.basisM).map (eval g)).mulVec u a = 0 := by
    change (∑ p : Slots x y, eval g (D.basisM a p)*u p) = 0
    rw [Fintype.sum_prod_type]
    simp only [u,basis_expands D hx hy hn hg _ _ (hF _)]
    rcases a with ⟨z,j|j⟩
    · exact hsum (D.rep hx hy z) (Γ 0)
    · exact hsum ⟨z,j⟩ (Γ 2)
  have hsv : Function.Surjective (D.omittedEquiv hn) := (D.omittedEquiv hn).surjective
  have hvan (q : Slots x y) (hq : q ∉ Set.range D.chosen) : u q = 0 := by
    obtain ⟨l,hl⟩ := hsv ⟨q,hq⟩
    have he : D.omitted hn l = q := congrArg Subtype.val hl
    exact he ▸ homit l
  have hker : ((D.selectedM).map (eval g)).mulVec (fun i => u (D.chosen i)) = 0 := by
    funext a
    exact (Fintype.sum_of_injective D.chosen D.chosen.injective
      (fun i => eval g (D.selectedM a i)*u (D.chosen i))
      (fun p => eval g (D.basisM a p)*u p)
      (fun p hp => by rw [hvan p hp,mul_zero])
      (fun i => rfl)).trans (hc a)
  have hz (p : Slots x y) : u p = 0 := by
    by_cases hp : p ∈ Set.range D.chosen
    · obtain ⟨i,rfl⟩ := hp
      exact congrFun (hcheck (hker.trans (Matrix.mulVec_zero _).symm)) i
    · exact hvan p hp
  have hr (j : D.Cols) : R (F t) j = 0 := by
    rw [D.radial_read hx hy hn hg t (F t) (hF t)]
    have ht (l : Fin 2) : D.readSlot hx hy (t,l) (F t) = 0 := hz (t,l)
    simp only [ht,mul_zero,Finset.sum_const_zero]
  exact ext_zero (hF t) hr (fun j => by rw [D.marked_weight hx hy hn t (F t) (hF t),hr,mul_zero])

include hx hy hn in
theorem actual_exists :
    ∃ M : Model D.Cols n,
      Direct (fun p : Stamps x y => Sum.inl (D.selected p)) M.X M.Y := by
  obtain ⟨g,hg,hr⟩ := D.chosen_exists
  exact ⟨D.model hx hy hn g, D.actual_direct hx hy hn hg hr⟩

#print axioms actual_exists
end
end RectangularH3.Four.GroupSizes
