import ReadProbes
import OverlapCodes
import GaleCells

/-! A checked actual overlapping two-relation witness. The two independent
pivot probes are imposed in one and the same new first-factor row. -/
namespace RectangularH3.Four.SwapChart
open Model Nodal TwoReadout
noncomputable section

variable {x y b n : ℕ} (D : GroupSizes x y b)
variable (hx : 0 < x) (hy : 0 < y) (hd : 3 ≤ D.dim 1)
variable (hn : n = 2*(x+y+2)-(b+4))
variable {g : D.Vars → ℂ}

def overlapLabel : Overlap x y ↪ AppLabels (oldModel D hx hy hd hn g) where
  toFun p := .inl (.inl (p.elim (D.alt hd) (fun q => D.selected q.val)))
  inj' := by
    intro p q hpq
    have hh := Sum.inl.inj (Sum.inl.inj hpq)
    rcases p with p|p <;> rcases q with q|q
    · exact congrArg Sum.inl (D.alt_inj hd hh)
    · exact (q.property (D.selected_eq_alt hd hh.symm)).elim
    · exact (p.property (D.selected_eq_alt hd hh)).elim
    · exact congrArg Sum.inr (Subtype.ext (D.selected.injective hh))

theorem label_splice (t : Fin 3) (p : Stamps x y) :
    overlapLabel D hx hy hd hn (g := g) (splice t p) = .inl (.inl (D.moved hd t p)) := by
  by_cases h : p = GroupSizes.switch x y
  · subst p
    simp [splice,overlapLabel,D.moved_switch]
  · simp [splice,overlapLabel,h,D.moved_off_switch hd t h]

theorem old_eq_zero (hg : ∀ j : D.Cols, g (.inr j) ≠ 0) (s : Fin 3)
    (p : Stamps x y) (F : Bilin D.Cols n)
    (hF : (oldModel D hx hy hd hn g).MarkAnn (D.moved hd s p) F)
    (hf : ∀ l, stampReads D hx hy F (p,l) = 0) : F = 0 := by
  have hr (j : D.Cols) : R F j = 0 := by
    rw [R_expand D hx hy hd hn hg s p F hF]
    simp [hf]
  exact ext_zero hF hr (fun j => by rw [Q_weight D hx hy hd hn s p F hF,hr,mul_zero])

theorem extra_eq_zero {Z : TwoReadout (oldModel D hx hy hd hn g)} {j : D.Cols}
    {F : AppForm D.Cols n} (hF : Ann Z.pairX Z.pairY (.inl (.inl j)) F)
    (hb : base F = 0) : F = 0 := by
  have hw (w : D.Cols → ℂ) : read w F = 0 := by
    simp [read,hb]
  have hg := top_graph hF
  rw [hw,hw,ite_self,ite_self,add_zero] at hg
  funext k a
  rcases a with a|a
  · exact congrFun (congrFun hb k) a
  · cases a
    change top F k = 0
    rw [top_decompose hF, top_p hF,top_q hF,hw,hw,hg,sub_zero,sub_self,ite_self,ite_self]
    ring

theorem actual_overlap (hg : ∀ j : D.Cols, g (.inr j) ≠ 0)
    (hRank : ∀ t, Function.Injective (((swapped D hx hy hd t).selectedM.map
      (MvPolynomial.eval g))).mulVec) :
    ∃ Z : TwoReadout (oldModel D hx hy hd hn g),
      Gale.GaleDirect (overlapLabel D hx hy hd hn (g := g)) charge Z.pairX Z.pairY := by
  classical
  let M := oldModel D hx hy hd hn g
  let E (t : Fin 3) : Coeff (Stamps x y) ≃ₗ[ℂ] (SharedCodes D hx hy → ℂ) :=
    (swapped D hx hy hd t).coeffIso (D.chosenBoth hx hy) g (hRank t)
  let i3 (i : Fin 2) : Fin 3 := Fin.castLE (by decide : 2 ≤ 3) i
  have hAgree (i : Fin 2) (u : Coeff (Stamps x y)) (h : exclusive (GroupSizes.switch x y) u=0) :
      E (i3 i) u = E 2 u := common_coefficient D hx hy hd g (i3 i) 2 u h
  let L (i : Fin 2) : Two →ₗ[ℂ] ℂ :=
    probe (GroupSizes.switch x y) (E (i3 i)) (E 2) (hAgree i) i
  let Z := extPair D hx hy hd hn (g := g) L
  refine ⟨Z,?_⟩
  intro F hF hSum
  let Fu (s : Fin 3) (p : Stamps x y) := base (F (splice s p))
  let z := F (.inl 2)
  let Y (s : Fin 3) (p : Slots x y) := stampReads D hx hy (Fu s p.1) p
  let v (l : Fin 2) := stampReads D hx hy (base z) (GroupSizes.switch x y,l)
  have hmark (s : Fin 3) (p : Stamps x y) :
      Ann Z.pairX Z.pairY (.inl (.inl (D.moved hd s p))) (F (splice s p)) :=
    (label_splice D hx hy hd hn s p) ▸ hF (splice s p)
  have hB (s : Fin 3) (p : Stamps x y) : M.MarkAnn (D.moved hd s p) (Fu s p) :=
    base_ann (hmark s p)
  have he (i : Fin 2) : (∑ p, F (splice (i3 i) p))+z=0 := by
    rw [← charge_sum i F]
    funext j k
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hSum i j k
  have heCode (i : Fin 2) :
      (∑ p, formCode D hx hy hd hn (Fu (i3 i) p)) + formCode D hx hy hd hn (base z) = 0 := by
    funext q
    rcases q with ⟨j,l|l⟩|o
    · simpa only [Pi.add_apply,Finset.sum_apply] using congrFun (congrFun (he i) (D.rep hx hy j)) (.inl (Γ 0))
    · simpa only [Pi.add_apply,Finset.sum_apply] using congrFun (congrFun (he i) ⟨j,l⟩) (.inl (Γ 2))
    · simpa only [Pi.add_apply,Finset.sum_apply] using congrFun (congrFun (he i) (D.rep hx hy 0))
        (.inl (extra ((omittedEquiv D hx hy hd hn).symm o)))
  let Fp (p : Stamps x y) := pivotOnly (base z) p
  have hFp (p : Stamps x y) : M.MarkAnn (D.moved hd 2 p) (Fp p) := by
    by_cases hp : p = GroupSizes.switch x y
    · subst p
      simpa [Fp,pivotOnly,splice,z] using hB 2 (GroupSizes.switch x y)
    · change Ann M.X M.Y _ (Fp p)
      rw [show Fp p=0 by simp [Fp,pivotOnly,hp]]
      exact ann_zero _ _ _
  have hpCode : E 2 (single (GroupSizes.switch x y) v) = formCode D hx hy hd hn (base z) := by
    have ht : (fun p : Slots x y => stampReads D hx hy (Fp p.1) p) =
        single (GroupSizes.switch x y) v := by
      funext p
      apply coeff_pivot (base z) (fun F l => stampReads D hx hy F (GroupSizes.switch x y,l))
      rfl
    have hs := codes_sum D hx hy hd hn hg 2 Fp hFp
    rw [ht] at hs
    refine hs.trans ?_
    have hf (p : Stamps x y) : formCode D hx hy hd hn (Fp p) =
        pivotOnly (formCode D hx hy hd hn (base z)) p := by
      by_cases hp : p = GroupSizes.switch x y
      · simp [Fp,pivotOnly,hp]
      · simp [Fp,pivotOnly,hp]
        funext q
        rcases q with ⟨i,j|j⟩|q <;> rfl
    simp only [hf,pivot_sum]
  have hPair (i : Fin 2) : E (i3 i) (Y (i3 i)) + E 2 (single (GroupSizes.switch x y) v) = 0 := by
    rw [show E (i3 i) (Y (i3 i)) = ∑ p, formCode D hx hy hd hn (Fu (i3 i) p) from
      codes_sum D hx hy hd hn hg (i3 i) (Fu (i3 i)) (hB (i3 i)), hpCode]
    exact heCode i
  have htPivot : top z M.g = 0 := by
    have hh : Ann Z.pairX Z.pairY (.inl (.inl (D.alt hd 2))) z := by
      simpa [overlapLabel,z] using hF (.inl 2)
    have h2 (i : Fin 2) : D.alt hd 2 ≠ D.alt hd (i3 i) := by
      intro eq
      have ht := congrArg Fin.val (D.alt_inj hd eq)
      have hi := i.isLt
      change 2 = i.val at ht
      omega
    simpa [Z,extPair,double,h2 0,h2 1] using top_graph hh
  have htMode (i : Fin 2) :
      (∑ p, top (F (splice (i3 i) p)) M.g) =
        L i (exclusive (GroupSizes.switch x y) (Y (i3 i))) := by
    rw [Finset.sum_eq_single (GroupSizes.switch x y)]
    · let A := F (.inl (i3 i))
      have hh : Ann Z.pairX Z.pairY (.inl (.inl (D.alt hd (i3 i)))) A := by
        simpa [overlapLabel,A] using hF (.inl (i3 i))
      have hp := top_graph hh
      have hb := actual_half_probe D hx hy hd hn (L i) i i A (base_ann hh)
      fin_cases i <;> simpa [splice,Z,extPair,double, A,i3,exclusive,Y,Fu,
        show D.alt hd 0 ≠ D.alt hd 1 from fun h => (by decide : (0:Fin 3) ≠ 1) (D.alt_inj hd h),
        show D.alt hd 1 ≠ D.alt hd 0 from fun h => (by decide : (1:Fin 3) ≠ 0) (D.alt_inj hd h), ← hb] using hp
    · intro p _ hp
      have hh := top_graph (hmark (i3 i) p)
      have hA (j : Fin 3) : D.moved hd (i3 i) p ≠ D.alt hd j := by
        rw [D.moved_off_switch hd _ hp]
        exact fun eq => hp (D.selected_eq_alt hd eq)
      simpa [Z,extPair,double,hA 0,hA 1] using hh
    · simp
  have hv : v = 0 := by
    funext i
    have hh := congrFun (congrFun (he i) M.g) (.inr ())
    change (∑ p, top (F (splice (i3 i) p)) M.g) + top z M.g = 0 at hh
    rw [htMode i,htPivot,add_zero] at hh
    have hq := probe_apply (GroupSizes.switch x y) (E (i3 i)) (E 2) (hAgree i)
      (Y (i3 i)) v i (hPair i)
    change L i (exclusive (GroupSizes.switch x y) (Y (i3 i))) = -v i at hq
    exact neg_eq_zero.mp (hq.symm.trans hh)
  have hy (i : Fin 2) : Y (i3 i) = 0 := by
    apply (E (i3 i)).injective
    have hh := hPair i
    rwa [hv,map_zero,map_zero,add_zero,map_zero] at hh
  have hz0 : z = 0 := by
    have hh : Ann Z.pairX Z.pairY (.inl (.inl (D.alt hd 2))) z := by
      simpa [overlapLabel,z] using hF (.inl 2)
    apply extra_eq_zero D hx hy hd hn hh
    apply old_eq_zero D hx hy hd hn hg 2 (GroupSizes.switch x y)
    · rw [D.moved_switch hd]
      exact base_ann hh
    · intro l; exact congrFun hv l
  have hz1 (i : Fin 2) (p : Stamps x y) : F (splice (i3 i) p) = 0 := by
    apply extra_eq_zero D hx hy hd hn (hmark (i3 i) p)
    apply old_eq_zero D hx hy hd hn hg (i3 i) p _ (hB (i3 i) p)
    intro l; exact congrFun (hy i) (p,l)
  rintro (i|p)
  · fin_cases i
    · simpa [splice,i3] using hz1 0 (GroupSizes.switch x y)
    · simpa [splice,i3] using hz1 1 (GroupSizes.switch x y)
    · exact hz0
  · simpa [splice,p.property] using hz1 0 p.val

#print axioms actual_overlap
end
end RectangularH3.Four.SwapChart
