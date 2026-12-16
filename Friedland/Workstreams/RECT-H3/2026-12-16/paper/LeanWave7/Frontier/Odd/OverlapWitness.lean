import ReadProbes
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

abbrev Duplicated (x y : ℕ) := (Fin 2 × Stamps x y) ⊕ Unit

def inThree (i : Fin 2) : Fin 3 := Fin.castLE (by decide : 2 ≤ 3) i

def overlapLabel : Duplicated x y → AppLabels (oldModel D hx hy hn g)
  | .inl (i,p) => .inl (.inl (D.moved hd (inThree i) p))
  | .inr _ => .inl (.inl (D.alt hd 2))

def overlapCharge (i : Fin 2) : Duplicated x y → ℂ
  | .inl (j,_) => if j=i then 1 else 0
  | .inr _ => 1

private theorem overlap_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (i : Fin 2) (F : Duplicated x y → V) :
    ∑ t, overlapCharge i t • F t = (∑ p, F (.inl (i,p))) + F (.inr ()) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp [overlapCharge]
    · intro j _ hj; simp [overlapCharge,hj]
    · simp
  · simp [overlapCharge]

private def pivotOnly {V : Type*} [Zero V] (u : V) (p : Stamps x y) : V :=
  if p = GroupSizes.switch x y then u else 0

private theorem pivot_sum {V : Type*} [AddCommMonoid V] (u : V) :
    ∑ p : Stamps x y, pivotOnly u p = u := by simp [pivotOnly]

theorem old_eq_zero (hg : ∀ j : D.Cols, g (.inr j) ≠ 0) (s : Fin 3)
    (p : Stamps x y) (F : Bilin D.Cols n)
    (hF : (oldModel D hx hy hn g).MarkAnn (D.moved hd s p) F)
    (hf : ∀ l, stampReads D hx hy F (p,l) = 0) : F = 0 := by
  have hr (j : D.Cols) : R F j = 0 := by
    rw [R_expand D hx hy hd hn hg s p F hF]
    simp [hf]
  exact ext_zero hF hr (fun j => by rw [Q_weight D hx hy hd hn s p F hF,hr,mul_zero])

theorem extra_eq_zero {Z : TwoReadout (oldModel D hx hy hn g)} {j : D.Cols}
    {F : AppForm D.Cols n} (hF : Ann Z.pairX Z.pairY (.inl (.inl j)) F)
    (hb : base F = 0) : F = 0 := by
  have hw (w : D.Cols → ℂ) : TwoReadout.read w F = 0 := by
    simp [TwoReadout.read,hb,R]
  have hg : top F (oldModel D hx hy hn g).g = 0 := by
    simpa only [hw,ite_self,add_zero] using top_graph hF
  funext k a
  rcases a with a|a
  · exact congrFun (congrFun hb k) a
  · cases a
    change top F k = 0
    rw [top_decompose hF, top_p hF,top_q hF,hw,hw,hg]
    simp

theorem actual_overlap (hg : ∀ j : D.Cols, g (.inr j) ≠ 0)
    (hRank : ∀ t, Function.Injective (((swapped D hx hy hd t).selectedM.map
      (MvPolynomial.eval g))).mulVec) :
    ∃ Z : TwoReadout (oldModel D hx hy hn g),
      Gale.GaleDirect (overlapLabel D hx hy hd hn (g := g)) overlapCharge Z.pairX Z.pairY := by
  classical
  let M := oldModel D hx hy hn g
  let E (t : Fin 3) : Coeff (Stamps x y) ≃ₗ[ℂ] (SharedCodes D hx hy → ℂ) :=
    (swapped D hx hy hd t).coeffIso (D.chosenBoth hx hy) g (hRank t)
  have hAgree (i : Fin 2) (u : Coeff (Stamps x y)) (h : exclusive (GroupSizes.switch x y) u=0) :
      E (inThree i) u = E 2 u := common_coefficient D hx hy hd g (inThree i) 2 u h
  let L (i : Fin 2) : Two →ₗ[ℂ] ℂ :=
    probe (GroupSizes.switch x y) (E (inThree i)) (E 2) (hAgree i) i
  let Z := extPair D hx hy hd hn (g := g) L
  refine ⟨Z,?_⟩
  intro F hF hSum
  let Fu (i : Fin 2) (p : Stamps x y) := base (F (.inl (i,p)))
  let z := F (.inr ())
  let Y (i : Fin 2) (p : Slots x y) := stampReads D hx hy (Fu i p.1) p
  let v (l : Fin 2) := stampReads D hx hy (base z) (GroupSizes.switch x y,l)
  have hmark (i : Fin 2) (p : Stamps x y) :
      Ann Z.pairX Z.pairY (.inl (.inl (D.moved hd (inThree i) p))) (F (.inl (i,p))) :=
    hF (.inl (i,p))
  have hPivot : Ann Z.pairX Z.pairY (.inl (.inl (D.alt hd 2))) z := hF (.inr ())
  have hB (i : Fin 2) (p : Stamps x y) : M.MarkAnn (D.moved hd (inThree i) p) (Fu i p) :=
    base_ann (hmark i p)
  have he (i : Fin 2) : (∑ p, F (.inl (i,p)))+z=0 := by
    rw [← overlap_sum i F]
    funext j k
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hSum i j k
  have heCode (i : Fin 2) :
      (∑ p, formCode D hx hy hn (Fu i p)) + formCode D hx hy hn (base z) = 0 := by
    funext q
    rcases q with ⟨j,l|l⟩|o
    ·
      simpa only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply,formCode,Sum.elim_inl,
        Option.elim_none,R,base,Fu] using congrFun (congrFun (he i) (D.rep hx hy j)) (.inl (Γ 0))
    ·
      simpa only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply,formCode,Sum.elim_inl,
        Option.elim_some,Q,base,Fu] using congrFun (congrFun (he i) ⟨j,l⟩) (.inl (Γ 2))
    ·
      simpa only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply,formCode,Sum.elim_inr,
        base,Fu] using congrFun (congrFun (he i) (D.rep hx hy 0))
        (.inl (extra ((omittedEquiv D hx hy hn).symm o)))
  let Fp (p : Stamps x y) := pivotOnly (base z) p
  have hFp (p : Stamps x y) : M.MarkAnn (D.moved hd 2 p) (Fp p) := by
    by_cases hp : p = GroupSizes.switch x y
    · subst p
      rw [D.moved_switch hd,show Fp (GroupSizes.switch x y) = base z by simp [Fp,pivotOnly]]
      exact base_ann hPivot
    · change Ann M.X M.Y _ (Fp p)
      rw [show Fp p=0 by simp [Fp,pivotOnly,hp]]
      exact ann_zero _ _ _
  have hpCode : E 2 (single (GroupSizes.switch x y) v) = formCode D hx hy hn (base z) := by
    have ht : (fun p : Slots x y => stampReads D hx hy (Fp p.1) p) =
        single (GroupSizes.switch x y) v := by
      funext ⟨p,l⟩
      by_cases hp : p = GroupSizes.switch x y
      · subst p
        simp [Fp,pivotOnly,v,single]
      · simp [Fp,pivotOnly,v,single,stampReads,R,hp]
    have hs := codes_sum D hx hy hd hn hg 2 Fp hFp
    rw [ht] at hs
    refine hs.trans ?_
    have hf (p : Stamps x y) : formCode D hx hy hn (Fp p) =
        pivotOnly (formCode D hx hy hn (base z)) p := by
      by_cases hp : p = GroupSizes.switch x y
      · simp [Fp,pivotOnly,hp]
      · simp [Fp,pivotOnly,hp]
        funext q
        rcases q with ⟨i,j|j⟩|q <;> rfl
    simp only [hf,pivot_sum]
  have hPair (i : Fin 2) : E (inThree i) (Y i) + E 2 (single (GroupSizes.switch x y) v) = 0 := by
    rw [show E (inThree i) (Y i) = ∑ p, formCode D hx hy hn (Fu i p) from
      codes_sum D hx hy hd hn hg (inThree i) (Fu i) (hB i), hpCode]
    exact heCode i
  have htPivot : top z M.g = 0 := by
    have h2 (i : Fin 2) : D.alt hd 2 ≠ D.alt hd (inThree i) := by
      intro eq
      have ht := congrArg Fin.val (D.alt_inj hd eq)
      have hi := i.isLt
      change 2 = i.val at ht
      omega
    exact double_val_zero D hx hy hd hn L _ (h2 0) (h2 1) _ hPivot
  have htMode (i : Fin 2) :
      (∑ p, top (F (.inl (i,p))) M.g) =
        L i (exclusive (GroupSizes.switch x y) (Y i)) := by
    rw [Finset.sum_eq_single (GroupSizes.switch x y)]
    · have hh := hmark i (GroupSizes.switch x y)
      rw [D.moved_switch hd] at hh
      exact double_val_probe D hx hy hd hn L i _ hh
    · intro p _ hp
      have hA (j : Fin 3) : D.moved hd (inThree i) p ≠ D.alt hd j := by
        rw [D.moved_off_switch hd _ hp]
        exact fun eq => hp (D.selected_eq_alt hd eq)
      exact double_val_zero D hx hy hd hn L _ (hA 0) (hA 1) _ (hmark i p)
    · simp
  have hv : v = 0 := by
    funext i
    have hh : (∑ p, top (F (.inl (i,p))) M.g) + top z M.g = 0 := by
      simpa only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply,top] using
        congrFun (congrFun (he i) M.g) (.inr ())
    rw [htMode i,htPivot,add_zero] at hh
    have hq := probe_apply (GroupSizes.switch x y) (E (inThree i)) (E 2) (hAgree i)
      (Y i) v i (hPair i)
    change L i (exclusive (GroupSizes.switch x y) (Y i)) = -v i at hq
    exact neg_eq_zero.mp (hq.symm.trans hh)
  have hY (i : Fin 2) : Y i = 0 := by
    apply (E (inThree i)).injective
    have hh := hPair i
    have hz : single (GroupSizes.switch x y) v = 0 := by rw [hv,map_zero]
    simpa only [hz,map_zero,add_zero] using hh
  rintro (⟨i,p⟩|⟨⟩)
  · apply extra_eq_zero D hx hy hn (hmark i p)
    apply old_eq_zero D hx hy hd hn hg (inThree i) p _ (hB i p)
    intro l; exact congrFun (hY i) (p,l)
  · apply extra_eq_zero D hx hy hn hPivot
    apply old_eq_zero D hx hy hd hn hg 2 (GroupSizes.switch x y)
    · rw [D.moved_switch hd]
      exact base_ann hPivot
    · intro l; exact congrFun hv l

#print axioms actual_overlap
end
end RectangularH3.Four.SwapChart
