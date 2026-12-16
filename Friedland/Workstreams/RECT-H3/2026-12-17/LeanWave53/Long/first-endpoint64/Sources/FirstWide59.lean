import PasteChain59
import LiftControl58
import LargeFirstPrice57
import FlagCuts34

/-! Check every radial against the *same* table used to prescribe
the selected slots. No row is discarded, including zero-cost glue. -/
namespace RectangularH3.FortyEight.Chain58.Sheet
open Module ChainIndex58
noncomputable section
variable {a b r d n h : ℕ} {D : Chain58 a b r d n h}
  {A : Plan59 n h a d} {X : Plan59 n h b d} (W : D.Sheet A X)

theorem scalar_output (i : Scalar n h) (t : Rows n D.m) :
    W.op (Radial25 D.point (D.paired i t)) = W.V i (D.row t)-D.mu i t • W.V i D.zero := by
  rw [paired,D.radialAt]
  change W.op (outer52 (D.scalarX i t) (atom52 (D.scalar i)))=_
  rw [scalarX,outer_sub58,outer_scale58,map_sub,map_smul]
  exact congrArg₂ (fun x y : Q58 b d => x-D.mu i t • y) (W.scalar_value _ i) (W.scalar_value _ i)

theorem selected_zero (i : Scalar n h) :
    W.op (Radial25 D.point (D.selected i))=0 := by
  rw [selected,W.scalar_output]
  change W.V i (D.p i.1)-_ = _
  rw [(W.scalar_ok i).1]
  simp [mu]

theorem private_pay (g : Fin n) (l : Fin d) (j : Fin (h+2)) :
    let v := (Sum.inr (.inl ((g,l),.inl j)) : Labels n h d D.m D.s D.base)
    W.op (outer52 (D.privateX g j) (D.basisCell l j)) ∈ (D.T (D.R v)).map D.F := by
  intro v
  have he : W.Agree g (D.privateX g j) := W.agree_row g _ _
  rw [basisCell,he _ (D.off_cell l j)]
  exact D.swing_pay v (W.S g)

theorem joint_pay (g : Fin n) (l : Fin d) (j : Fin (h+1)) :
    let v := (Sum.inr (.inl ((g,l),.inr j)) : Labels n h d D.m D.s D.base)
    W.op (outer52 (D.jointX g j) (D.basisCell l j.castSucc+D.basisCell l j.succ)) ∈
      (D.T (D.R v)).map D.F := by
  intro v
  have he : W.Agree g (D.jointX g j) := W.agree_row g _ _
  rw [map_add,map_add,basisCell,basisCell,he _ (D.off_cell l _),he _ (D.off_cell l _),
    ← map_add]
  exact D.swing_pay v (W.S g)

theorem glue_pay (g : {g : Fin n // g ≠ D.base}) (l : Fin d) :
    W.op (outer52 (D.glueX g.val) (D.basisCell l (Fin.last (h+1)))) ∈ D.glueImage g l := by
  let j := Fin.last (h+1)
  rw [glueX,outer_sub58,map_sub]
  change W.op (dot58 (D.p g.val) (D.cell l j)) - W.op (dot58 (D.p D.base) (D.cell l j)) ∈ D.glueImage g l
  rw [W.outer_p _ _ (D.off_cell l j),W.outer_p _ _ (D.off_cell l j)]
  exact Submodule.sub_mem _ (D.swing_pay_glue g l _ (W.batch_ok g.val).early g.val)
    (D.swing_pay_glue g l _ (W.batch_ok D.base).early D.base)

theorem spare_pay (s : Fin D.s) (t : Rows n D.m) :
    let v := (Sum.inr (.inr (.inr (.inl (s,t)))) : Labels n h d D.m D.s D.base)
    W.op (dot58 (D.row t) (D.spare s)) ∈ (D.T (D.R v)).map D.F := by
  intro v
  rcases t with (g|g)|l
  · change W.op (dot58 (D.p g) (D.spare s)) ∈ (D.T (D.R v)).map D.F
    rw [W.outer_p _ _ (D.off_spare s)]
    exact D.swing_pay _ (W.S g)
  · change W.op (dot58 (D.q g) (D.spare s)) ∈ (D.T (D.R v)).map D.F
    rw [W.outer_q _ _ (D.off_spare s)]
    exact D.swing_pay _ (W.S g)
  · change W.op (dot58 (D.aux l) (D.spare s)) ∈ (D.T (D.R v)).map D.F
    rw [W.outer_aux _ _ (D.off_spare s)]
    exact Submodule.zero_mem _

theorem paid (l : Fin r) : W.op (Radial25 D.point l) ∈ (D.T l).map D.F := by
  obtain ⟨t,rfl⟩ := D.R.surjective l
  rcases t with ⟨i,t⟩|t
  · change W.op (Radial25 D.point (D.paired i t)) ∈ (D.T (D.paired i t)).map D.F
    rw [W.scalar_output]
    exact (W.scalar_ok i).2.2.2 t
  rw [D.radialAt]
  rcases t with ⟨⟨g,l⟩,j|j⟩|⟨g,l⟩|⟨s,t⟩|⟨t,l,j⟩
  · exact W.private_pay g l j
  · exact W.joint_pay g l j
  · exact W.glue_pay g l
  · exact W.spare_pay s t
  · change W.op (dot58 (D.aux t) (D.cell l j)) ∈ (D.T (D.R (.inr (.inr (.inr (.inr (t,l,j))))))).map D.F
    rw [W.outer_aux _ _ (D.off_cell l j)]
    exact Submodule.zero_mem _

#print axioms selected_zero
#print axioms paid
end
end RectangularH3.FortyEight.Chain58.Sheet

/-! Put the shared-tail construction into the original polynomial
control problem. The projection onto the chain quotient is only a
proof device and does not alter any of the actual labels. -/
namespace RectangularH3.FortyEight.Chain58
open Module ChainIndex58
noncomputable section
variable {a b r d n h : ℕ} (D : Chain58 a b r d n h)

def axis59 (i : Scalar n h) (j : Fin (L a b)) : Test57.Velocity a b :=
  Sum.elim (fun v => (0,atom52 v.val)) (fun v => (atom52 v.val,0)) (D.alphabet i j)

def test : Test57 a b r (n*h) (L a b) where
  owner := ⟨D.selected ∘ labels,D.selected_inj.comp labels.injective⟩
  direction i j := D.axis59 (labels i) j

abbrev idx (i : Scalar n h) : Fin (n*h) := labels.symm i

theorem owner_idx (i : Scalar n h) : D.test.owner (idx i)=D.selected i := by
  change D.selected (labels (labels.symm i))=_
  rw [Equiv.apply_symm_apply]

theorem sample_row (i : Scalar n h) (v : {l : Fin a // l≠D.p i.1}) :
    D.test.sample D.point (idx i) ((D.alphabet i).symm (.inr v)) =
      dot58 v.val (D.scalar i) := by
  rw [Test57.sample,D.owner_idx]
  have he : D.test.direction (idx i) ((D.alphabet i).symm (.inr v))=(atom52 v.val,0) := by
    simp only [test,idx,Equiv.apply_symm_apply]
    simp [axis59]
  rw [he]
  funext l j
  simp [pairMap28,point,selected,paired,colsAt,dot58,outer52]

theorem sample_col (i : Scalar n h) (v : {l : Fin b // l≠D.scalar i}) :
    D.test.sample D.point (idx i) ((D.alphabet i).symm (.inl v)) =
      outer52 (D.selectX i) (atom52 v.val) := by
  rw [Test57.sample,D.owner_idx]
  have he : D.test.direction (idx i) ((D.alphabet i).symm (.inl v))=(0,atom52 v.val) := by
    simp only [test,idx,Equiv.apply_symm_apply]
    simp [axis59]
  rw [he]
  funext l j
  simp [pairMap28,point,selected,paired,D.selected_x,outer52]

theorem reduced : D.test.Reduced58 D.point D.F := by
  intro W
  let A : Plan59 n h a d := fun i t => if ht : t≠D.p i.1 then
    D.K i (W (idx i) ((D.alphabet i).symm (.inr ⟨t,ht⟩))) else 0
  let X : Plan59 n h b d := fun i t => if ht : t≠D.scalar i then
    D.K i (W (idx i) ((D.alphabet i).symm (.inl ⟨t,ht⟩))) else 0
  obtain ⟨U⟩ := D.sheets A X
  refine ⟨U.op,?_,U.paid,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := (labels (n:=n) (h:=h)).symm.surjective j
    rw [show labels.symm i=idx i from rfl,D.owner_idx]
    exact U.selected_zero i
  intro j t
  obtain ⟨i,rfl⟩ := (labels (n:=n) (h:=h)).symm.surjective j
  rw [show labels.symm i=idx i from rfl,D.owner_idx]
  apply D.kernel_K i
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  obtain ⟨v,rfl⟩ := (D.alphabet i).symm.surjective t
  rcases v with v|v
  · rw [D.sample_col,U.other_sample i _ v.property]
    simp only [X,dif_pos v.property]
  · rw [D.sample_row,U.first_sample i _ v.property]
    simp only [A,dif_pos v.property]

theorem generic : Contact.Generic D.test.Control :=
  D.test.open58 D.point D.F D.count D.kernel_F D.reduced

#print axioms reduced
#print axioms generic
end
end RectangularH3.FortyEight.Chain58

/-! Strict H3 on the wide, low first layer by shared-tail controls. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c f : ℕ}

theorem shared_grid59 {n h : ℕ} (hs : Strict a b c)
    (he : deficit a b c=L a b+f)
    (ht₀ : 0<L a b) (hc : 32*L a b≤c) (hn : 0<n) (hA : 2*n+1≤a)
    (hB : n*h+(h+2)*(a-2+f)≤b)
    (hprice : ∀ {M g w H : ℕ}, 0<M → 0<g →
      31*f*w≤32*L a b*g → 31*L a b*H≤32*(L a b+f+2)*M →
      H*(g+w)<(n*h)*M*g) :
    GridSpan a b c (expected a b c) := by
  let t := L a b
  let r := expected a b c
  let d := a-2+f
  have ha := hs.first
  have h₂ : r+(t+f)=a*b := by
    rw [show t+f=deficit a b c from he.symm]
    exact Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have hr : r+(b+d)=a*b := by
    rw [show b+d=t+f by unfold t L;omega]
    exact h₂
  have h₄ := critical34 hs
  have h₅ := slack34 hs
  rw [he] at h₄ h₅
  obtain ⟨D⟩ := chain58 hn hA hB hr
  apply grid_of_complex
  by_contra hfail
  obtain ⟨H,M,w,g,wit⟩ := reverse_charge56 hs hfail (by omega)
  have hm : M+w=t := wit.depth
  have hh : H+w+g=t+f := wit.dim.trans he
  have hp : r*(t+c)+c*H+M*w < (r+(t+f))*c+(r*M+H*w) := by
    rw [h₂,show t+c=a+b+c-2 by unfold t L;omega]
    exact wit.price
  obtain ⟨h₆,h₇⟩ := shifted_price57 (by unfold t;omega : 0<t) hc wit.positive hm hh h₄ h₅ hp
  exact not_lt_of_ge (Test57.bill hs D.test wit D.generic)
    (hprice wit.positive wit.thick h₆ h₇)

theorem first_wide59 (hs : Strict a b c) (ha : 44≤a) (hb : 44*a≤b)
    (he : deficit a b c=L a b+f) (hf : 4≤f) (hd : 10*f≤3*L a b) :
    GridSpan a b c (expected a b c) := by
  have ht : 400≤L a b ∧ L a b≤a+b ∧ b≤L a b := by unfold L;omega
  have h₀ : a-2+f+2=a+f := by omega
  have h₂ : expected a b c+(L a b+f)=a*b := by
    rw [← he]
    exact Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have h₅ := slack34 hs
  rw [he] at h₅
  have hc := batch_scale57 ha hb ht.1 ht.2.1 hd h₂ h₅
  obtain ⟨n,h,hn,_,hA,hB,hprice⟩ := first_batches57 ha hb hf h₀ hd ht.2.1 ht.2.2
  apply shared_grid59 hs he (by omega) hc hn hA hB
  intro M g w H hm hg hw hh
  exact batch_clash57 ht.1 hf hd hm hg hw hh hprice

#print axioms shared_grid59
#print axioms first_wide59
end
end RectangularH3.FortyEight
