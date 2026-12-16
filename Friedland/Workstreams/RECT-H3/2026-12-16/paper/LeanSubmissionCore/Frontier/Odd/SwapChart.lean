import SwapBasis
import FourChosen

/-! A color-preserving substitution of marked columns leaves the
augmented Cauchy certificate available. Thus three replaced exclusives
can be tested with one common pair parameter list. -/
namespace RectangularH3.Four
open MvPolynomial Packing
noncomputable section

variable {x y b : ℕ}

structure SwapChart (D : GroupSizes x y b) where
  stamp : Stamps x y ↪ D.Cols
  hue : ∀ p, (stamp p).1 = p.1
  picks : ∀ z, D.Tests z ↪ Receives x y z

namespace SwapChart
variable {D : GroupSizes x y b} (P : SwapChart D)

def swapped (D : GroupSizes x y b) (hx : 0 < x) (hy : 0 < y) (hd : 3 ≤ D.dim 1) (t : Fin 3) :
    SwapChart D :=
  ⟨D.moved hd t,D.moved_color hd t,D.picksBoth hx hy⟩

def chosen : D.Checked ↪ Slots x y where
  toFun a := (P.picks a.1 a.2).val
  inj' := by
    intro ⟨k,i⟩ ⟨l,j⟩ he
    have hk : k = l := ((P.picks k i).property.symm.trans (congrArg slotTarget he)).trans
      (P.picks l j).property
    subst l
    exact congrArg (Sigma.mk k) ((P.picks k).injective (Subtype.ext he))

theorem picked_mark_inj (z : Fin 4) :
    Function.Injective (fun j : D.Tests z => (P.picks z j).val.1) := by
  intro i j h
  let p := P.picks z i
  let q := P.picks z j
  have hp := p.property
  have hq := q.property
  change target p.val.1.1 p.val.2 = z at hp
  change target q.val.1.1 q.val.2 = z at hq
  have ht : target p.val.1.1 p.val.2 = target p.val.1.1 q.val.2 := by
    have h' : p.val.1.1 = q.val.1.1 := congrArg Sigma.fst h
    rw [hp,h',hq]
  exact (P.picks z).injective (Subtype.ext (Prod.ext h (target_inj _ ht)))

theorem picked_color_ne (z : Fin 4) (i : D.Tests z) :
    (P.stamp (P.picks z i).val.1).1 ≠ z := by
  rw [P.hue]
  intro h
  exact target_ne _ _ ((P.picks z i).property.trans h.symm)

def source (z : Fin 4) (i : D.Tests z) : D.Cols := P.stamp (P.picks z i).val.1

def localM (z : Fin 4) : Matrix (D.Tests z) (D.Tests z) (MvPolynomial (Fin 4) ℂ) :=
  fun r i => r.elim 1 (fun j =>
    (X z-X (P.source z i).1) * C ((D.node (P.source z i)-D.node ⟨z,j⟩)⁻¹))

theorem local_eval_none (z : Fin 4) (g : Fin 4 → ℂ) (u : D.Tests z → ℂ) :
    ((P.localM z).map (eval g)).mulVec u none = ∑ i, u i := by
  simp [localM, Matrix.mulVec, dotProduct]

theorem local_eval_some (z : Fin 4) (j : Fin (D.dim z)) (u : D.Tests z → ℂ) :
    ((P.localM z).map (eval (GroupSizes.spec z))).mulVec u (some j) =
      ∑ i, u i / (D.node (P.source z i)-D.node ⟨z,j⟩) := by
  have hh (i : D.Tests z) : (P.source z i).1 ≠ z := P.picked_color_ne z i
  simp [localM,Matrix.mulVec,dotProduct,GroupSizes.spec,hh,div_eq_mul_inv,mul_comm]

theorem local_generic (z : Fin 4) :
    Contact.Generic (fun g : Fin 4 → ℂ =>
      Function.Injective ((P.localM z).map (eval g)).mulVec) := by
  apply Contact.generic_injective
  refine ⟨GroupSizes.spec z,?_⟩
  intro v w hvw
  have he : ((P.localM z).map (eval (GroupSizes.spec z))).mulVec (v-w) = 0 := by
    rw [Matrix.mulVec_sub,hvw,sub_self]
  have h0 : ∑ i, (v-w) i = 0 := by
    rw [← local_eval_none P z (GroupSizes.spec z),he]
    rfl
  have htail (j : Fin (D.dim z)) :
      ∑ i, (v-w) i / (D.node (P.source z i)-D.node ⟨z,j⟩) = 0 := by
    rw [← local_eval_some P z j, he]
    rfl
  apply sub_eq_zero.mp
  funext i
  exact cauchyPlus_kernel (fun p => D.node (P.source z p)) (fun j => D.node ⟨z,j⟩)
    (D.node_injective.comp (P.stamp.injective.comp (P.picked_mark_inj z)))
    (fun _ _ hh => by cases D.node_injective hh; rfl)
    (fun _ => D.node_ne_zero _) (fun _ => D.node_ne_zero _)
    (fun p j hh => P.picked_color_ne z p (congrArg Sigma.fst (D.node_injective hh)))
    (by simp [GroupSizes.Tests]) _ h0 htail i

theorem common_local : ∃ g : Fin 4 → ℂ,
    ∀ z, Function.Injective ((P.localM z).map (eval g)).mulVec := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact (Contact.generic_forall (P.local_generic)).nonempty

def basisM : Matrix D.Checked (Slots x y) (MvPolynomial D.Vars ℂ) :=
  fun a p =>
    let c := rCoef p.1.1 (X (.inr (P.stamp p.1))) p.2 a.1
    a.2.elim c (fun j => c * (X (.inl a.1)-X (.inl p.1.1)) *
      C ((D.node (P.stamp p.1)-D.node ⟨a.1,j⟩)⁻¹))

def selectedM : Matrix D.Checked D.Checked (MvPolynomial D.Vars ℂ) :=
  (P.basisM).submatrix id P.chosen

theorem basis_eval (w : Fin 4 → ℂ) (u : D.Cols → ℂ) (a : D.Checked) (p : Slots x y) :
    eval (Sum.elim w u) (P.basisM a p) =
      let c := rCoef p.1.1 (u (P.stamp p.1)) p.2 a.1
      a.2.elim c (fun j => c * D.weight w (P.stamp p.1) ⟨a.1,j⟩) := by
  rcases a with ⟨z,i|i⟩
  · simp only [basisM,Option.elim_none,map_rCoef,eval_X,Sum.elim_inr]
  · simp only [basisM,Option.elim_some,map_mul,map_sub,map_rCoef,eval_X,eval_C,
      Sum.elim_inl,Sum.elim_inr,GroupSizes.weight,mul_assoc,P.hue]

theorem selected_zero (w : Fin 4 → ℂ) (z zz : Fin 4) (r : D.Tests z) (i : D.Tests zz) :
    eval (Sum.elim w (fun _ : D.Cols => 0)) (P.selectedM ⟨z,r⟩ ⟨zz,i⟩) =
      if h : zz=z then eval w (P.localM z r (h ▸ i)) else 0 := by
  classical
  change eval _ (P.basisM ⟨z,r⟩ (P.chosen ⟨zz,i⟩)) = _
  have hp : P.chosen ⟨zz,i⟩ = (P.picks zz i).val := rfl
  rw [hp,basis_eval,rCoef_zero]
  have he : slotTarget (P.chosen ⟨zz,i⟩) = zz := (P.picks zz i).property
  change target (P.picks zz i).val.1.1 (P.picks zz i).val.2 = zz at he
  by_cases hh : zz = z
  · subst zz
    cases r <;> simp [he,localM,source,GroupSizes.weight]
  · cases r <;> simp [he,hh]

theorem selected_zero_action (w : Fin 4 → ℂ) (u : D.Checked → ℂ)
    (z : Fin 4) (r : D.Tests z) :
    ((P.selectedM).map (eval (Sum.elim w (fun _ : D.Cols => 0)))).mulVec u ⟨z,r⟩ =
      ((P.localM z).map (eval w)).mulVec (fun i => u ⟨z,i⟩) r := by
  change (∑ a : D.Checked, eval _ (P.selectedM ⟨z,r⟩ a)*u a) = _
  rw [Fintype.sum_sigma,Finset.sum_eq_single z]
  · simp [selected_zero,Matrix.mulVec,dotProduct]
  · intro k _ hk
    simp [selected_zero,hk]
  · simp

theorem selected_generic :
    Contact.Generic (fun g : D.Vars → ℂ => Function.Injective ((P.selectedM).map (eval g)).mulVec) := by
  apply Contact.generic_injective
  obtain ⟨w,hw⟩ := P.common_local
  refine ⟨Sum.elim w (fun _ => 0),?_⟩
  intro p q h
  funext ⟨z,i⟩
  have ht (r : D.Tests z) := congrFun h ⟨z,r⟩
  simp only [selected_zero_action] at ht
  exact congrFun (hw z (funext ht)) i

theorem common_chart (D : GroupSizes x y b) (hx : 0 < x) (hy : 0 < y) (hd : 3 ≤ D.dim 1) :
    ∃ g : D.Vars → ℂ, (∀ j : D.Cols, g (.inr j) ≠ 0) ∧
      ∀ t, Function.Injective ((((swapped D hx hy hd t).selectedM).map (eval g))).mulVec := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact ((Contact.generic_forall D.chart_generic).and
    (Contact.generic_forall fun t => (swapped D hx hy hd t).selected_generic)).nonempty

#print axioms common_chart
end SwapChart
end
end RectangularH3.Four
