import WideEdge33
import WideDual32
import WidePureTail31

/-! Sparse full-spark tangent charts at arbitrary widths. -/
namespace RectangularH3.Wide29.Poles
open Split26
open scoped BigOperators
noncomputable section
variable {b m c y a p : ℕ}

def visibleX (x : Fin y → Fin (m+1) → ℂ) (t : Fin y) : A m → ℂ
  | .inl i => x t i
  | .inr _ => 0

theorem pole_model (hb : 0<b) (hy : (b+m)*c≤b*y) :
    Realized (A m) (Fin b) (Fin c) (Fin 0) (Fin 0) (Fin y) (Tags b m) := by
  obtain ⟨V,hv,hs⟩ := normalized (originFrame m hb)
  obtain ⟨W,hw,ht⟩ := normalized (mainNodes b m)
  obtain ⟨x,hx⟩ := detect hb hy hv hw
  apply Chain.pure_from_dual (visibleX x) phases (tagX hb V) (tagY hb W)
  intro T hY hZ
  obtain ⟨hd,he⟩ := tags_derive hb V W T hZ
  have hrep := extracted hv hw hs ht T hd he
  have hz : ∀ r k, coeff hb V W T r k=0 := by
    apply hx
    intro t j
    have H := hY t j
    simp only [Fintype.sum_sum_type,visibleX,mul_zero,Finset.sum_const_zero,add_zero] at H
    simp only [hrep] at H
    exact H
  have hpart (i j k) : T (.inl i,j,k)=0 := by
    rw [hrep]
    simp [decode,hz]
  funext ⟨i,j,k⟩
  cases i with
  | inl i => exact hpart i j k
  | inr r =>
    have hr : r=0 := Subsingleton.elim _ _
    rw [hr,hd]
    simp [hpart]

theorem sparse_frame (hb : 0<b) (hy : (b+m)*c≤b*y) :
    NatRealized (m+2) b c 0 0 y (b+m*(b-1)) := by
  exact realized_relabel (finSumFinEquiv.symm : Fin ((m+1)+1) ≃ (Fin (m+1) ⊕ Fin 1)) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (.refl _) finProdFinEquiv.symm))
    (pole_model hb hy)

private theorem plane (b c : ℕ) : NatRealized 1 b c 0 0 0 b := by
  induction c with
  | zero => exact emptyC ..
  | succ c ih =>
    have H : NatRealized 1 b 1 0 0 0 b := pure_one (by simp)
    exact pure_join ih H

/-- Arbitrary width b, codimension D=b+m with 0≤m≤a−2. The sole
room calculation for pure B and C arms is Dc≤by. -/
theorem sparse_pure (hb : 0<b) (ha : m+2≤a) (hp : b+m+p=a*b)
    (hy : (b+m)*c≤b*y) : NatRealized a b c 0 0 y p := by
  have H (i : ℕ) : NatRealized (m+2+i) b c 0 0 y (b+m*(b-1)+b*i) := by
    induction i with
    | zero => simpa using sparse_frame hb hy
    | succ i ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
      have K := pure_stack ih (plane b c)
      exact K
  have hg : m*(b-1)+m=m*b := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hb]
  have h₀ := H (a-(m+2))
  have hi : b*(a-(m+2))+b*(m+2)=a*b := by
    rw [←Nat.mul_add,Nat.sub_add_cancel ha,Nat.mul_comm]
  rw [Nat.mul_add b m,Nat.mul_comm b m] at hi
  rwa [Nat.add_sub_of_le ha,show b+m*(b-1)+b*(a-(m+2))=p by omega] at h₀

#print axioms pole_model
#print axioms sparse_frame
#print axioms sparse_pure
end
end RectangularH3.Wide29.Poles
