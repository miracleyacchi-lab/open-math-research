import EarlyGroupedGate0411
import Mathlib.Tactic.Ring

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- Summing the delivered width charge counts exactly the original source labels.
No extra charge is assigned to a shared width class. -/
theorem grouped_weight_total0411 {a n : ℕ} (M : Fin a→ℕ) (d : Fin a→Fin n)
    (A : Fin a→Fin a→ℕ) (hrow : ∀ i,(∑ g,A i g)=M i) :
    (∑ g : Fin a, ∑ j : Fin n,j.val*groupedQuota0411 d A j g) =
      ∑ i : Fin a,(d i).val*M i := by
  classical
  unfold groupedQuota0411
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  calc
    _ = ∑ g : Fin a, ∑ i : Fin a, ∑ j : Fin n, if d i=j then j.val*A i g else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_comm]
    _ = ∑ g : Fin a, ∑ i : Fin a, (d i).val*A i g := by
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro i _
      simp [eq_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.mul_sum,hrow i]

/-- Integer slack of an actual receiver, with the genuine natural-number
deficits and target remainder appearing in the accepted grouped gate. -/
def groupedMargin0411 {a n : ℕ} (b c r : ℕ) (M : Fin a→ℕ) (d : Fin a→Fin n)
    (A : Fin a→Fin a→ℕ) (g : Fin a) : ℤ :=
  (∑ j : Fin n,(j.val*groupedQuota0411 d A j g : ℕ) : ℤ) -
    ((((b-M g)*(c-(M g+M ((finRotate a).symm g))) : ℕ):ℤ) -
      ((r-M g-M ((finRotate a).symm g):ℕ):ℤ))

theorem grouped_margin_nonneg0411 {a b c r n : ℕ} (M : Fin a→ℕ)
    (d : Fin a→Fin n) (A : Fin a→Fin a→ℕ)
    (h : GroupedBudget0411 b c r M d A) (g : Fin a) :
    0≤groupedMargin0411 b c r M d A g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hX⟩ := h
  apply sub_nonneg.mpr
  simpa only [Nat.cast_sum] using hX g

theorem grouped_margin_identity0411 {a b c r n : ℕ} (M : Fin a→ℕ)
    (d : Fin a→Fin n) (A : Fin a→Fin a→ℕ)
    (h : GroupedBudget0411 b c r M d A)
    (hpairR : ∀ g,M g+M ((finRotate a).symm g)≤r) :
    (∑ g : Fin a,groupedMargin0411 b c r M d A g) =
      (r:ℤ)*((a:ℤ)+b-2)-(c:ℤ)*((a:ℤ)*b-r) := by
  obtain ⟨hR,hrow,_,_,hM,hct,hfull,hclass,_,_,_⟩ := h
  let m (i : Fin a) : ℤ := M i
  have hd (i : Fin a) : ((d i).val:ℤ)=m i+m (finRotate a i)-(b:ℤ) := by
    have hq := hclass i
    have hb := hM (finRotate a i)
    zify [hb] at hq
    dsimp [m]
    omega
  have hm : (∑ i : Fin a,m i)=(r:ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hR
    push_cast at h
    exact h
  have hprev : (∑ i : Fin a,m ((finRotate a).symm i))=(r:ℤ) :=
    (Equiv.sum_comp (finRotate a).symm m).trans hm
  have hcross : (∑ i : Fin a,m i*m ((finRotate a).symm i)) =
      ∑ i : Fin a,m i*m (finRotate a i) := by
    calc
      _ = ∑ i : Fin a,m (finRotate a i)*m i := by
        simpa only [Equiv.symm_apply_apply] using
          (Equiv.sum_comp (finRotate a) (fun g=>m g*m ((finRotate a).symm g))).symm
      _ = _ := by simp [mul_comm]
  have hW : (∑ g : Fin a,∑ j : Fin n, (j.val*groupedQuota0411 d A j g : ℕ):ℤ) =
      ∑ i : Fin a,((d i).val:ℤ)*m i := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) (grouped_weight_total0411 M d A hrow)
    push_cast at h ⊢
    exact h
  have hterm (g : Fin a) :
      groupedMargin0411 b c r M d A g =
        (∑ j : Fin n, (j.val*groupedQuota0411 d A j g : ℕ):ℤ) -
          (((b:ℤ)-m g)*((c:ℤ)-m g-m ((finRotate a).symm g))-
            ((r:ℤ)-m g-m ((finRotate a).symm g))) := by
    have hc := (hct g).le
    have hrg : M g≤r := by have := hpairR g; omega
    have hrp : M ((finRotate a).symm g)≤r-M g := by have := hpairR g; omega
    simp only [groupedMargin0411, Nat.cast_mul,
      Nat.cast_sub (hM g),Nat.cast_sub hc,Nat.cast_add,
      Nat.cast_sub hrp,Nat.cast_sub hrg,m]
    ring
  simp only [hterm,Finset.sum_sub_distrib,hW,hd]
  simp only [sub_mul,add_mul,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,hm,hprev,hcross,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [mul_comm (m (finRotate a _)) (m _)]
  ring

#print axioms grouped_weight_total0411
#print axioms grouped_margin_nonneg0411
#print axioms grouped_margin_identity0411
end RectangularH3.Backwards107
