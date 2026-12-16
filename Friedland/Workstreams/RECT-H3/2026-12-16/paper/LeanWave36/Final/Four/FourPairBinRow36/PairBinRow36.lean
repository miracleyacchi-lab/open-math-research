import PairBudget30
import FlexLock29

/-! A common specialization gives ordinary interpolation AND surjectivity
of the whole reserved bin, including every integer rounding. -/
namespace RectangularH3.Four.Bins
noncomputable section
open scoped BigOperators Matrix
open MvPolynomial
open Shape (test value)
variable {b k l m d D J δ : ℕ}

theorem PairData.flexG (H : PairData k l m D δ)
    (hh : (k+1)*(l+1)+δ≤(D+3)*(m+1)) :
    Flex (k+D+1) (k+1) (l+1) (m+1) (D+1) (D+1) := by
  have hm := H.hm
  have hl := H.hl'
  have hk := H.hk
  refine ⟨by omega,by omega,le_rfl,by omega,by omega,fun _ => by omega,?_,(Nat.le_add_right _ _).trans hh⟩
  change (D+2)*(m+1)<(k+1)*(l+1)
  nlinarith only [H.gap, hk]

theorem PairData.front (H : PairData k l m D δ) :
    D+2 ≤ start (m+1) (l+1) (D+1) := by
  have hm := H.hm
  have hk := H.slack_strict
  have hs := H.slack
  have hd := H.hd
  have hv : 4+(l+1) ≤ m+1 := by omega
  apply (Nat.le_div_iff_mul_le (show 0<l+1 by omega)).mpr
  nlinarith only [hs,hd,Nat.mul_le_mul_left (D+1) hv]

namespace Flex
variable (H : Flex b k l m D J)

def slot (i : Fin m) : Cell k l :=
  (⟨(J*m+i.val)/l,(Nat.div_lt_iff_lt_mul H.hl).mpr
      ((show J*m+i.val<(J+1)*m by rw [Nat.succ_mul];omega).trans H.left)⟩,
    ⟨(J*m+i.val)%l,Nat.mod_lt _ H.hl⟩)

theorem slot_pos (i : Fin m) : pos (H.slot i)=J*m+i.val :=
  Nat.div_add_mod _ _

theorem slot_touch (i : Fin m) : Touch m l J (H.slot i).1 := by
  refine ⟨(H.slot i).2,?_⟩
  rw [Prod.mk.eta,slot_pos,mul_comm J m,Nat.mul_add_div H.positive,Nat.div_eq_of_lt i.isLt,
    add_zero]

def blockRows (z : Fin m → Fin l → ℂ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) ℂ) :=
  Matrix.of fun i j =>
    X i ^ degree m l J (H.slot j).1 * C (z i (H.slot j).2)

theorem root_block (u : Fin m → ℂ) (hi : Function.Injective u)
    (hu : ∀ i,(u i)^m=1) :
    Function.Injective (((H.blockRows (fun i j => (u i)^j.val)).map
      (eval (fun i => (u i)^l))).mulVec) := by
  intro x y he
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hi
  intro i
  have h := congrFun (congrArg ((u i)^(l*start m l J) • ·)
    (show ((H.blockRows (fun i j => (u i)^j.val)).map
      (eval (fun i => (u i)^l))).mulVec (x-y)=0 by rw [Matrix.mulVec_sub,he,sub_self])) i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero,Matrix.mulVec,dotProduct,
    blockRows,Matrix.map_apply,Matrix.of_apply,map_mul,map_pow,eval_X,eval_C,Finset.mul_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  have ha : (u i)^j.val=(u i)^(pos (H.slot j)) := by
    rw [slot_pos,pow_add,mul_comm J m,pow_mul,hu,one_pow,one_mul]
  rw [ha,shift (H.slot j) J (H.slot_touch j),pow_add,pow_add,←pow_mul]
  ring

def Direct (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) :=
  ∀ y : Fin m → ℂ, ∃ v : Cell k l → ℂ, ∀ i, test (z i) (value m l J (t i)) v = y i

theorem direct (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
    (hh : Function.Injective ((H.blockRows z).map (eval t)).mulVec) :
    Direct (k:=k) (J:=J) t z := by
  intro y
  obtain ⟨x,hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hh)) y
  refine ⟨∑ j,x j • Pi.single (H.slot j) (1:ℂ),?_⟩
  intro i
  rw [map_sum,←congrFun hx i]
  simp only [Matrix.mulVec,dotProduct,blockRows,Matrix.map_apply,Matrix.of_apply,
    map_mul,map_pow,eval_X,eval_C,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single_of_mem (H.slot j) (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,value,hit,if_pos (H.slot_touch j)]
    ring
  · intro a _ ha
    rw [Pi.single_eq_of_ne ha,mul_zero]

include H in
theorem both_bins :
    ∃ (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ),
      Function.Injective t ∧ (∀ i,t i≠0) ∧ Interpolates k (J+2) t z ∧
        Direct (k:=k) (J:=J) t z := by
  obtain ⟨u,hi,hr⟩ := roots m H.positive
  let z : Fin m → Fin l → ℂ := fun i j => u i ^ j.val
  let t₀ : Fin m → ℂ := fun i => u i ^ l
  have hb : Interpolates k (J+2) t₀ z := by
    intro x h
    refine fourier_clear H.positive H.hm H.right x u hi hr ?_
    intro j i
    have he := congrArg ((u i)^(l*start m l j.val)* ·) (h j i)
    rw [mul_zero,Finset.mul_sum] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro a _
    classical
    by_cases ht : Touch m l j.val a.1
    · rw [shift a j.val ht,pow_add,pow_add,←pow_mul]
      unfold z
      ring
    · simp [hit,ht]
  have h₁ := Contact.generic_injective (samples k (J+2) z)
    ⟨t₀,(interpolation_iff _ _ _ _).mp hb⟩
  have h₂ := Contact.generic_injective (H.blockRows z) ⟨t₀,H.root_block u hi hr⟩
  obtain ⟨t,⟨h₀,h₃⟩,h₄,h₅⟩ := ((nodes_open m).and (h₁.and h₂)).nonempty
  exact ⟨t,z,h₀,h₃,(interpolation_iff _ _ _ _).mpr h₄,H.direct t z h₅⟩

#print axioms root_block
#print axioms direct
#print axioms both_bins
end Flex
#print axioms PairData.flexG
#print axioms PairData.front
end
end RectangularH3.Four.Bins
