import Flatsq
import Widths
import Cut4335
import Cut4400
import Cut4536
import Cut4693
import Cut5200
import Cut5290
import Cut5508
import Cut5600

/- Applies the already checked small-axis proof to the two remaining branches.
WidthStep is the width induction theorem from the earlier Fixed74 file. -/
namespace ResearchVerification.Friedland.SquareH2.LiftTwo
open SquareWidthAnchors _root_.Friedland.Binary


open Matrix GroupedCollisionGlue
open scoped BigOperators

theorem surjective {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D]
    (A : Matrix D Q ℤ)
    (hk : ∀ v : Q → ZMod 2,
      (A.map (Int.castRingHom (ZMod 2))).mulVec v=0 → v=0) :
    Function.Surjective (A.transpose.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M : Matrix Q D (ZMod 2) := A.transpose.map (Int.castRingHom (ZMod 2))
  have hind : LinearIndependent (ZMod 2) M.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf q
    have hh : (A.map (Int.castRingHom (ZMod 2))).mulVec f=0 := by
      funext d
      simpa [M,Matrix.row,Matrix.mulVec,dotProduct,Matrix.map_apply,
        Matrix.transpose_apply,mul_comm] using congrFun hf d
    exact congrFun (hk f hh) q
  have hdim : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) =
      Module.finrank (ZMod 2) (Q → ZMod 2) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  have hs : Function.Surjective M.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  choose v hv using fun q : Q => hs (fun i => if i=q then 1 else 0)
  let B : Matrix D Q ℤ := fun d q => (v q d).val
  have hB (d : D) (q : Q) : (B.map (Int.castRingHom (ZMod 2))) d q=v q d := by
    change (((v q d).val : ℤ) : ZMod 2)=v q d
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  apply modular_right_inverse_lift 2 A.transpose B
  ext i j
  simp only [Matrix.mul_apply,hB]
  have H := congrFun (hv j) i
  simpa [M,Matrix.mulVec,dotProduct,Matrix.one_apply] using H

def bitFin (D : ℕ) (h : 1<D) (x i : ℕ) : Fin D :=
  ⟨if x.testBit i then 1 else 0,by split <;> omega⟩

theorem bitFin_cast (D : ℕ) (h : 1<D) (x i : ℕ) :
    ((bitFin D h x i).val:ℂ) = (_root_.Friedland.Binary.unit x i:ℂ) := by
  unfold bitFin _root_.Friedland.Binary.unit
  split <;> simp

theorem of_kernel (a m : ℕ) (P : Array Point)
    (ha : 0 < a) (hm : 0 < m)
    (hc : ∀ v : Fin (a*(m*m)) → F,
      ((jac a m m (expected a m) P).map (Int.castRingHom F)).mulVec v=0 → v=0) : BoundedSquare a m := by
  let r := expected a m
  let D := 2*(a*m*m)+1
  have hD : 1<D := by
    have h : 0<2*(a*m*m) := by positivity
    unfold D
    omega
  let x := fun (t : Fin r) (i : Fin a) => bitFin D hD (point P t.val).1 i.val
  let y := fun (t : Fin r) (j : Fin m) => bitFin D hD (point P t.val).2.1 j.val
  let z := fun (t : Fin r) (k : Fin m) => bitFin D hD (point P t.val).2.2 k.val
  let X := fun t i => ((x t i).val:ℂ)
  let Y := fun t j => ((y t j).val:ℂ)
  let Z := fun t k => ((z t k).val:ℂ)
  have hs := surjective (jac a m m r P) hc
  have hsur : Function.Surjective (tangent X Y Z).mulVec := by
    apply ModularKernelLift.transport _ (jac a m m r P) (axis a m m).symm
      (_root_.Friedland.Binary.index a m m r).symm _ hs
    intro q w
    obtain ⟨⟨i,j,k⟩,rfl⟩ := (axis a m m).surjective q
    obtain ⟨⟨t,d⟩,rfl⟩ := (_root_.Friedland.Binary.index a m m r).surjective w
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,jac_entry]
    rcases d with i'|j'|k' <;>
      simp [tangent,X,Y,Z,x,y,z,bitFin_cast]
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨w,hw⟩ := hsur (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => w (t,.inl i),fun t j => w (t,.inr (.inl j)),
    fun t k => w (t,.inr (.inr k)),?_⟩
  intro i j k
  exact (congrFun hw (i,j,k)).symm.trans (matrix_action X Y Z w i j k)

end ResearchVerification.Friedland.SquareH2.LiftTwo

namespace ResearchVerification.Friedland.SquareH2.Additional
open SquareWidthAnchors _root_.Friedland.Binary

theorem rank4335 : BoundedSquare 15 17 := by
  apply LiftTwo.of_kernel 15 17 Cut4335.P (by decide) (by decide)
  exact Wide.selected_kernel 15 17 17 93 Cut4335.P 78 Cut4335.tail 60 Cut4335.sel 61 Cut4335.ops (by decide) Cut4335.check
#print axioms rank4335

theorem rank4400 : BoundedSquare 11 20 := by
  apply LiftTwo.of_kernel 11 20 Cut4400.P (by decide) (by decide)
  exact Wide.selected_kernel 11 20 20 90 Cut4400.P 79 Cut4400.tail 62 Cut4400.sel 63 Cut4400.ops (by decide) Cut4400.check
#print axioms rank4400

theorem rank4536 : BoundedSquare 14 18 := by
  apply LiftTwo.of_kernel 14 18 Cut4536.P (by decide) (by decide)
  exact Wide.selected_kernel 14 18 18 95 Cut4536.P 81 Cut4536.tail 62 Cut4536.sel 63 Cut4536.ops (by decide) Cut4536.check
#print axioms rank4536

theorem rank4693 : BoundedSquare 13 19 := by
  apply LiftTwo.of_kernel 13 19 Cut4693.P (by decide) (by decide)
  exact Wide.selected_kernel 13 19 19 96 Cut4693.P 83 Cut4693.tail 63 Cut4693.sel 65 Cut4693.ops (by decide) Cut4693.check
#print axioms rank4693

theorem rank5200 : BoundedSquare 13 20 := by
  apply LiftTwo.of_kernel 13 20 Cut5200.P (by decide) (by decide)
  exact Wide.selected_kernel 13 20 20 102 Cut5200.P 89 Cut5200.tail 67 Cut5200.sel 68 Cut5200.ops (by decide) Cut5200.check
#print axioms rank5200

theorem rank5290 : BoundedSquare 10 23 := by
  apply LiftTwo.of_kernel 10 23 Cut5290.P (by decide) (by decide)
  exact Wide.selected_kernel 10 23 23 98 Cut5290.P 88 Cut5290.tail 68 Cut5290.sel 70 Cut5290.ops (by decide) Cut5290.check
#print axioms rank5290

theorem rank5508 : BoundedSquare 17 18 := by
  apply LiftTwo.of_kernel 17 18 Cut5508.P (by decide) (by decide)
  exact Wide.selected_kernel 17 18 18 108 Cut5508.P 91 Cut5508.tail 68 Cut5508.sel 69 Cut5508.ops (by decide) Cut5508.check
#print axioms rank5508

theorem rank5600 : BoundedSquare 14 20 := by
  apply LiftTwo.of_kernel 14 20 Cut5600.P (by decide) (by decide)
  exact Wide.selected_kernel 14 20 20 108 Cut5600.P 94 Cut5600.tail 69 Cut5600.sel 71 Cut5600.ops (by decide) Cut5600.check
#print axioms rank5600

theorem remaining_iff :
    (∀ i, BoundedSquare (Fixed74.pair i).1 (Fixed74.pair i).2) ↔
      ∀ j, BoundedSquare (nextPair j).1 (nextPair j).2 :=
  drop BoundedSquare rank5508 rank4335 rank4536 rank5600 rank5290 rank5200 rank4400 rank4693
#print axioms remaining_iff
end ResearchVerification.Friedland.SquareH2.Additional
namespace ResearchVerification.Friedland.SquareH2.Additional
open SquareWidthAnchors

/-- The type used in applying Fixed74.for_width, expanded to remove the
v4 indexing aliases. -/
def WidthStep : Prop := ∀ a m : ℕ, 8 ≤ a → a ≤ m →
  (∀ i : Fin 74, (Fixed74.pair i).1=a ∧ (Fixed74.pair i).2 ≤ m ∧
    (Fixed74.pair i).2 % 2=m % 2 ∧
    expected a m=expected a (Fixed74.pair i).2+a*((m-(Fixed74.pair i).2)/2) →
    BoundedSquare a (Fixed74.pair i).2) → BoundedSquare a m

theorem with_bands (h : WidthStep) (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (hit : ∀ i, window a m i → BoundedSquare a (nextPair i).2) : BoundedSquare a m := by
  apply h a m ha hm
  let Q := fun b n => b=a ∧ n ≤ m ∧ n % 2=m % 2 ∧
    expected a m=expected a n+a*((m-n)/2) → BoundedSquare a n
  have into {b n} (g : BoundedSquare b n) : Q b n := fun hh => hh.1 ▸ g
  apply (drop Q (into rank5508) (into rank4335) (into rank4536) (into rank5600)
    (into rank5290) (into rank5200) (into rank4400) (into rank4693)).mpr
  intro i hi
  exact hit i ((window_iff _ _ _).mp hi)

theorem single_input (h : WidthStep) (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (j : Fin 66) (hj : window a m j) (p : BoundedSquare a (nextPair j).2) :
    BoundedSquare a m := by
  apply with_bands h a m ha hm
  intro i hi
  rw [at_most_one a m i j ((window_iff _ _ _).mpr hi) ((window_iff _ _ _).mpr hj)]
  exact p

theorem outside_table (h : WidthStep) (a m : ℕ) (ha : 14 ≤ a) (hm : a ≤ m)
    (hn : ∀ q, large q≠(a,m)) : BoundedSquare a m := by
  apply with_bands h a m (by omega) hm
  intro i hi
  obtain ⟨q,hq⟩ := (large_iff a m ha).mp ⟨i,(window_iff _ _ _).mpr hi⟩
  exact (hn q hq).elim

#print axioms with_bands
#print axioms single_input
#print axioms outside_table
end ResearchVerification.Friedland.SquareH2.Additional

namespace ResearchVerification.Friedland.SquareH2.Additional
open SquareWidthAnchors
set_option maxHeartbeats 1500000

theorem admissible {a m : ℕ} (ha : 8 ≤ a) (hm : a ≤ m) :
    m < (a-1)*(m-1) ∧ ∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1) := by
  have hh := Nat.mul_le_mul_right (m-1) (show 7 ≤ a-1 by omega)
  refine ⟨by omega,?_⟩
  intro p hp
  have := congrArg Prod.fst hp
  change a=3 at this
  omega

def smallList : Array (Fin 66) := #[17,18,19,22,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65]
def smallIndex (j : Fin 45) := smallList[j.val]?.getD 0
def smallSet (a : ℕ) : Prop := 8 ≤ a ∧ a ≤ 13
instance (a : ℕ) : Decidable (smallSet a) := by unfold smallSet;infer_instance

theorem small_index : ∀ i, smallSet (nextPair i).1 ↔ ∃ j,smallIndex j=i := by
  decide +kernel
theorem small_inj : ∀ i j,smallIndex i=smallIndex j → i=j := by decide +kernel

def smallTarget := ∀ j, BoundedSquare (nextPair (smallIndex j)).1 (nextPair (smallIndex j)).2

theorem small_equiv (hw : WidthStep) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2.H2 ↔ smallTarget := by
  constructor
  · intro h j
    obtain ⟨ha,hm⟩ := valid_axes (smallIndex j)
    obtain ⟨hc,hx⟩ := admissible ha hm
    exact h _ _ (by omega) hm hc hx (by omega) (by omega) (by omega)
      ((small_index _).mpr ⟨j,rfl⟩)
  · intro h a m _ hm _ _ _ _ _ hs
    apply with_bands hw a m (by exact hs.1) hm
    intro i hi
    have he : (nextPair i).1=a := hi.1
    obtain ⟨j,rfl⟩ := (small_index i).mp (by rw [he];exact hs)
    rw [← he]
    exact h j
#print axioms small_inj
#print axioms small_equiv

def highList : Array (Fin 66) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21,23,28]
def highIndex (j : Fin 21) := highList[j.val]?.getD 0
def highSet (a : ℕ) : Prop := 14 ≤ a
instance (a : ℕ) : Decidable (highSet a) := by unfold highSet;infer_instance

theorem high_index : ∀ i, highSet (nextPair i).1 ↔ ∃ j,highIndex j=i := by
  decide +kernel
theorem high_inj : ∀ i j,highIndex i=highIndex j → i=j := by decide +kernel

def highTarget := ∀ j, BoundedSquare (nextPair (highIndex j)).1 (nextPair (highIndex j)).2

theorem high_equiv (hw : WidthStep) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2.H3 ↔ highTarget := by
  constructor
  · intro h j
    obtain ⟨ha,hm⟩ := valid_axes (highIndex j)
    obtain ⟨hc,hx⟩ := admissible ha hm
    exact h _ _ (by omega) hm hc hx (by omega) (by omega) (by omega)
      ((high_index _).mpr ⟨j,rfl⟩)
  · intro h a m _ hm _ _ _ _ _ hs
    apply with_bands hw a m (by omega) hm
    intro i hi
    have he : (nextPair i).1=a := hi.1
    obtain ⟨j,rfl⟩ := (high_index i).mp (by rw [he];exact hs)
    rw [← he]
    exact h j
#print axioms high_inj
#print axioms high_equiv

theorem precise_reduction (hw : WidthStep)
    (h₁ : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2.H1) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ↔ smallTarget ∧ highTarget := by
  rw [← small_equiv hw,← high_equiv hw]
  constructor
  · intro h
    exact ⟨fun a m ha hm hc hx h5 h6 h7 _ => h a m ha hm hc hx h5 h6 h7,
      fun a m ha hm hc hx h5 h6 h7 _ => h a m ha hm hc hx h5 h6 h7⟩
  · rintro ⟨hs,hh⟩
    exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2.main h₁ hs hh
#print axioms precise_reduction
end ResearchVerification.Friedland.SquareH2.Additional

namespace ResearchVerification.Friedland.SquareH2.Additional

theorem square_split (hw : WidthStep) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ↔
      smallTarget ∧ highTarget :=
  precise_reduction hw OMA.solution
#print axioms square_split
end ResearchVerification.Friedland.SquareH2.Additional
