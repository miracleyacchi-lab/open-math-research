import FourPairedSmallD35
import PairFinal35
import Crossed4_24_32Pack
import PairJet30
import ProjectedTangent
import CollisionChunk35
import FastBinaryTangent

/-! A modular certificate with genuine ordered cluster corrections.
No modular kernel vector is presumed to lift. Each auxiliary column
is the difference of two actual moving arms divided by the parameter. -/
namespace RectangularH3.ClusterLift
noncomputable section
open OneSided Four.Jet Matrix
open scoped BigOperators
variable {a b c r m : ℕ} {R S : Type*}

def pureCol [Mul R] (x : Fin a → R) (y : Fin b → R) (z : Fin c → R) :
    TensorIndex a b c → R := fun i => x i.1*y i.2.1*z i.2.2

def extra [Ring R] (d : Fin r → Fin a → R) (y : Fin r → Fin b → R)
    (z : Fin r → Fin c → R) (u v : Fin m → Fin r) :
    Matrix (TensorIndex a b c) (Fin m) R :=
  fun i e => pureCol (d (u e) - d (v e)) (y (u e)) (z (v e)) i

def stitched {I J K : Type*} (A : Matrix I J R) (B : Matrix I K R) :
    Matrix I (J ⊕ K) R := fun i => Sum.elim (A i) (B i)

theorem act {I J K : Type*} [Fintype J] [Fintype K] [Ring R]
    (A : Matrix I J R) (B : Matrix I K R) (q : J ⊕ K → R) (i : I) :
    (stitched A B).mulVec q i = A.mulVec (fun j => q (.inl j)) i +
        (∑ k, B i k * q (.inr k)) := by
  change (∑ j, stitched A B i j * q j) = _
  exact Fintype.sum_sum_type _

def wide [Ring R] (x d : Fin r → Fin a → R) (y : Fin r → Fin b → R)
    (z : Fin r → Fin c → R) (u v : Fin m → Fin r) :=
  stitched (tangentMatrix x y z) (extra d y z u v)

theorem wide_map [Ring R] [Ring S] (f : R →+* S)
    (x d : Fin r → Fin a → R) (y : Fin r → Fin b → R)
    (z : Fin r → Fin c → R) (u v : Fin m → Fin r) :
    (wide x d y z u v).map f =
      wide (fun t i => f (x t i)) (fun t i => f (d t i))
        (fun t i => f (y t i)) (fun t i => f (z t i)) u v := by
  ext i j
  rcases j with j|e
  · exact congrFun (congrFun (tangentMatrix_map f x y z) i) j
  · simp only [wide,Matrix.map_apply,stitched,Sum.elim_inr,extra,pureCol,Pi.sub_apply,
      map_mul,map_sub]

abbrev Test (a b c : ℕ) := Form (Fin a → ℂ) (Fin b) (Fin c → ℂ)
def dual (F : Test a b c) (i : TensorIndex a b c) :=
  F (pAxis i.1) (pAxis i.2.1) (pAxis i.2.2)

theorem pair (F : Test a b c) (x : Fin a → ℂ) (y : Fin b → ℂ) (z : Fin c → ℂ) :
    dotProduct (dual F) (pureCol x y z)=F x y z := by
  conv_rhs => rw [p_expand x,p_expand y,p_expand z]
  simp only [dotProduct,dual,pureCol,Fintype.sum_prod_type,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem vanish {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : Function.Surjective M.mulVec) (f : I → ℂ) (hf : Matrix.vecMul f M=0) : f=0 := by
  classical
  funext i
  obtain ⟨w,hw⟩ := h (Pi.single i 1)
  rw [←dotProduct_single_one f i,←hw,dotProduct_mulVec,hf,zero_dotProduct]
  rfl

theorem toGrid (x d : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (u v : Fin m → Fin r)
    (hx : ∀ e,x (u e)=x (v e))
    (h : Function.Surjective (wide x d y z u v).mulVec) : GridSpan a b c r := by
  apply Four.Jet.grid y (Fintype.card_fin b) (Fintype.card_fin c) (Fintype.card_fin r) x d z
  intro F G hf hg
  have hz : dual F=0 := by
    apply vanish _ h
    funext j
    change dotProduct (dual F) (fun i => wide x d y z u v i j) = 0
    rcases j with ⟨t,i|j|k⟩|e
    · have he : (fun w => wide x d y z u v w (.inl (t,.inl i))) =
          pureCol (pAxis i) (y t) (z t) := by
        funext ⟨s,p,q⟩
        simp [wide,stitched,tangentMatrix,pureCol,pAxis,eq_comm,ite_mul]
      rw [he,pair,hf.armA]
    · have he : (fun w => wide x d y z u v w (.inl (t,.inr (.inl j)))) =
          pureCol (x t) (pAxis j) (z t) := by
        funext ⟨s,p,q⟩
        simp [wide,stitched,tangentMatrix,pureCol,pAxis,eq_comm,mul_ite,ite_mul]
      rw [he,pair,hf.armB]
    · have he : (fun w => wide x d y z u v w (.inl (t,.inr (.inr k)))) =
          pureCol (x t) (y t) (pAxis k) := by
        funext ⟨s,p,q⟩
        simp [wide,stitched,tangentMatrix,pureCol,pAxis,eq_comm,mul_ite]
      rw [he,pair,hf.armC]
    · change dotProduct (dual F) (pureCol (d (u e)-d (v e)) (y (u e)) (z (v e)))=0
      rw [pair,Four.Jet.compare x d y z hg (v e) (u e) 0 0
        (by rw [hx,sub_self,zero_smul]),zero_mul]
  apply LinearMap.ext; intro p
  apply LinearMap.ext; intro q
  apply LinearMap.ext; intro w
  change F p q w=0
  rw [←pair,hz,zero_dotProduct]

variable {p : ℕ}
def lift (x : Fin r → Fin a → ZMod p) : Fin r → Fin a → ℤ :=
  fun t i => ZMod.cast (x t i)
theorem lift_eq (x : Fin r → Fin a → ZMod p) :
    (fun t i => Int.castRingHom (ZMod p) (lift x t i))=x := by
  funext t i
  exact ZMod.intCast_zmod_cast (x t i)

theorem of_mod [Nontrivial (ZMod p)] (x d : Fin r → Fin a → ZMod p)
    (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (u v : Fin m → Fin r) (hx : ∀ e,x (u e)=x (v e))
    (h : Function.Surjective (wide x d y z u v).mulVec) : GridSpan a b c r := by
  let M := wide (lift x) (lift d) (lift y) (lift z) u v
  have hM : M.map (Int.castRingHom (ZMod p))=wide x d y z u v := by
    rw [show M=wide (lift x) (lift d) (lift y) (lift z) u v from rfl,wide_map,
      lift_eq,lift_eq,lift_eq,lift_eq]
  have hh : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod (p:=p) M (by rw [hM]; exact h)
  unfold M at hh
  rw [wide_map] at hh
  refine toGrid _ _ _ _ u v ?_ hh
  intro e
  funext i
  simp only [lift,hx]

#print axioms wide_map
#print axioms pair
#print axioms vanish
#print axioms toGrid
#print axioms of_mod
end
end RectangularH3.ClusterLift

/-! Decode the same packed response and all of the checked auxiliary
columns. Surjectivity is lifted through integral factor representatives
and the exact first-order collision identity. -/
namespace RectangularH3.Binary.Cluster
noncomputable section
open ClusterLift (wide act)
variable {D : Extra} {a b c r m : ℕ}

def first (h : valid D a b c r m=true) (e : Fin m) : Fin r :=
  ⟨D.left.at e,(anchor_eq h e).1.1⟩
def second (h : valid D a b c r m=true) (e : Fin m) : Fin r :=
  ⟨D.right.at e,(anchor_eq h e).1.2⟩

theorem first_eq (h : valid D a b c r m=true) (e : Fin m) :
    factor D.source.x r a (first h e)=factor D.source.x r a (second h e) := by
  funext i
  exact congrArg val ((anchor_eq h e).2.1 i)

theorem val_ne (x y : Bool) : val (x != y)=val x-val y := by
  cases x <;> cases y <;> decide

theorem extra_step (D : Extra) (a b c i j k e v : Nat) :
    bit (extra D a b c i j k e) v = val (coeff D.dx a e i) *
      val (coeff D.dy b e j) * val (coeff D.dz c e k) * bit (D.response.at e) v := by
  unfold extra
  cases coeff D.dx a e i <;> cases coeff D.dy b e j <;> cases coeff D.dz c e k <;>
    simp [val,bit_zero]

theorem bit_extra (h : valid D a b c r m=true)
    (i : Fin a) (j : Fin b) (k : Fin c) (e : Fin m) (v : Nat) :
    bit (extra D a b c i j k e) v =
      ClusterLift.extra (factor D.direction r a) (factor D.source.y r b)
        (factor D.source.z r c) (first h) (second h) (i,j,k) e * bit (D.response.at e) v := by
  have he := anchor_eq h e
  rw [extra_step,he.2.2.1 i,he.2.2.2.1 j,he.2.2.2.2 k,val_ne]
  rfl

def rightInverse (D : Extra) (a b c r m : ℕ) :
    Matrix (ArmIndex a b c r ⊕ Fin m) (TensorIndex a b c) F :=
  Sum.elim (FastBinary.response D.source a b c r)
    (fun e l => bit (D.response.at e) (index l))

theorem matrix_identity (h : valid D a b c r m=true) :
    wide (factor D.source.x r a) (factor D.direction r a) (factor D.source.y r b)
      (factor D.source.z r c) (first h) (second h) * rightInverse D a b c r m = 1 := by
  ext ⟨i,j,k⟩ l
  let q := fun v => rightInverse D a b c r m v l
  change (wide (factor D.source.x r a) (factor D.direction r a) (factor D.source.y r b)
    (factor D.source.z r c) (first h) (second h)).mulVec q (i,j,k)=_
  rw [wide,act,tangentMatrix_action,Matrix.one_apply]
  calc
    _ = bit (packed D a b c r m i j k) (index l) := by
      rw [packed,bit_xor,bit_accum,bit_accum]
      apply congrArg₂ (·+·)
      · exact Finset.sum_congr rfl (fun t _ =>
          (FastBinary.bit_block D.source a b c i j k t (index l)).symm)
      · exact Finset.sum_congr rfl (fun e _ => (bit_extra h i j k e (index l)).symm)
    _ = _ := by
      rw [row_eq h,bit,Nat.testBit_two_pow]
      change val (decide (index (i,j,k)=index l))=_
      simp [val,index_injective.eq_iff]

theorem genuine_grid (h : valid D a b c r m=true) : GridSpan a b c r :=
  ClusterLift.of_mod (factor D.source.x r a) (factor D.direction r a)
    (factor D.source.y r b) (factor D.source.z r c) (first h) (second h)
    (first_eq h) (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,matrix_identity h⟩)

#print axioms first_eq
#print axioms bit_extra
#print axioms matrix_identity
#print axioms genuine_grid
end
end RectangularH3.Binary.Cluster

namespace RectangularH3.Binary.Cluster.Crossed4_24_32

theorem exact_grid : GridSpan 4 24 32 (expected 4 24 32) := genuine_grid valid_cross

theorem certified_rank : GridSpan 4 24 32 53 := exact_grid

#print axioms exact_grid
#print axioms certified_rank
end RectangularH3.Binary.Cluster.Crossed4_24_32


/-! Critical-rank endpoint and exact residual; no bound on either long axis. -/
namespace RectangularH3.Four.PairedArithmetic
open Bins.Shape.Opposite.Asym

theorem first_two {b c : ℕ} (hs : Strict 4 b c) (hr : expected 4 b c≤2*(b+2)+1) :
    GridSpan 4 b c (expected 4 b c) := by
  by_cases hp : Paired b c
  · exact paired_D_two_iff35.mpr Binary.Cluster.Crossed4_24_32.certified_rank b c hs hp hr
  exact outside_paired hs hp

theorem after_two :
    (∀ b c : ℕ, Strict 4 b c → GridSpan 4 b c (expected 4 b c)) ↔
    (∀ b c : ℕ, Strict 4 b c → Paired b c → 16≤b → 2*(b+3)+1≤expected 4 b c →
      (¬ c∣3*expected 4 b c) → (¬ c∣4*expected 4 b c) →
      GridSpan 4 b c (expected 4 b c)) := by
  refine ⟨fun h b c hs _ _ _ _ _ => h b c hs,?_⟩
  intro h
  apply after_fifteen.mpr
  intro b c hs hb hp
  by_cases hd : c∣3*expected 4 b c ∨ c∣4*expected 4 b c
  · exact Wide29.every_through_four hs hd
  by_cases hr : expected 4 b c≤2*(b+2)+1
  · exact first_two hs hr
  have he : 2*(b+3)+1≤expected 4 b c := by
    obtain ⟨D,hh,_⟩ := paired_axis_bound35 hp
    omega
  exact h b c hs hp hb he (fun u => hd (.inl u)) (fun u => hd (.inr u))

#print axioms first_two
#print axioms after_two
end RectangularH3.Four.PairedArithmetic
