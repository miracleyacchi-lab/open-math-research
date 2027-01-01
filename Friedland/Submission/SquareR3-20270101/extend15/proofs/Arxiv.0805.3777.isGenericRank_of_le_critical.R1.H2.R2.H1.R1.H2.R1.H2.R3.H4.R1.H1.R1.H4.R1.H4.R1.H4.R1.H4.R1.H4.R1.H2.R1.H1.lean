import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib
section
namespace ResearchVerification.Friedland.GroupedCollisionGlue
open scoped BigOperators
variable {K I J C R : Type*} [Field K]
variable [Fintype I] [Fintype J] [Fintype C]
variable [Fintype R] [DecidableEq I] [DecidableEq J] [DecidableEq C]
def tangent (X : R → I → K) (Y : R → J → K) (Z : R → C → K) :
    Matrix (I × J × C) (R × (I ⊕ (J ⊕ C))) K :=
  fun q (t, d) =>
    match d with
    | .inl i => if i = q.1 then Y t q.2.1 * Z t q.2.2 else 0
    | .inr (.inl j) => if j = q.2.1 then X t q.1 * Z t q.2.2 else 0
    | .inr (.inr k) => if k = q.2.2 then X t q.1 * Y t q.2.1 else 0
theorem matrix_action (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (w : R × (I ⊕ (J ⊕ C)) → K) (i : I) (j : J) (k : C) :
    (tangent X Y Z).mulVec w (i,j,k) =
      ∑ t : R, (w (t,.inl i) * (Y t j * Z t k) +
        X t i * (w (t,.inr (.inl j)) * Z t k) +
        X t i * (Y t j * w (t,.inr (.inr k)))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro t _
  simp only [tangent, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
theorem modular_right_inverse_lift {Q D : Type*} [Fintype Q] [DecidableEq Q] [Fintype D]
    (p : ℕ) [Fact p.Prime]
    (A : Matrix Q D ℤ) (B : Matrix D Q ℤ)
    (h : A.map (Int.castRingHom (ZMod p)) * B.map (Int.castRingHom (ZMod p)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C₀ := A * B
  have hp : ((C₀.det : ℤ) : ZMod p) = 1 := by
    change (Int.castRingHom (ZMod p)) C₀.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C₀ = A * B from rfl,
      Matrix.map_mul, h, Matrix.det_one]
  have hn : C₀.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hp
    exact zero_ne_one hp
  have hu : IsUnit (C₀.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C₀.det : ℂ) ≠ 0
    exact_mod_cast hn
  have hs : Function.Surjective (C₀.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hs y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx
end ResearchVerification.Friedland.GroupedCollisionGlue
end
section
namespace ResearchVerification.Friedland.SquareWidthAnchors
open scoped Nat BigOperators
def expected (a m : ℕ) : ℕ := a*m*m ⌈/⌉ (a+m+m-2)
def BoundedSquare (a m : ℕ) : Prop :=
  let r := expected a m
  let D := 2*(a*m*m)+1
  ∃ x : Fin r → Fin a → Fin D,
  ∃ y : Fin r → Fin m → Fin D,
  ∃ z : Fin r → Fin m → Fin D,
    ∀ T : Fin a → Fin m → Fin m → ℂ,
      ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin m → ℂ,
      ∃ w : Fin r → Fin m → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))
end ResearchVerification.Friedland.SquareWidthAnchors
end
namespace ResearchVerification.Friedland.SquareH2.ModularKernelLift
open Matrix
open scoped BigOperators
theorem transport {Q D I J : Type} [Fintype D] [Fintype J]
    (M : Matrix I J ℂ) (A : Matrix D Q ℤ)
    (e : Q ≃ I) (c : D ≃ J)
    (he : ∀ i j,M (e i) (c j)=(A j i:ℂ))
    (hs : Function.Surjective (A.transpose.map (Int.castRingHom ℂ)).mulVec) :
    Function.Surjective M.mulVec := by
  intro T
  obtain ⟨v,hv⟩ := hs (fun q => T (e q))
  refine ⟨fun j => v (c.symm j),?_⟩
  funext i
  obtain ⟨q,rfl⟩ := e.surjective i
  change (∑ j,M (e q) j*v (c.symm j))=T (e q)
  rw [← c.sum_comp (fun j => M (e q) j*v (c.symm j))]
  simp only [Equiv.symm_apply_apply,he]
  exact congrFun hv q
end ResearchVerification.Friedland.SquareH2.ModularKernelLift

theorem Friedland.Binary.Word.sh_and (x y k : ℕ) :
    (x &&& y) >>> k = x >>> k &&& y >>> k := by
  apply Nat.eq_of_testBit_eq
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, implies_true]
namespace Friedland.Binary
def line (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 1 + (line w m <<< w)
def word (w x i : ℕ) := (x >>> (w*i)) % (1 <<< w)
def clean (w mask x j : ℕ) :=
  x ^^^ (((x >>> j) &&& mask) * word w x 0)
def sweep (w mask : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, used => used == (1 <<< w) - 1
  | m+1, x, ops, used =>
    let j := ops % 32768
    if j < w then
      (word w x 0).testBit j &&
      sweep w mask m (clean w mask x j >>> w) (ops >>> 15) (used ||| (1 <<< j))
    else sweep w mask m (x >>> w) (ops >>> 15) used
end Friedland.Binary

namespace Friedland.Binary
abbrev base (w : ℕ) := 2^w

theorem w_eq (w x i : ℕ) : word w x i=x/2^(w*i)%base w := by
  simp only [word,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul]
theorem w_zero (w x : ℕ) : word w x 0=x%base w := by simp [w_eq]
theorem w_step (w x i : ℕ) : word w x (i+1)=word w (x >>> w) i := by
  simp only [word,Nat.mul_succ,Nat.add_comm (w*i) w,Nat.shiftRight_add]
theorem w_lt (w x i : ℕ) : word w x i < base w := by
  rw [w_eq]
  exact Nat.mod_lt _ (by exact Nat.two_pow_pos _)
theorem w_bit (w x i j : ℕ) (hj : j<w) :
    (word w x i).testBit j=x.testBit (w*i+j) := by
  simp [word,Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,hj,Nat.testBit_shiftRight]

theorem w_xor (w x y i : ℕ) : word w (x ^^^ y) i=word w x i ^^^ word w y i := by
  have e (k : ℕ) : (x ^^^ y) >>> k = x >>> k ^^^ y >>> k := by
    apply Nat.eq_of_testBit_eq
    simp only [Nat.testBit_shiftRight,Nat.testBit_xor,implies_true]
  simp only [word,e,Nat.shiftLeft_eq,one_mul,Nat.xor_mod_two_pow]
theorem w_and (w x y i : ℕ) : word w (x &&& y) i=word w x i &&& word w y i := by
  simp only [word,Word.sh_and,Nat.shiftLeft_eq,one_mul,Nat.and_mod_two_pow]

theorem w_one (w : ℕ) (hw : 0<w) : 1<base w := Nat.one_lt_two_pow (by omega)

theorem w_pair (w y z : ℕ) (hz : z<base w) :
    word w (z+(y <<< w)) 0=z ∧ (z+(y <<< w)) >>> w=y := by
  rw [w_zero,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hz,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hz,zero_add]
  exact ⟨rfl,rfl⟩

theorem w_line (w m i : ℕ) (hw : 0<w) (hi : i < m) : word w (line w m) i=1 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [line]
    cases i with
    | zero => exact (w_pair _ _ _ (w_one w hw)).1
    | succ i =>
      rw [w_step,(w_pair _ _ _ (w_one w hw)).2]
      exact ih i (by omega)

theorem w_mul (w a x m : ℕ) (h : ∀ i,i < m → word w x i*a<base w)
    (i : ℕ) (hi : i < m) : word w (x*a) i=word w x i*a := by
  induction i generalizing m x with
  | zero =>
    rw [w_zero,w_zero,← Nat.mod_mul_mod]
    apply Nat.mod_eq_of_lt; simpa only [w_zero] using h 0 hi
  | succ i ih =>
    have eq : x*a=word w x 0*a+(((x >>> w)*a) <<< w) := by
      rw [w_zero,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
      calc
        _ = (x%base w + base w*(x/base w))*a := by rw [Nat.mod_add_div]
        _ = _ := by unfold base;ring
    rw [eq,w_step,(w_pair _ _ _ (h 0 (by omega))).2,w_step]
    apply ih _ (m-1) _ (by omega)
    intro k hk
    rw [← w_step]
    exact h _ (by omega)

theorem w_mask (w x m i j : ℕ) (hw : 0<w) (hi : i < m) (hj : j<w) :
    word w ((x >>> j) &&& line w m) i =
    if (word w x i).testBit j then 1 else 0 := by
  rw [w_and,w_line _ _ _ hw hi,Nat.and_one_is_mod,w_bit _ _ _ _ hj]
  have eq : (word w (x >>> j) i).testBit 0=x.testBit (w*i+j) := by
    rw [w_bit _ _ _ _ hw,Nat.testBit_shiftRight,Nat.add_zero,add_comm j]
  simp only [← eq,Nat.testBit_zero,decide_eq_true_eq]
  split <;> omega

theorem w_clean (w x m i j : ℕ) (hw : 0<w) (hi : i < m) (hj : j<w) :
    word w (clean w (line w m) x j) i =
      if (word w x i).testBit j then word w x i ^^^ word w x 0 else word w x i := by
  unfold clean
  rw [w_xor,w_mul _ _ _ m _ i hi,w_mask _ _ _ _ _ hw hi hj]
  · split <;> simp
  · intro k hk
    rw [w_mask _ _ _ _ _ hw hk hj]
    split
    · rw [one_mul]; exact w_lt _ _ _
    · rw [zero_mul];exact Nat.two_pow_pos _
end Friedland.Binary

namespace Friedland.Binary
def catRows (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | m+1,s => f s + (catRows w f m (s+1) <<< w)

def spread (w : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | m+1,x => (x%2) + (spread w m (x >>> 1) <<< w)

def product (a b c x y z : ℕ) :=
  spread (b*c) a x * (spread c b y * (z % (1 <<< c)))

abbrev Point := ℕ × ℕ × ℕ

def row (a b c : ℕ) (P : Array Point) (k : ℕ) : ℕ :=
  let v := P[k/(a+(b+c))]?.getD (0,0,0)
  let j := k%(a+(b+c))
  if j<a then product a b c (1 <<< j) v.2.1 v.2.2
  else if j<a+b then product a b c v.1 (1 <<< (j-a)) v.2.2
  else product a b c v.1 v.2.1 (1 <<< (j-(a+b)))

def verify (a b c r : ℕ) (P : Array Point) (m op : ℕ) : Bool :=
  let M := r*(a+(b+c))
  let w := a*(b*c)
  decide (m ≤ M) && sweep w (line w M) m (catRows w (row a b c P) M 0) op 0
end Friedland.Binary

namespace Friedland.Binary
abbrev F := ZMod 2
variable {w : ℕ}
def coeff (x i : ℕ) : F := if x.testBit i then 1 else 0
def value (v : Fin w → F) (x : ℕ) := ∑ i, coeff x i.val*v i

theorem plus (v : Fin w → F) (x y : ℕ) :
    value v (x ^^^ y)=value v x+value v y := by
  unfold value
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul]
  apply congrArg (· * v i)
  unfold coeff
  rw [Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

def Ok (v : Fin w → F) (used row : ℕ) : Prop :=
  value v row=0 ∧ ∀ k : Fin w, used.testBit k.val=true → row.testBit k.val=false

theorem insert_ok (v : Fin w → F) (used r x : ℕ) (hr : Ok v used r) (hx : Ok v used x)
    (j : ℕ) (hp : r.testBit j=true) :
    Ok v (used ||| (1 <<< j)) (if x.testBit j then x ^^^ r else x) := by
  refine ⟨?_,?_⟩
  · split
    · rw [plus,hx.1,hr.1,add_zero]
    · exact hx.1
  intro k hk
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq] at hk
  rcases hk with hu|rfl
  · split <;> simp [Nat.testBit_xor,hx.2 k hu,hr.2 k hu]
  · cases h : x.testBit k.val <;> simp [Nat.testBit_xor,h,hp]

theorem solve_pivot (v : Fin w → F) (used r : ℕ) (hr : Ok v used r) (j : ℕ)
    (hj : j<w) (hp : r.testBit j=true)
    (ih : ∀ k : Fin w,(used ||| (1 <<< j)).testBit k.val=false → v k=0) :
    ∀ k : Fin w,used.testBit k.val=false → v k=0 := by
  let t : Fin w := ⟨j,hj⟩
  have other (k : Fin w) (hk : k≠t) (hu : used.testBit k.val=false) : v k=0 := by
    have h : j≠k.val := fun e => hk (Fin.ext e.symm)
    apply ih
    simp [Nat.testBit_or,Nat.shiftLeft_eq,hu,h]
  intro i hi
  by_cases h : i=t
  · subst i
    have e := hr.1
    unfold value at e
    rw [Finset.sum_eq_single t] at e
    · simpa [coeff,t,hp] using e
    · intro k _ hk
      cases hu : used.testBit k.val with
      | false => rw [other k hk hu,mul_zero]
      | true => simp [coeff,hr.2 k hu]
    · simp
  · exact other i h hi

theorem sweep_sound (v : Fin w → F) (hw : 0<w) (M m x ops used : ℕ) (hm : m ≤ M)
    (hx : ∀ i,i < m → Ok v used (word w x i))
    (hc : sweep w (line w M) m x ops used=true) :
    ∀ k : Fin w,used.testBit k.val=false → v k=0 := by
  induction m generalizing x ops used with
  | zero =>
    have he : used = (1 <<< w)-1 := eq_of_beq hc
    intro k hk
    simp [he,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,k.isLt] at hk
  | succ m ih =>
    rw [sweep] at hc
    split at hc
    next hj =>
      obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp hc
      have hr := hx 0 (by omega)
      apply solve_pivot v used (word w x 0) hr _ hj hp
      refine ih _ _ _ (by omega) ?_ ht
      intro i hi
      rw [← w_step,w_clean _ _ _ _ _ hw (by omega) hj]
      exact insert_ok v _ _ _ hr (hx (i+1) (by omega)) _ hp
    next =>
      refine ih _ _ _ (by omega) ?_ hc
      intro i hi
      rw [← w_step]
      exact hx (i+1) (by omega)

theorem detect (v : Fin w → F) (hw : 0<w) (M m x ops : ℕ) (hm : m ≤ M)
    (hx : ∀ i,i<M → value v (word w x i)=0)
    (hc : sweep w (line w M) m x ops 0=true) : v=0 := by
  funext k
  exact sweep_sound v hw M m x ops 0 hm
    (fun i hi => ⟨hx i (by omega),by simp⟩) hc k (by simp)
end Friedland.Binary

namespace Friedland.Binary

theorem spread_step (w m x y : ℕ) :
    spread w (m+1) x*y=x%2*y + ((spread w m (x >>> 1)*y) <<< w) := by
  rw [spread,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  ring

theorem lo (w x y : ℕ) (hy : y<base w) : x%2*y<base w := by
  have h : x%2 ≤ 1 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_right y h) (by simpa)

theorem spread_bound (w m x y : ℕ) (hy : y<base w) :
    spread w m x*y<base (m*w) := by
  induction m generalizing x with
  | zero => simp [spread,base]
  | succ m ih =>
    rw [spread_step,Nat.shiftLeft_eq]
    have t := Nat.mul_le_mul_right (base w) (ih (x >>> 1))
    rw [Nat.succ_mul] at t
    have h := lo w x y hy
    change _ < 2^((m+1)*w)
    rw [Nat.succ_mul,pow_add]
    unfold base at *
    omega

theorem spread_digit (w m x y i : ℕ) (hy : y<base w) (hi : i < m) :
    word w (spread w m x*y) i=if x.testBit i then y else 0 := by
  induction m generalizing i x with
  | zero => omega
  | succ m ih =>
    rw [spread_step]
    cases i with
    | zero =>
      rw [(w_pair _ _ _ (lo w x y hy)).1]
      simp only [Nat.testBit_zero,decide_eq_true_eq]
      split
      next h => rw [h,one_mul]
      next h => rw [show x%2=0 by omega,zero_mul]
    | succ i =>
      rw [w_step,(w_pair _ _ _ (lo w x y hy)).2,ih _ _ (by omega),
        Nat.testBit_shiftRight,add_comm 1]

theorem spread_bit (w m x y i j : ℕ) (hy : y<base w) (hi : i < m) (hj : j<w) :
    (spread w m x*y).testBit (j+w*i)=(x.testBit i && y.testBit j) := by
  rw [add_comm j,← w_bit _ _ _ _ hj,spread_digit _ _ _ _ _ hy hi]
  cases x.testBit i <;> simp

theorem z_bound (c z : ℕ) : z%(1 <<< c)<base c := by
  rw [Nat.shiftLeft_eq,one_mul]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem product_bound (a b c x y z : ℕ) : product a b c x y z < base (a*(b*c)) :=
  spread_bound _ _ _ _ (spread_bound _ _ _ _ (z_bound c z))

theorem product_bit (a b c x y z i j k : ℕ) (hi : i<a) (hj : j<b) (hk : k<c) :
    (product a b c x y z).testBit (k+c*j+b*c*i) =
      (x.testBit i && (y.testBit j && z.testBit k)) := by
  have h : k+c*j < b*c := by
    have hh := Nat.mul_le_mul_right c hj
    rw [Nat.succ_mul,mul_comm j] at hh
    omega
  unfold product
  rw [spread_bit _ _ _ _ _ _ (spread_bound _ _ _ _ (z_bound c z)) hi h,
    spread_bit _ _ _ _ _ _ (z_bound c z) hj hk]
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,hk,decide_true,Bool.true_and]

theorem row_lt (a b c : ℕ) (P : Array Point) (i : ℕ) : row a b c P i<base (a*(b*c)) := by
  unfold row
  dsimp only
  split
  · exact product_bound ..
  · split <;> exact product_bound ..

theorem row_at (w : ℕ) (f : ℕ → ℕ) (hf : ∀ i,f i<base w)
    (m s i : ℕ) (hi : i < m) : word w (catRows w f m s) i=f (s+i) := by
  induction m generalizing s i with
  | zero => omega
  | succ m ih =>
    rw [catRows]
    cases i with
    | zero => exact (w_pair _ _ _ (hf s)).1
    | succ i =>
      rw [w_step,(w_pair _ _ _ (hf s)).2,ih _ _ (by omega)]
      congr 1
      omega
end Friedland.Binary

namespace Friedland.Binary

def jac (a b c r : ℕ) (P : Array Point) :
    Matrix (Fin (r*(a+(b+c)))) (Fin (a*(b*c))) ℤ :=
  fun i j => if (row a b c P i.val).testBit j.val then 1 else 0

theorem jac_kernel (a b c r : ℕ) (P : Array Point) (m op : ℕ)
    (hw : 0 < a*(b*c)) (hc : verify a b c r P m op=true)
    (v : Fin (a*(b*c)) → F) (hv : ((jac a b c r P).map (Int.castRingHom F)).mulVec v=0) :
    v=0 := by
  unfold verify at hc
  obtain ⟨hm,hs⟩ := Bool.and_eq_true_iff.mp hc
  apply detect v hw (r*(a+(b+c))) m _ op (of_decide_eq_true hm) _ hs
  intro i hi
  rw [row_at _ _ (row_lt a b c P) _ _ _ hi,zero_add]
  refine Eq.trans ?_ (congrFun hv ⟨i,hi⟩)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coeff,Matrix.map_apply,jac,apply_ite,map_one,map_zero]

def axis (a b c : ℕ) : Fin a × Fin b × Fin c ≃ Fin (a*(b*c)) :=
  ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv).trans finProdFinEquiv
def arm (a b c : ℕ) : Fin a ⊕ (Fin b ⊕ Fin c) ≃ Fin (a+(b+c)) :=
  ((Equiv.refl (Fin a)).sumCongr finSumFinEquiv).trans finSumFinEquiv
def index (a b c r : ℕ) :
    Fin r × (Fin a ⊕ (Fin b ⊕ Fin c)) ≃ Fin (r*(a+(b+c))) :=
  ((Equiv.refl (Fin r)).prodCongr (arm a b c)).trans finProdFinEquiv

def point (P : Array Point) (k : ℕ) := P[k]?.getD (0,0,0)
variable {a b c r : ℕ}
theorem packed_arm (P : Array Point) (t : Fin r) (d : Fin a ⊕ (Fin b ⊕ Fin c)) :
    row a b c P (index a b c r (t,d)).val =
    match d with
    | .inl i => product a b c (1 <<< i.val) (point P t.val).2.1 (point P t.val).2.2
    | .inr (.inl j) => product a b c (point P t.val).1 (1 <<< j.val) (point P t.val).2.2
    | .inr (.inr k) => product a b c (point P t.val).1 (point P t.val).2.1 (1 <<< k.val) := by
  have hi := (arm a b c d).isLt
  rw [show (index a b c r (t,d)).val=(arm a b c d).val+(a+(b+c))*t.val from rfl]
  unfold row
  simp only [Nat.add_mul_div_left _ _ (by omega : 0<a+(b+c)),Nat.div_eq_of_lt hi,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  rcases d with i|j|k
  · change (if i.val<a then _ else _) = _
    rw [if_pos i.isLt]
    rfl
  · have e : (arm a b c (.inr (.inl j))).val = a+j.val := rfl
    rw [e,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
    rfl
  · have e : (arm a b c (.inr (.inr k))).val = a+(b+k.val) := rfl
    rw [e,if_neg (by omega),if_neg (by omega),← add_assoc,Nat.add_sub_cancel_left]
    rfl

def unit (x i : ℕ) : ℤ := if x.testBit i then 1 else 0

theorem jac_entry (P : Array Point) (t : Fin r) (d : Fin a ⊕ (Fin b ⊕ Fin c))
    (i : Fin a) (j : Fin b) (k : Fin c) :
    jac a b c r P (index a b c r (t,d)) (axis a b c (i,j,k)) =
    match d with
    | .inl u => if u=i then unit (point P t.val).2.1 j.val*unit (point P t.val).2.2 k.val else 0
    | .inr (.inl u) => if u=j then unit (point P t.val).1 i.val*unit (point P t.val).2.2 k.val else 0
    | .inr (.inr u) => if u=k then unit (point P t.val).1 i.val*unit (point P t.val).2.1 j.val else 0 := by
  unfold jac
  rw [packed_arm,show (axis a b c (i,j,k)).val=k.val+c*j.val+b*c*i.val from rfl]
  rcases d with u|u|u <;>
    simp only [product_bit _ _ _ _ _ _ _ _ _ i.isLt j.isLt k.isLt,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow,Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,unit] <;>
    split_ifs <;> simp_all
end Friedland.Binary

namespace Friedland.Binary

def groupRows (w d : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | r+1,s => catRows w f d s + (groupRows w d f r (s+d) <<< (w*d))

theorem cat_add (w : ℕ) (f : ℕ → ℕ) (u v s : ℕ) :
    catRows w f (u+v) s =
      catRows w f u s + (catRows w f v (s+u) <<< (w*u)) := by
  induction u generalizing s with
  | zero => simp [catRows]
  | succ u ih =>
    rw [Nat.succ_add,catRows,ih,catRows]
    rw [show s+1+u=s+(u+1) by omega]
    simp only [Nat.shiftLeft_eq,Nat.mul_succ,pow_add]
    ring

theorem grouped (w d : ℕ) (f : ℕ → ℕ) (r s : ℕ) :
    groupRows w d f r s=catRows w f (r*d) s := by
  induction r generalizing s with
  | zero => simp [groupRows,catRows]
  | succ r ih =>
    rw [groupRows,ih,Nat.succ_mul,add_comm (r*d) d,cat_add]

def fast (a b c r : ℕ) (P : Array Point) (m op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  decide (m ≤ r*d) && sweep w (line w (r*d)) m
    (groupRows w d (row a b c P) r 0) op 0

theorem of_fast (a b c r : ℕ) (P : Array Point) (m op : ℕ) :
    fast a b c r P m op = verify a b c r P m op := by
  simp only [fast,verify,grouped]
end Friedland.Binary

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

theorem bounded (a m : ℕ) (P : Array Point) (l op : ℕ)
    (ha : 0 < a) (hm : 0 < m)
    (hc : verify a m m (expected a m) P l op=true) : BoundedSquare a m := by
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
  have hs := surjective (jac a m m r P) (jac_kernel a m m r P l op (by positivity) hc)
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

namespace Friedland.Binary

def geometric (w m : ℕ) := ((1 <<< (w*m))-1)/((1 <<< w)-1)

theorem geo_eq (w m : ℕ) (h : 0<w) : geometric w m = line w m := by
  have e (n : ℕ) : line w n * (2^w-1) + 1=2^(w*n) := by
    induction n with
    | zero => simp [line]
    | succ n ih =>
      rw [line,Nat.shiftLeft_eq,Nat.mul_succ,pow_add,← ih]
      have hb : 2^w-1+1=2^w := Nat.sub_add_cancel (Nat.two_pow_pos w)
      calc
        _ = (2^w-1+1)+line w n*(2^w-1)*2^w := by ring
        _ = _ := by rw [hb];ring
  unfold geometric
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [← e m,Nat.add_sub_cancel,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt (w_one w h))]

def short (a b c r : ℕ) (P : Array Point) (m op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  decide (m ≤ r*d) && sweep w (geometric w (r*d)) m
    (groupRows w d (row a b c P) r 0) op 0

theorem of_short (a b c r : ℕ) (P : Array Point) (m op : ℕ) (h : 0 < a*(b*c)) :
    short a b c r P m op = verify a b c r P m op := by
  simp only [short,verify,grouped,geo_eq _ _ h]
end Friedland.Binary

namespace Friedland.Binary.PivotSteps
abbrev State := ℕ × ℕ × ℕ

def advance (w mask : ℕ) : ℕ → State → Option State
  | 0, z => some z
  | n+1, (x,ops,used) =>
    let j := ops % 32768
    if j < w then
      if (word w x 0).testBit j then
        advance w mask n (clean w mask x j >>> w,ops >>> 15,used ||| (1 <<< j))
      else none
    else advance w mask n (x >>> w,ops >>> 15,used)

def pass (w mask n : ℕ) (z : State) : Bool := sweep w mask n z.1 z.2.1 z.2.2

theorem append (w mask n m : ℕ) (z t : State)
    (h : advance w mask n z=some t) (ht : pass w mask m t=true) :
    pass w mask (n+m) z=true := by
  induction n generalizing z with
  | zero =>
    simp only [advance,Option.some.injEq] at h
    rw [zero_add,h]
    exact ht
  | succ n ih =>
    obtain ⟨x,op,u⟩ := z
    simp only [Nat.succ_add,pass,sweep]
    rw [advance] at h
    by_cases hj : op % 32768 < w
    · simp only [hj,↓reduceIte] at h ⊢
      split at h
      next hp =>
        apply Bool.and_eq_true_iff.mpr
        exact ⟨hp,ih _ h⟩
      next => contradiction
    · simp only [hj,↓reduceIte] at h ⊢
      exact ih _ h

end Friedland.Binary.PivotSteps

namespace Friedland.Binary.PivotSteps

theorem join (w : ℕ) (f : ℕ → ℕ) (u v s x y : ℕ)
    (h : catRows w f u s = x) (g : catRows w f v (s+u) = y) :
    catRows w f (u+v) s = x + (y <<< (w*u)) := by
  rw [cat_add,h,g]

theorem verify_of_pass (a b c r : ℕ) (P : Array Point) (m op : ℕ)
    (hw : 0 < a*(b*c)) (hm : m ≤ r*(a+(b+c))) (mm : ℕ) (heq : geometric (a*(b*c)) (r*(a+(b+c))) = mm) (startWord : ℕ)
    (he : catRows (a*(b*c)) (row a b c P) (r*(a+(b+c))) 0 = startWord)
    (hp : pass (a*(b*c)) mm m
      (startWord,op,0) = true) :
    verify a b c r P m op = true := by
  rw [← of_short a b c r P m op hw]
  simp only [short,grouped,he,heq]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex20825
def P : Array Point := #[(17612,302595367,27657007285),(74607,3728367030,15195851596),(111075,1945614991,12931573276),(105155,29008833089,12181777120),(100110,5502697835,9326597109),(8272,1153807479,2086422590),(33433,20604193855,24881033613),(15456,9382829286,16890557773),(64938,1246761693,21373097295),(99741,5014246811,81222025),(58916,18276014064,11560778147),(61899,8383594291,6786351428),(85406,11410252811,6844229379),(49757,24258846308,9184769506),(103380,14149738736,29992688917),(27520,11607688357,14074239894),(12303,15017325919,15307572420),(63945,490445120,17919351834),(3716,14224952859,4678281231),(117089,14359546573,2087339944),(109546,7714633185,17942561374),(51094,1109909026,18542411619),(56724,31153365515,25310394044),(79619,20315849126,16838142420),(99914,8490026265,25469619397),(100553,21326932921,24219796659),(277,27623750217,5264472754),(91205,4189970086,14229161717),(58378,967974038,15835326931),(34909,6001423822,8403274150),(94574,21626560700,15946552638),(105097,8417677705,18627064836),(29985,23388968176,32690227595),(77484,23649418408,33192455243),(123899,19012381508,11396299374),(13400,7869431960,25651064117),(118152,34260851698,942612965),(41607,28478948161,3958256930),(4010,20165090048,20457763768),(2926,6231331963,32836263752),(3336,23724950253,5878479324),(85138,13016758565,27967245691),(70965,20078553688,33468447001),(1207,12040449092,9465438907),(123097,24308758520,22757820332),(115506,1830941902,27056430786),(49966,11757263593,10962121646),(89979,30604576809,22184273649),(28391,30975869760,24486793821),(127015,8793688580,19176077038),(55328,26073573377,26134760918),(95139,8918268346,30594099579),(3807,34004013327,32667972940),(69158,22754220481,19387272966),(29058,13564397457,5915019123),(100100,11016336536,9259001253),(57395,560025635,6127856973),(123099,32473033604,21224411089),(64988,3652984216,28860452227),(72465,28306342615,3359818139),(30551,30999314444,23600956243),(45312,21048831530,23165366736),(30261,6274313689,11325712458),(88716,29325663693,18829036387),(28677,33800904807,7926211837),(99739,24824985127,23812255982),(60242,19855474096,4270533498),(124813,13045634063,32316081112),(37983,9450678078,26158076512),(121440,4720278000,22570843080),(2817,23937496446,9023925742),(54550,16735622448,33229764732),(109784,6835050957,30424345466),(120098,2114630382,8481791109),(72936,25503317802,29932608641),(120874,10265231869,28419380478),(84187,15050026545,25627215824),(13108,8663808886,24423886448),(24368,28398875046,13237124797),(82491,31792742535,33719661071),(130095,1208396418,31099816489),(94849,4969128125,16539922608),(112715,12273026862,29807060585),(38849,33548586815,16765086700),(15846,28189332937,6001100024),(97406,9170369970,12498716342),(43608,6138540860,6176716822),(117385,22619597510,32737969661),(94567,26183860543,32160571317),(127567,31693567427,910598060),(93218,10941972590,19032118937),(65641,33992280875,15178648684),(122742,25072699450,3905396766),(126775,15179831947,11426802182),(55327,33363096263,5487561343),(66548,6582125063,23101982715),(108795,21755395619,2402493572),(119300,173518646,8417294645),(87859,4866271020,15154204371),(24884,30780108812,2487140955),(39764,6606556238,21607157522),(37246,26920897699,21359265278),(77016,18606801118,26810213172),(127593,27942578254,5413362998),(115669,9686402049,9332329366),(65453,10045291066,17817287193),(110913,9079186825,9450848989),(123328,26779935023,18516186642),(66229,21234296409,11843027291),(51558,33412869190,25049773669),(77202,33136139267,27687062238),(111843,6394316500,29468806127),(4526,19670765785,33737351347),(62945,3308212159,17901335921),(31817,1377507498,14418013763),(97483,1746329095,27573546333),(104518,27402880224,26292930829),(52991,30027118700,18077282095),(54305,26402574363,16659877062),(87130,9126879601,9469637268),(22677,17672456230,3481335634),(48120,28292701590,29652530672),(71933,16862752164,103726227),(115702,17509085457,23919998188),(92149,6658379382,17236631448),(101691,2430807683,31337853513),(88407,12679801010,28664242064),(96760,31631969420,33175683707),(49114,18449257972,7084051507),(11334,32359547127,17502780171),(57536,13375885824,18785015579),(87001,12441486964,12049440113),(66641,26232503549,19057496523),(14147,25966305961,11498756671),(102033,1270184797,20438075184),(21457,24110558790,1390228695),(68281,62483858,13417051689),(110095,1776116884,15968549465),(51545,33612929378,10094086932),(48566,3392501097,15201157764),(64186,5102086537,27227365959),(96046,33438519972,24615031492),(3877,15405158103,15339110805),(61515,695869912,21960577402),(5700,6231605074,16826875956),(40440,7219367756,5937301159),(92194,22157499028,2391818202),(111189,3629328567,12862700526),(128869,31933523515,19909462444),(80585,17028230185,33166974876),(77750,33528607931,28941915854),(75783,32396618100,20308239780),(51590,12104721557,30918951018),(84825,10953064612,16850481864),(22329,15941247631,28350359208),(22098,1350594306,15105024039),(65830,22366534470,25501267681),(29746,1363292807,33123342128),(128723,117091762,12831583662),(1613,33444308825,7313865037),(100995,12565372108,19109976557),(26152,20300093055,20052516917),(70729,14260370632,9437594169),(120598,10270422397,2259971842),(112760,1711781398,15799244119),(71872,30340473516,15373174876),(30432,31427776935,17052362946),(53013,32647965838,27212956599),(67342,1957895164,19849727499),(45066,5368978945,25660222965),(124842,20552000984,33069116784),(111079,33405910424,25630195887),(75733,21007584416,13175867572),(46305,25201209550,25716689936),(60180,23488832986,22538405133),(119244,10118199865,25628088659),(35295,17966804888,22724182351),(86405,9482587311,12974135489),(71827,5150593086,24572729110),(79816,1548179324,22145216426),(125452,12111709209,33409937584),(95604,30448804737,27476269549),(749,16120243553,26930556059),(50291,21863481363,26534956835),(102716,23941677704,26085109568),(112323,31520265834,20513096488),(107543,13861690122,8633434327),(125128,12741441771,12509778891),(116154,8766252694,24903497563),(123006,9392289683,27535636333),(97060,29174560945,20122061068),(67175,32551585607,5599215050),(106056,12547109017,27754382564),(16941,9645844277,13998805338),(67985,17613435908,13613422436),(101896,19805776747,2191835439),(73579,20648346043,18343034270),(26934,4690292955,21898449486),(55849,945560372,15421665174),(124482,7766432012,8889526992),(7357,1725604710,21762594587),(63059,18331194524,1900452286),(114034,3726124872,17884839784),(47807,3131758162,33115246063),(74711,21567238742,22169019801),(72667,8632527623,13284563374),(26194,28994159147,24206317472),(123341,14427617102,18364402209),(66155,27783432177,5602369451),(54186,7984838523,6563108593),(63561,17613379388,31083681302),(106608,29110197010,10024219277),(46766,1409151101,294437951),(54320,32252069187,28772823558),(45362,7152183331,21089748771),(208,26541035706,11419394422),(70580,30707138993,19189641722),(70794,26377705609,23869928982),(81723,12307424857,4508609201),(103081,1312640272,22749910281),(80276,20226392531,24632008694),(43403,33649733724,30049164434),(60051,11175043858,10978976976),(78625,30607224672,18708240078),(3667,5182911214,7472576961),(105457,32407645493,18865897813),(30095,3103665996,6011732920),(83280,11938907201,27846953054),(23228,33591067380,26884441591),(72189,28447834321,11211589412),(76607,32951840887,7370388497),(23696,28144712468,31176169169),(112855,25527029088,24094552796),(12007,25713691488,26818752682),(104653,5177300285,2838287071),(72225,14168780899,33723104377),(104478,6603479208,20909753156),(111579,21683394932,10319081704),(107013,25177523449,16870621377),(122022,9652066651,29777540075),(33462,3340524786,26836787439),(4255,32994264420,5450706366),(110330,27688344156,21786390535),(123676,19027441326,7440273052),(88227,18254555118,33805915761)]
def ops : ℕ := 0x10006001800100050008001c005000c00120020005800d001c004000780110024004c00b00150028005c00c80180038006800e801f003c00840118020fffe006c0110024004a00980138028005200a8015802e005a00b00178031006000d001a8033006400d801b8038007800e401d003d007c0108020003b0086011401f8046008e0104022004900900128025804d00980148027805300a20138028005500a8015bfff805700b2016002d005c00b6017802e806000be0184031806600d00188032806a00c8019c034806b00d801b4039806f00dc01c0039007400ea01d8038ffff00ee01e003d007900f801ec03f007d00fe021004080800104021804180850112021c04400900114022c048808c011a023804780930130026404a0092012e025404d809c0134027404b00a0013c027c05180a20142029005280a8014c029c054ffff015802ac05500b0015c02bc05900b1015a02cc05a80b6016e02ec05d00b4017c02e005c80bd017802fc06000c1018c030806480c3018a032806380c40190033bfff80cc0196033c06800d2019a035406a00d301ac034406b80d801b2036806e00db01be037806e80e001c2038807180e901cc039007280e801d403ac07380ec01de03b807680f001ea03c407b00f201e803cc07d00f701f203e007e00fb01fa03f807f8101fffe04000818106020804140810109020e0428084010c021e0434085810e022604440880112022a045008b01180232047408d811c022e046808f8120023dfffc09081240244048c0928127024c04a0094812a025804b8096812f025604c80998130026204d409a0137027204e009b013a027c04f409e013f027605000a10141028605140a38146029005100a5014902a0052c0a6014d029e054c0ab014e02a9fffc0a8815202aa05640ab815b02b005680b0015e02b805740af816102c805880b1816502cc05a40b6016802da059c0b5816a02dc05bc0b8017102e805c80ba817602f205f00b9ffff02ee05e00bf817b02f405f40bf0180030606100c08182030a061c0c401860312062c0c6018a031a06380c78197032606400c88195032c06600ca0199033606680c9019d033c067c0ce01a0034206880d381a4034a068c0d481a6fffe06a00d681aa035606c40d801ac035c06c80d981af036806d40db01b7037006e40de01bb037406f80de81c0037e07080e081c7038607100e401c5038c07280e601cdfffe072c0e481d003a407380e881d5039e07500eb01db03b007680eb81d303b207700ef01dd03ca077c0f101e003c607900f081e603ce07a00f481ea03da07ac0f701ef03e207b00f901f403e007cc0fb81f503f007d80fc81fa03f607f00ff01fdfffe080010201ff0402080c1010205040c081c104020b04120828106020d041c083c10882100424084c10a82190428085810b82180438086c10f021d0434087ffff8220044208881118224044e0894113022b045008b4114822a046608c01160232045c08bc1188235046808d811b8239047408e011d823f047808f41200242047c09041228244048e090c124024b048c0924126024a049c0934127825204a00950129ffff04a2095412b025b04ae097412c025904b4097812f825c04c00984131826204c80994133826604d609a4135026c04d009b4137026f04e009c4139827404edfffc139027504ee09e013e027904f409ec13e827f050209f8141028305080a001440285050e0a18144828a05180a3c145829005280a381488292051a0a4c14a8296052e0a6014c829c05360a6814f02a0054a0a7414f82a405420a8815182a6054ffffc15402a905540ab815682ac05560abc15882b305600ad415a02b2056c0adc15e02bb05720af415f02b805800ae816082c405860b1416102c8057e0b2416502c605980b37fff82ce05960b1c16802d105a40b4c16a02d505ae0b6016782d605b40b6416d82de05b80b8416e82e005c80b7c17102e305ca0b9c17302e805d40ba417602ed05dc0bc417582f005de0bc817a02f605e60bd417e02f805ee0be417f82fdfffe0bec17d030006020c0817f0304060a0c0c184030906140c18183830b06180c34187831006220c381890314062a0c5818b831806260c7018d031906360c7818e8320fffe0c8418f8322064a0c8c1930324064e0ca81940329065a0cbc195832c06600cb8198833306640cd019a8337066c0ce019c833b06740cf419f833c06800cf81a1034106860d101a2834606920d201a6034e069e0d1c1a5034b069a0d401a8835406a60d4bfff835606aa0d5c1ac835806b40d6c1ae035d06bc0d801b1035f06c20d941b2036306cc0da01b5036706d20dbc1b7036c06e00db41b5837106e60dd41bb8372fffe0de41ba037a07000dd81bc038406f60e081be038106fa0e0c1bf0385070e0e181bf839107120e201c7838b071a0e4c1c5038e07240e401ca0396072a0e601cb839b07420e681cf039907380e801ce83a207460e901d2839f074e0eaffff83a6075a0ea01d703b007520eb01d883aa07660ed41db03b207680ee41dc03bb076e0ee81df83be07780ef41e083c707800f081e283c607940f0c1e403cb07a1fffc1e203ce07920f301e903cd07a60f3c1ea83d607b60f5c1ec03d407b40f741ee03df07b20f841ef03e20994132426584cc09a0133826684cf09aa134426904d409a6136026d84d609ae136826e04dd09b2137c27104e009c2137827284e907c1fffc27204e309cc13b027384e809d413ac27684ee09e013bc27a04f109e413cc27b04f509ee13f027c84f809f413f827f850009f6140427e85020a0a140c2830504fffe141c28485080a161428286850e0a1e143028805110a26144828b05170a28145428e051e0a34146c28c051d0a40146429105210a46147c29205270a4a149829485280a5814a8295852f0a6014b429885320a6814cc29a85380a6c14ec29703e3fffe14f029c853d0a7e14dc29d053e0a8215002a105430a8a15182a205480a92151c2a6054f0aa215342a5054b0a9c15542a905500aa615502ac85580aae15682aeffff0aac156c2af855c0abc15802b105640ac615ac2b085690aca15982b605670ad015b42b7056a0ae215c02b785720ae615d82bc85740af615dc2ba857a0af815e02bf057d0afe16042c005820b0a16102c185880b14162c2c485860b18161c1f2858d0b21fffc2c7858e0b2216482ca85960b26165c2ca05990b3016682cd859f0b3c16742d185a00b3816942d205a20b4c16842d385a90b5016a82d605ae0b6016cbfff85ab0b5a16bc2da05b70b6216cc2db05b80b7216ec2dd05b50b7c16f42e005bc0b7e17082e285c30b8217102e585c60b8e17202e485ca0b9817342e705cf0ba017502ea85d10ba617482eb05d80bae17642ee05da0bb617802ef85dd0bc20f902ef7fff0bc617882f205e60bce17942f505eb0bd817a02f685e90bde17b82f805f30bee17c42f905f40bf617d82fa85fa0bf217e02fe05fe0bfe18042fe86020c01fffc30286030c081818303860a0c16183030406090c1c183430886100c26185430786120c28185830c06170c38186430d06200c42186c30f86240c3a187831386250c4c188c31406220c5218b8315062d0c5818c831586310c5e18cc318063507cffffc31a06360c7018e831d86370c7218f031e86410c7e18f832186400c88190832386450c8c1924324064b0c94193c326864c0c9c195032806520caa19583288653fffe195c32d86590cb4196032e065d0cbc197c33086600ccc198c33206620cce19a033586650cd419a4336066d0cde19b833806740ce419c433986770cec19e033d06750cf219f033d867d0cfc1a1433f86800d041a0434306830d081a2434383e6fffe1a2834586880d181a3834686910d261a3c34806940d2c1a7034c06990d241a5434b869a0d3c1a7434d86a20d481a8034f86a30d421aa035286a60d4e1aa435706aafffe1aac35606ad0d5e1acc35a86b10d601ac835d06b90d6c1ad035b86b80d7a1af035d86be0d7e1b0036086c20d8c1b1036386c30d8a1b2036706c90d961b2836606cf0d9a1b4036906d40da61b4436b06da0db21b5436b86db0db01b701f486df0dc3fffc36e86de0dc61b8037106e50dc81b9c37306e80dd81bac37486ea0ddc1bbc37806ed0de21bd437b06f20de61bd037b86f80df21be837f06fd0df81bec38007020dfffffc38087030e081c1438307070e101c3038587090e141c34388070e0e1e1c4438907170e261c5438a07160e301c6838d871c0e321c7438f071f0e401c8439107270e4c1c9039187250e501ca839607300e5e1ca439587320e5a0faffff87310e5c1ccc39a87370e681ce439b073a0e7a1ce039e073b0e7e1cf83a007430e8a1d103a087420e8c1d203a387490e9c1d2c3a6074a0e9a1d4c3a807510ea5fffc3a787550eb01d583aa075b0eae1d683ae075f0eb21d883ae87600ec61d9c3af07610ed01d943b4876a0ec81dac3b3076d0edc1db03b8076f0ee21dd83b907740eee1dd43b987780efe1de43be877a0ef61df83c107800f081e043c1878607d01df03c2ffff0f121e1c3c4078a0f221e2c3c6078e0f1e1e403c687930f281e543c907960f2e1e6c3cc07990f341e743cf07a00f3e1e843d107a30f481e703d287a60f561e9ffff87a80f581ea83d687b20f601ea43d787b10f5c1ecc3da07b50f6c1ee83dd87b90f6e1ee03df07bf0f781ef43e007c10f841f0c3e207c60f8a1f243e387c80f941f2c3e607d00f9c1f343e887d20f9e1f503e987d60fae1f643ea83f7fffe1f703ed07db0fb01f7c3ef07e10fba1f883f007e80fcc1f8c3f287e40fce1fa43f587ec0fd41fb43f707f00fe81fbc3f887f30fe41fd43fb87fa0ff01fe43fdffff0ffa1fd83fe07fe0ffe20004008802100620104068806100a2024403880810162030405080f101c204840a0810102220544098816102e206040d081c1032206c40e8820103e20784108824104620a84110825104e2098414882b105020b01f5082dfffe20c04178833105c20c84188836106820dc41a8838107220ec41d083c107a20fc420083e1084210c4208844108a211842408491094212c4260847109e2138426ffff10a02144429885410b2214842c085610b8217442b885a10be216c430086110bc2188432086310d02198432886710d621c4435086c10d221b8436886f10e821d4438087210ee21cc43d887a10ec21f043e887910fc21fc440088611040fb7fff88811114221c4418888110a2210444888b11182234448888f112022484470893112a225844a0899113a225c44f88981136228844e089e1142229c45188a41141fffc45288a6115022a445508ac115622b445708b3115e264845808b1132c22c845b0993133026544cc8997132826684cd899c133a267c4cf09a1134426804d189aa134a26a44d309a7134826a04d589ac135a26b84d789b0136a26c44db88b707ddfffc4da09b8136426cc4dc89bf136c26ec4de09bd137427044e109be138627004e209c5139027184e389c91398272c4e509cd13a827384e789d113b027404e989d2fffe27544eb09db13ae27644ef89dc13b427784ee89e013c427844f289e313c8279c4f309e813d227b44f609ea13dc27c04f889ef13e627f04f589f213ea27d04fb09f713f027e44fd09fb13fa27f85000a0113fe28085018a041412281c45c83f0fffe282c5050a08140a28185060a0e141a283c5080a131422284850a8a161428285c50d8a181434287450c8a1f143828785100a261444288c5108a24144a289c5148a2a145028ac5167fff145c28b45178a31146828c051b0a33147e28d451c8a37146428e051d0a3c147a28f85208a40147629085230a44148a290c5240a4a1492291c5258a4c149a29385278a5014a4294452a0a5314ac295452c0a5a14ae22e01f78a5914b7fffc52e0a5d14be298452f0a6214c0298c5320a6914ca29a85330a6b14d029b85338a6d14de29c05360a7214e229cc53a0a7614ee29e053d0a7514f229ec53effff14f829f85400a7f15022a0c5410a84150c2a145440a8715122a2c5460a8d15202a485450a9315222a5c54b0a8f151c2a5054a8a9815322a7454d0a9b15382a785500aa1153e2a885518aa515482a9c5530aa815522aa85560aad11740fc7fff8aae15662aac5578ab215602ad055a8ab6156e2ac455c8abb15702af055d0ac8157c2b0055e8ac1158c2b085618ac915882afc5650acc158e2b145658acd15a9fffc5680ad1159c2b485678ad315b02b5456b0ada15b22b5c56e8adf15b82b785700adb15c42b845718ae515cc2b9c5720ae915d02ba85760aee15da2bac5778af315e02bc457a8af415ee2bd85790af915f02be857d8afe15f82bf458088bb07e5fffc57f8b0516042c005818b08160c2c105848b0d161e2c1c5858b0a16182c385888b10162e2c4c58b0b1216302c5058d0b1d16362c5458c8b1c163c2c8058f8b27fffe2c845910b2616462cb85928b2416502ca85958b29165a2cc05988b2f16582cd059b0b3316642cd459b8b3916702cf059d0b3f167a2d0059d8b3e16822d085a18b44168a2d1c5a30b49169a2d205a60b4a16962d385a78b5116a02d5445e03f316a5fffc5aa0b5316ac2d5c5ac0b5a16b22d705ad8b5f16bc2d745b00b6116c42d8c5b28b6716c82da05b30b6b16d22db85b60b6f16da2dc45b90b6a16e62dc05ba7fff16ec2ddc5ba8b7c16fa2de45bc0b7a17062e045bd8b7e16fe2e085c28b8417002e185c58b89171a2e205c38b8e17142e405c60b93171e2e445cb8b9417242e605cd0b95172c2e6c5ce8b9f17402e645d18b9e17382e845d50ba4175022d41f67fff174a2e885d58ba617582e9c5d68bae17642ea45d78bb017662ec45db0bb517682ee45db8bb817742ef05dd8bbd177c2efc5e30bc017822f085e18bc517882f1c5e40bc9fffe2f2c5e68bcc179c2f285e88bcf17a02f545e98bda17a82f585e90bd717b02f645ed8bdd17c82f705ef0be017c22f7c5f10be317ca2f985f40be717d22fb05f70beb17da2fbc5f90bf117e02fa85f98bf517ee2fd05fb0bfa11680fe3fff8bf917f02fec5fe0bfd17fc301c6000bff180230086018c04180a30206030c09181630386068c0c1814303c6080c111824304c60a8c14182e306460d8c161831fffc60d0c1d183c307c60e0c211840308c6110c29184a30986120c28184e30ac6168c2a185830c46170c2f186030c86198c35187430d861b8c38187630e461a0c41187c30f061e8c42188830fc6218c40189231186228c4b188e312062508bd07e831386278c5018983144626ffff18a431506298c5518b0316462b0c5718bc316862d8c5c18be31846300c6318ba31906310c6518d031986350c6b18d8319c6368c6e18d231bc6380c71fffe31c86398c7518e831d863b8c7918f631e063e0c7a18fa31f863f8c80190232086418c84191032146430c871914322c6448c8d191e32386460c901922324c6490c94192c325464c0c9a192e327064c8c9b1942327c46003fc193dfffc6528ca0193a32886518ca7194832986558cac195c32b46540cb0195232a86578cb2196232d46598cb4196c32dc65c8cb8197432f065d8cbe1982330065effff197e33086618cc4198a331c6630cc81992332c6670cca199833346680ccf19a833446698cd519ac33646690cd719b6336066d0cde19b8337c66e8ce419c433846700ce319ce33a86728ceb19d233986740cee19d833cc6768cf119e023041fdffff19ea33bc67a0cf219ee33e067c8cfa19ec33f067f0d0019f633f467f8d031a0234186810d041a0a341c6848d081a1634306868d0a1a1e34386880d111a26344bfff8d151a32346068d0d141a36345c68e0d161a3e34746910d241a4634946900d211a4c34a06948d2c1a4e34a86970d2b1a5a34c06988d2f1a6434cc69a0d361a6a34dc69c8d381a8c34ec69e8d3a1a7c34f069f8d421a8635146a00d4711840fe46a40d49fffe35306a20d4a1a96353c6a80d4d1aae35506a70d511aa435586a98d581aba35646aa8d5a1ab8356c6af0d5f1ac235806b20d651ad035886b30d691ad6359c6b57fff1ade35c86b60d6e1ae035b46b88d741ae635dc6bc0d761aea35f06be8d7a1af235ec6bf0d801b04360c6c08d7f1b08362472d8d8a1b0a397c72e0e5e1cba39947300e671cc8398c7308e621cd439987348e6b1cd039b86c308c707fc39c0738ffff1cda39bc7360e731ce839d473d0e721cee39f073b0e791cf039ec73f0e7d1d0c39fc7408e801d103a087428e841d063a287438e8b1d123a307478e90fffe3a347488e8e1d243a4c74c0e951d2e3a5074b0e9a1d3a3a6474d8e9c1d3c3a8c7508e9f1d443a987528ea71d403a907560ea91d503aa87578eab1d5c3ab475b0eb01d663ac47590eb41d6e3ae875c8eb51d763ae075e0ebf1d7a362c46203fdfffe3b0075f0ec21d823b0c7628ec71d903b107630ecb1d943b247660ecd1d9e3b407688ece1db03b507698ed21dac3b5476c8ed71db63b6876e8edf1dbc3b707708ee0fffe3b887718ee81dca3b907730ee71dd43ba47758eec1dda3bbc7770ef81de03bc47798ef21dec3bd477c8ef41dee3bf877d0efb1df83bfc77e8f001e043c147808f041e063c187848f0b1e0e3c207860f0a1e1e3c347888f101b1c23142007fff1e243c387898f141e2a3c6c78b8f161e303c6478d0f1c1e3e3c8078e8f1e1e423c947910f241e4e3c8c7930f2c1e503ca47970f2f1e543cb47958f331e603cc7fff8f321e6e3cd079a8f361e703ce479e0f3e1e743cec79e8f3f1e823d007a10f441e8a3d0c7a30f471e963d287a40f4e1e9e3d407a60f4d1e923d447a90f531eac3d547ac0f541eae3d647ad0f5c1eba3d6c7af0f601ebe3d8c7b10d8d11900ffc7b0ffff1eca3d907b50f661ed03dac7b70f671ed83db47b88f691ee03dbc7b98f721eea3dd07bc0f791eec3ddc7bd8f7a1efe3e047be0f7e1f003df47c18f821f083e17fff8f861f0e3e347c50f881f163e247c60f8f1f1c3e407ca8f911f243e587c98f991f283e607cb8fa01f363e747cd0f9e1f3e3e847d10fa31f483e707d28fa61f563e9c7d48fa81f543ebc7d60fb11f603eb47d98fae1f683ed86c608c307f5fffc7d90fb51f6e3ef07dc8fba1f7c3eec7dc0fbd1f803f087e20fbf1f823f147e30fc31f943f1c7e40fc91f9e3f347e70fcb1f983f407e88fd21fa63f507ea8fd6fffe3f647ed0fd71fc23f607ee0fdd1fbe3f6c7ef0fe01fc43f907f18fe91fca3f987f38ff01fd03fa87f60fed1fd63fbc7f88ff41fdc3fc87fc0ff31fea3fe47fb8ffe1ff63ff47fd0ff61ffe3ff080010012004400c8031005200836404630401fffe401c804900820164034806100a201c403c8089010202440588099017202a405080c101a2036406480e101d203e408081110212046407881290262048409c8151028205240affff902d205840b88179031206040c881a1033206a40dc81c1036207240e881d903d207840fc81f10402084410c8209045208c4130824904720904110825104b209e4134827105220a24140829905520ac415082e90591b2623282017fff20ae416082d105b20b8418482f106020c4418c82f906420ce41a4832906820cc41a8836907120e041ac836107220de41d4839907620dc41dc83a107820f2420083d107c20f7fffc83e908320fc4204841107f211042148421087210c4228844908b211e42388461090211a424c84890922132425484b10972128426884e10982136428084f109f213a428c85090a4214442a085310a9214e42a88570d8f1192100c85590a5215842c3fff90b2215a42c485790b3216842d485b10b8217642e485b90ba217842f486090be2184430086190c6217e431086810c52190431c86490ca219bfffc86790cb219c434886610d321a8434486b10d521ae436086c90da21b6437486e10de21c2437c87010e221ca439087310e321ce43a087490ec21d443ac87710f021da43bc87b10f121ea43c887a10f321ee43e487c10fa21fc43ec6c888cb080bfffc87e10ff21fa4400882110122064418882910722104424881110a22224430885910d221c443c88911102226445088b9115222c446088d11192236447088f1123223a447c8901122fffe44948909127224c44a08949124225c44a8896912b225e44b08991134226044d889c1137226644c489a9139227444ec89e913e227844fc8a09142228045148a21143228c451c8a4114b229c45248a6114a22a23650466840422a1fffc8a7914d22a445508a9915522b6455c8ab115d22b845608af915922bc45688b0116222c2458c8b2916422d445988b3916822d845a48b6916b22dc45bc8b9917022e3fffc8ba917222e845d88bc117922f445dc8be117f22f645f88c0917d2304460c8c21180230a46188c491912318461c8c4118b231c46288c6918f2324464c8ca9190232c46508cb9198233246708ce919a233646788cf91a31b2a233020391a0fffe46848d211a2234e46948d311a9235046a88d611af235a46ac8d891ae236046d08d911b3236a46e08dd11b6236e46e48dd91bc237a46f88df91c1238447008e211c3239047148e3ffff239447188e491cb239847348e711d1239e47408e991d223ac47508ea91d823ae47708ee91d923b447848ed91e023be478c8f511de23c447908f311e523d247ac8f691e823ee47b08f711ef23e047c88f88d92119c1023fff91f423e647d48fc91f623f447e08fd91fe23fa47f090112002408481c8ff920324124814903120d2402482c90992102424483090b120e2410483c90a92192428486890bffff2422486c90c121c243a487c90f1220244248889139223244848b89141226244a48a8915922d245248bc9189230246648d09191236246e48d491c9238247a48e891d923c247c48fc9201241248649089221247248a49206cb88d20813fffc924924a24a44918925924c249a493892a125524a6495c927925924ac496c92c125a24b84978992132724ba497c992932626504ca4995132d265e4cb89959331fffe4cb0999133026664cd099b133526704cf899f933926744cdc99e133d26764d049a0134326844d109a2934626924d1c9a5134826984d2c9a7934d269c4d409a8935326aa4d489aa135726b04d749ab135a26b24d789ae135b24c23660467840626c04d849b1ffff26be4d989b1136426d24d949b3936826d64db09b5136e26da4dbc9b8137126e64dd09b9137726ea4dd89bd937826f24df09bd137d26fc4e0c9c0ffff26fe4e089c01384270a4e189c3938827184e2c9c4938a271a4e389c9938f27224e409c9139627304e509ca939927344e749d0939727364e809cf139f27444e709d213a527504e8c9d593a6274e4ea89d613a9275e4eb49d892601b32234c20513aefffe4ec09d913b327684ed49db13b8276e4ee49dd13bb27784ef49df13bf27804f109e093c3278a4f089e313c727924f289e413cb27984f389e693d127a04f4ffff93d4279e4f589e913d527b04f5c9ec93da27be4f6c9ee13e027c84f789ee93e227c24f989f493e327ca4fb49f413ea27d64f9c9f893f027dc4fb09f913ef27e84fd49fb93f327ec4fe09fd13fd28004fec9fc940327f84ff89318d9b11aa1030a017fff280c4ffca00940828085014a03940a28125030a07140d2816503ca08141128285048a099416282e5054a0d941928385060a0e941a2844507ca1014212846507bfff942428505094a1514292858509ca159426285e50b4a171430286850cca18943b286450d4a1b143828745100a1b9439287850f8a1e943f2882510ca21144528885118a2394482892513ca25944a28985134a281452289c49a46cb08d7081dfffca29945128b2515ca2a145628aa5160a2d945d28be5170a31945e28b45190a30146128c4519ca35146928d65198a36146d28d051c0a32947828de51b8a38947328ebfffca39147628ee51d0a3c947a28f651f0a3e947e290251fca41948029045214a421486290e5224a44148b2914523ca46148e29205244a46949229265254a4a149629305264a4b949a29365270a4f149d2940528ca4f94a124c8367046c040f294e5293fff94a5294452a0a5494a6295652a8a5614af295a52b8a5814b2296252d0a5a94b6296652e0a5d14be296e52e4a6014bc297e52eca6094bd2984530ca637fff29905310a6394c929945314a6594cf299a5338a6614d029a25354a6914d329a85358a6b94d829b85368a6c94dd29b65378a6f94e229c05398a7194e529c25390a7414e929d6539ca7714ea29da53c4a7794f029d853cca7a12651b3e2340206ffff29e453d4a7b94f829ec53e4a7e14fe29f653e8a7f94fd2a045400a8095032a085414a8415092a0c5428a83950b2a185434a8795142a1c5454a8895102a2c544ffff95172a325468a8915182a38546ca9015212a3a547ca8f15262a44548ca9215272a505494a9595322a5254a8a96152e2a5a54c0a9795332a6854c4a9a95362a7654dca9c15392a7854e8a9f153d2a805504aa2153f2a8c55089310d9d11a8102ffff95452a86551caa415492a945538aa5954d2aa0553caa8954c2aac5548aa995542aae5554aac15592ab65568aae155e2ac8557cab115602ac2558caae95672ad25597fff95702acc55acab4156e2ade55a8ab6156d2ae455ccabc15742aea55c4abb157a2af255dcabd95812af855f8abf95822afa5600ac195842b0a5620ac495862b14562cac3958d2b185640ac795922b1c564cacb15942b2249a06cd08d60821fffcacc15952b2e5668acd959c2b325674acf95a02b3c5688ad095a32b485694ad395a62b5056a4ad595ac2b5456b4ad795b32b5c56c0ad915b12b6856d8adb95b52b77fffcade15b82b7256e8ade95c02b7c56fcae095c22b8a570cae495c62b88571cae415ca2b9a5738ae595cc2b9e5748ae815d12ba65750aeb15d52bae5768aec15db2bb85764aee95e42bbc577caf015e32bd45784af295e624d4368046884142bc5fffcaf395e82bd857a4af695eb2be057bcaf715f22bea57c4afc15fb2bec57ccafb95f92bf8580cafa16002bf457f4aff15ff2c02581cb0316042c045820b051609fffe5830b0696102c165814b0796112c1c584cb0a16122c305854b0e16162c2e5874b0d161b2c325878b0f96252c445890b1016212c46589cb1316282c5258acb16162d2c5458c0b1796342c6658c4b19162e2c6c58d4b1d12661b3c236c2091637fffe58e4b1c163b2c7a58f0b2096402c84590cb1f963e2c885914b2396462c905924b25164c2c965934b27164f2ca05948b2896532ca8596cb2c16562caa5968b2effff2cae5964b2f165c2cbe5984b3016622cc8598cb3316672cca59a0b35966c2cd459a4b37166d2cde59c0b3996742ce259c8b3b96752cec59e4b3d96782cfc59f0b3e967f2cf45a00b4116842d025a0cb4296862d1c5a1c9338da111ba106bfff96882d125a28b45968c2d1a5a3cb4816912d2a5a48b4a16932d2c5a5cb4c16992d3c5a68b4e969b2d385a7cb5096a02d445a98b5216a32d545a94b5396a82d53fffcb5716ab2d585ac4b5916ad2d665ad8b5a16af2d6a5adcb5c16bd2d745ae4b5d96bc2d7e5af8b6196c02d8e5b08b6096c42d8c5b14b6416c92d965b38b6516cc2d9e5b50b6896cd2da05b54b6b96dc2dac5b64b6c16d22dba49ac6d188da0823fffcb6d16df2db65b84b6f16e52dc65b88b7216e62dc05b9cb7416ea2dd25bb0b7696eb2ddc5bbcb7816f12de45bd0b7b96f32df05bd8b7c96fa2df85bf8b8096fbfffe5bfcb8117072dfa5c00b8317052e065c20b8217092e165c34b86170e2e145c40b8797112e245c4cb8b97162e285c60b8a971b2e385c7cb90171e2e3a5c84b9117252e465c90b9397262e525ca0b95972d2e545cb0b99173124d8369046c841cfffe5cb8b9797302e665cd0b9b173e2e6a5ce0ba017f02fda5fc4bf717ef2fe45fccbfa17f52ff45fd8bfc17f72ff25ff0bfd97fe2ffa5ffcc01980130006008c04ffff30086018c051805300e6020c05980c301a6038c09181130306040c0a980f30266064c0a181730346078c0d981d303e6070c10982030466058c111824304a60a0c131827305260a8c15982c305a60b8c191830306260bcb9b926e1b4a2370209ffff306660d0c1b9838306a60d8c1c983b307460f0c1f983e307a6100c2098443084610cc229849308c611cc259848309a6130c251851309e614cc27185030b06150c2affff30b66148c2b185730ba6164c2d186130b86180c2f186330c46190c2f986530cc619cc34186930d861a8c36986b30dc61bcc38187130e461ccc3a187530ec61dcc3c187a30f661e4c3e187e30fa61fcc401882310a5ce89368da211be105bfff988331026218c4398843112622cc44188a311a623cc461890311c624cc4a9891312e6250c49189a31306258c4c989b31386274c4f189f31406284c5218a2314bfffcc5198a6314e62a8c5418ac315662a4c5698ae315e62c0c5a18b2316262e0c5e18b3316a62e4c5b18b7317462f4c5d98c0318662f8c6098bf31846320c6218c531926330c6398c631946338c6598cf319a6340c6918d12e7249c06d308de082bfffcc6a18d531b2635cc6998d631b4636cc6c18dc31ba6380c6f18e131be638cc7218e231ca63a0c7498e731cc63acc7798ea31d863b8c7698f031e463d0c7a98f131effffcc7998f631f663e0c7c98fa31fe6408c7e98fc320063f8c80990332086414c84990a320c6420c83990c321a6448c87191032166444c87991632266454c8a191732306468c8d9919323a6494c8e191e323e6480c91173f24de369c471841bfffe6484c92192332506498c94992a324e64b0c96992e325e64c0c959931326664d8c9a9932327264d0c9c1937327464f4c9d993e32786504c9f99403284650cca2994932946510ca37fff328e652cca6194e32906544ca79950329a6548caa195932ac654ccab995a32b06554cae195e32be6574cad996132c46580cb3196432ca658ccb3996a32d065accb4997032d865b4cb9196e32e265bcba092751b5e239820effff32e865e0cbb997a32e665d8cbc997d32f665f0cba997e330065fccc09982330a6610cc199863314661ccc4998833166630cc6998f331c6644cc8199233266650ccb9995fffe6664ccc19963334666ccce199e333a6680cd099a2334c667ccd219a3334a669ccd419a9335466b4cd719b0335666bccd899ac336466e0cd999b4336c66dccda99bd337266e8cdd99bc33806704cdf19bf33845d1893b0da811ca1088ce27fff338a6724ce399c633866720ce599cc339c6728ce699d1339e6748ce819d533a66758ceb99d433b2676cced19d833be6770cf019de33c46798cee99e333c26793fff99e533ce67a0cf799e933d467accf619ed33e267c0cf999ee33e467d0cfb99f533ec67e0cfd19f933f667f4cff99fc34026800cff1a033404681cd049a05340c682cd021a0a34186820d069a0f341c6844d0a1a102e8449c46d608e4083dfffcd099a12342c6854d0b9a1934306874d0d9a1e34346870d0f9a21344e6890d119a2234506880d129a26345268a8d171a2c345e68acd169a30346268c8d199a34fffe68d4d1b1a38347468dcd1c9a3c347a68f8d1d9a3f34846900d219a4534826918d221a4734906924d251a4b349c6944d281a4c349e6934d291a5334ac6950d2c9a5734aa6974d2e1a5834b4697cd2f1a6234b66984d31974424f236b84738420fffe6994d301a6434cc699cd349a6834d469acd381a6d34dc69b0d379a7134e469d0d3b1a7334ea69e0d3c9a7a34ee69f0d3e9a7b34fc69fcd411a8335006a10d431a81fffe6a1cd441a8535126a28d459a8f35186a34d471a9035246a44d499a95352c6a50d4b9a9835326a6cd4f9a9c35346a74d501a9e35426a88d519aa4354a6a98d541aa735526aacd551aac355c6ab4d5a1aaf35626ac0ba192781b5a23a020fffff35666ad4d591ab635706adcd5c9abc35746af8d5d9ac0357a6b04d631abf35846b0cd639ac435926b28d661ac535906b2cd671acd35a46b50d679ad035a26b4ffff9ad535ac6b60d6b9adb35b26b74d6f9adc35b46b78d709ae035c66b90d711ae735d06b94d731ae935d46bb8d759aed35de6bc0d761af135e46bd4d799af435ec6bdcd7c1afb35f26bf0d7e9aff36086bf8d7d1b01360c5d2093b8db111da1093fff9b0236186c14d841b0e36066c40d839b0a361e6c00d849b0b361a6c44d899b1436246c54d8b9b1636306c64d8d9b1d36346c70d919b1f363c6c84d901b25364dfffcd911b27365e6ca0d949b2a36486cb8d969b2b36586cc0d991b3136666cd8d9a1b3536706cdcd9c9b3c36766cf4d9d1b3f36886cf8da11b4036826d20da19b45368c6d1cda49b4b369c6d28da61b4f36a06d44daa1b4d2e8a49e86d808ea08426d4bfff9b5336ae6d6cdab1b5936aa6d68dac1b5d36b86d84daf1b5f36c06d88db19b6436ce6d98db49b6536d06da8db59b6f36d86db4dba9b6e36e46dc0db89b77fffe6dccdbc1b7636f46df8dbe9b7436f66df0dbf9b8137066e08dc01b8537086e18dc39b8837126e2cdc61b8f371a6e40dc51b92371c6e60dc89b9937286e54dcb9b93372c6e68dcd9b9e373a6e88dcf9ba0374c6eb4dd0974b24f836d04748427fffe36d8dd19ba4374a6ea0dd49ba737546eb0dd59baf37606eb8dd91bb137666ed0ddb1bb9376e6ee0dde9bbc376a6ee8ddf9bbb37826f08de21bc337806f14de3ffff378c6f20de48db237986f28de59bcd379c6f44de79bd337a46f40deb1bd837a86f5cdea9bd937b86f94ded1bdd37bc6f90df49bdf37cc6fa8df01be737dc6fa0df79bec37da6fc8df59bf037e66fc4dfa9bf437ee6fe0ba3927b1b6a23b0211ffff37f66fd8dfd1bf937f86ff8dfe9c0237fe7000e019c07397072d8e049cb7397272e8e5d9cbc397e72f4e611cc0397c7304e629cc3398e7310e649cc6399a7323fff9c0139947330e659ccf39a07338e689cd239ac7350e6b9cd339be7354e6c1cda39b67370e6f1cdd39c47380e6c9ce339ca7384e739ce939c873a0e731cea39d673b4e771cf239e673b0e779cf039e273d0e7a9cf738105d2493e8db311dc1097fff9cf639f073e4e7f9cfa39f673f0e811d003a067410e7e9d013a0a7418e7f1d093a0e742ce861d0a3a107438e869d0f3a247444e881d143a26745ce8c1d153a2c7464e8d7fff3a367470e8e9d1e3a40747ce919d273a487494e909d223a5074a4e959d263a5a74bce951d2c3a5c74c0e989d333a6874c8e9c1d363a6e74d4e9c9d3a3a7674f8e9e1d3d3a7e7500ea59d413a84750cea21c0d2e9a49fc6db88eb0853fffcea31d453a8e7520ea61d4a3a92753cea69d4e3aa0754cea91d513aa87554eac1d563aae756ceac9d5d3ab4757ceae1d603abc7590eb09d623ac67594eb51d693ad67598eb39d68fffe75b0eb69d6f3adc75cceb89d743ae475d4eb81d773aec75e8ebc1d7b3af275f4ebe1d7e3b0475fcec09d843b00760cec39d893b1e7614ec51d913b0c7634ec59d943b207620ec71d933b187654e05174f24fc36e447a042bfffe7658ecb9d983b387648ece9d9e3b327668ed09d9f3b487688ecd9da03b4c768ced29da93b50769ced51dab3b5a76b0ed71db33b5e76dcedb1db13b6076d0edaffff3b7076e4ed91dbc3b7676e8ede9dbf3b84770cee31dbe3b8a7704ee01dc43b8e7720ee49dca3b987734ee81dcb3b9e7744ee71dd33ba87760ee91ddb3baa7758eeb9dd93bb47770ef01dde3bba778cef11ddf3bc27038ba512801b7023bc2131de4fffe7794ef39de63bd277a8ef41dee3bd677b0ef69def3be277c0ef91df33be877e4efc1df53bec77fcefd1df73bfc77ecefe1dfd3c007808f021e013c067817fff9e093c0c7828f061e073c16783cf089e083c247834f071e163c20784cf0a1e153c32785cf0c1e1a3c367878f0e9e1f3c387880f109e243c50788cf131e223c4e7894f149e2a3c5878b8f181e2b3c5e78b4f189e3438165d309410dba11e010a0f1affff3c6e78c8f1b1e3c3c7478e0e079e333c7e78ecf1c9e3d3c7c7900f209e423c8a7910f219e473c8c7928f241e4e3c927934f299e4b3cb07940f261e4f3ca5fffce081e543cae7944f2a9e593cac7968f2e1e5d3cb67980f2f1e643cbe7984f311e653ccc799cf349e683cc679a8f379e6c3ce079b4f359e6e3ce679c8f389e743cea79e0f3d1e7b3cec79e4f3b9e7c3cfa79f8f419c112ec24a046e78906087a7053fff9e813cfe7a10f401e893d167a08f451e853d0c7a30f469e873d107a38f479e903d227a4cf4a9e963d247a50f4b9e993d347a84f4d9e983d387a74f511e9e3d3e7048f501ea3fffe7a94f521ea73d527a98f541eab3d5a7ab0f551eb23d5c7ac0f589eaf3d687accf5a9eb73d6c7ae0f5c9eba3d7a7af0f5f1ebf3d767b00f609ec23d8a7b10f631ec33d8e7b2cf649ec83d987b44e09974e250a36f0479042a3d947b34f677fff3da47b4cf6b9ecf3daa7b64f681ed43db47b6cf6c1edd3db87b58f6f1ee23dbe7b80f709ee53dcc7b8cf721ee93dd07b9cf751eec3de07bb8f759eedfffe7bbcf789ef43de47bdcf799ef63dea7be0f7c9efe3dfe7be8f7d9efc3e007bf4f809f043e0e7c08f819f063e107c28f861f053e167c3cf849f0e3e1a7c5cf881f153e227c48f899f183e387c6cf8b1f1e3e287054bb292861ba624282209f1afffe7c7cf901f213e3a7c88f919f193e4e7c94f921f2a3e507c98f949f2b3e5a7cb0f981f2e3e5e7cc4f991f333e687cd4f9b1f383e7c7cecf9e1f393e7a7cdcf9d7fff3e847d04f9f9f463e867d20fa21f453e947d30fa39f403e927d34fa71f4b3e9e7d40fa91f513eaa7d58fac9f533ea87d5cfad9f5a3eb07d70fae9f5f3ec07d78fb11f613eca7d8cfb21f663ece7da0fb51f69382c5d409418dbe11e610b3fff9f703edc7dacfb61f6f3eda7dc8fb89f753ee67dd0fbb9f783ef87de4fbd1f7b3f007df4fbf1f7f3f047dd8fc21f873f027e14fc31f883f127e0cfc51f8b3f1bfffcfc61f8e3f207e3cfc89f933f247e50fca9f963f2e7e60fcc9f9a3f367e70fd01f9f3f447e78fd21fa73f3a7e84fd31fa53f507ea4fd51fac3f467eb4fd59faf3f627ec8fd71fb03f6a7edcfd99fb43f707eecfdb1c0c2ea24a206dd88f5085bfffcfdc9fba3f7a7ef0fdf9fbe3f807f04fe19fc43f8c7f1cfe29fc93f907f08fe59fcd3f947f38fe81fd13f987f3cfeb9fd23fa87f68fe99fd53fb27f58fec1fe23fbdfffcff19fdb3fc27f74fee1fe43fcc7fa4ff01fe83fca7f7cff39fea3fda7fb0ff59fee3fe07fbcff89ff33fe47fd4ffa1ff93fee7fd8ffc1ffb3ff87ff4ffd1ffe3ffe8005001a000400e80090042009400a8010e0c1753251436fc47c042f400c802bfffa00d4024802d006200f4020805500720134028804500b20204030806500ba01d4036806900e201f403c808d01320214044809d0122028404a80a5015ffff405480b1017a02d405c80c90182031406680d101ca036407e80dd01aa03c407480f501c203b407c8111020a04040868115023a048408c8129025a049409a8131027a05040a4813902aa05140ac817102a205740a6706cba912841b7a23dc2172058fffe816d02ea05940b4818102fa06140c68191031206740bc81a1034a06640d481b1035a06e40da81c1037a07140ec81cd03a207240ea81dd03ca07840fc81e903da08040fa81f1040a07f4108820ffffa082410a8221049a08641128231045a08d41148239047a0914120825104920964132825504ba0984134827104ea09b4144828104fa0a1414a828d04f20a6414e82a1052206537385b4c9050d4110f00ebffffa0a9415a82a905720b0416a82bd05920b1416682d905c20b7416882e905ca0bb417882f505f20c1418882fd06120c34180831d062a0c64190832d06820c94198832906920d141a7fffd06a20d641aa835d0bfa0da41b0836d06ca0dd4300837906e21814304861106fa183430a862d0c3a186431486210c62189431a86450c7218f4324864d0c82198432886550cba1964332866d0709c1a2ea84a1c6e008f10861fffd0cea19a433886810d1219e4348867d0d0a1a5434686ad0d321a9434e86a10d521ac435a86c10d921af435c86d90dba1b1436886cd0dc21b5437686f50dca1befffe87050de21ba437e87090e021c4438a870d0e5a1c6439c871d0e421ca439a87250e621cf43a087490e8a1d343b087550ea21d643ae87650ed21db43b887810ef21dd43c2877d0f121e443ca87a10f1a1e643d28380e0b97622512374047b043e43d9fffd0f3a1ea43de87e50f5a1f043dc87b50f8a1f243e687d10fba1f643ea87f10ff21fa43f087f50fda20043fe8809101a20944028811102a206440e882d104220a441888351077fff44228849107a2104426885110aa217442c886110ca21d443c886910fa220444a886d110a21c444c8889111a227444888a5114222c445688c1116a22e446288cd1152232445e88d111aa23641c47064baa928c1b8223e4218ffff446e88e511c223c447488ed11fa240447c88f5121a24744848911120a248448a8919124a24b449a8929126224e449e8955128a25044a8894912ca25744a6896912c7fff44ac897112da25d44bc8989130226144be8995133a26344d089a5132226b44d889a9133226d44dc89bd13a227044e289dd139227344ea89e113ca27644f889e913ea27e44f689fd140a28445048a01141a0e538385d8c9458dc211f410fd1437fff450a8a31148a28a450e8a21147228945168a491482293451e8a5514b2294452e8a3514ca29845348a6d14e229e45408a85151a29d45448a7d15222a545508a9bfffa2a745528aad156a2aa45588abd15922b1455c8ad515c22b445608acd15b22b7457a8ae515d22bc45828aed16022be45848b0d162a2bf45888b2916422c6458e8b2516622cb459a8b39167a2d345a28b410719c2d2ec84a646e909080881fffd16922d645ae8b5516a22de45b48b7116c22d945b68b7516fa2e445c08b8517122e345d08b95174a2e645d48bad173a2ed45d88bc117722ef45e48bd1179a2f645ebfffd17d22f145f08bdd17ca2fb45f88bf9180a2ff45fa8c01181a302460a8c11184a308460e8c19185230e461a8c2d188230f46268c31189231146288c6518aa31b462e8c6918b231c46308c7518fa321463c8390e0f17692530370c4870445fffe8c891902326464a8c8d196a32446548c9d194a32846588cad198a32e46668cbd198233246688cd919aa33746728cf519c233a46788cfd19da340467c8d191a27fff46828d0d1a2a342468e8d211a4a34b469a8d291a7a34e46988d451a8235446a48d4d1ab235546b88d5d1ad235d46b08d651afa35b46bc8d811b1a36146c88d891b3a36846ca8d991b4a36b46d88da91b9a36d41e870b0bb3929a1ba22430221ffff46dc8dc51b7a37246e08dd11bba37546f68dd91be237846f28de91bea38346fc8dfd1c2238247008e151c3a38b47028e191c4a38c47148e211c6a38e471e8e43fffa39147248e551ca2393472c8e5d1cc239947348e7d1cda39c473c8e891d2a39d47428e8d1d223a0474c8e9d1d5a3b047548ea11d4a3ae475a8ed11d7a3b247588ecd1dba3b147728ee11de23b647768ed51df20e738545d9894e8dd4120e110bfffa3ba47828efd1dea3c247808f0d1e223c9478a8f191e423c747948f311e7a3d047968f391e923d147aa8f4d1ea23d747b08f591e6a3d947b68f691eea3dc47c48f7bfffa3e047c68f851efa3e547c88f991f3a3ea47d08fa51f5a3ec47da8fb91f7a3f047e88fc51f9a3f547e48fd91fba3f847f28ff11ff23fa47f68ff51ffa4004802900d2012404480c90152042407481690250799c2b2eda4a786ed89090893fffd205240c481a9039207a41248269041208a414482a906520b24174830906920da41d4842907d211241e48389081211a425484890992142429485490c1213a42bfffe90bd216242d485c90c9219a435486890c521ba438486c90e521d243b487c90f121fa441487a91092202443488a91112242446488e9125225244c489691352272453489e9141228a45548ae9171229245648a883e0e0e9768253e3754485844448b3fffd22c245d48b4916d22f246248be9181231a46148c8919d232a46a48d691b1238247148cc91a5236a46e48e491bd23aa47448d091d923ba47348f091e523f247d48f491effffa47f49029201243a48248f89221242a48349089219244a48c491692292472490491a923d248a49249289255249a4974930925924ca49a4940926d24e249e493e927525124a149469299252a4a741ec70c0bb5129b1bae243422324a4495092c3fffa4a9495692a9258a4ac495a92b9257a4b3496492dd25aa4b8496892e925ca4b6497892f525da4be4980930525fa4c349889315263a4c249949323fffa4c94996931926624d1499a9339267a4d349a0935926924d949a8935d26aa4da49b0939126e24db49bc937527024df49c4938d272a4e649c293a5273a4ea49d693b1276a4ee49de93c927a24f049ee93a1279a0f938625dac9500dd6121e111d278a4f9fffe93e127aa4f649f493f127ea4fe49f693fd28025014a04940d28225064a0a941d28525084a1a944128625094a1e944928b25144a1c9445289a5174a2a946528dffff4a30947128d251d4a3c947d29025244a429489291a5254a4c94a1294a5274a5694a9296252d4a5c94bd29825314a6494d5299a5344a6c94dd29c253b4a7294e929ea53c4a7c94fd2a025444a82950d07b9c2e2ed84a706ec091008909517fffa5424a8c951d2a425494a9895292a7a54b4a9a95452a925534aa8955d2a725554aac95692ada5584ab295712aea5624abc957d2b025634ac2959d2b225664aca95b7fffa5684ad895a52b5a56e4ae295a92b7a5734aec95c92bc25704aee95ed2bca57a4afa95f12bf25834b0095fd2c0a5854b0496112c3258c4b14961d2c4258b4b12963d2c7258d4b2096552c8a5944b2483d4e17976e25423768489844afffe96652cda59c4b3c967d2d0a59a4b40968d2cea5a24b4896952d525a84b4e96a52dea5bc4b5c96ad2d325bf4b7c97052e1a5c74c909925326264a4c9a992d327a64e4ca09949329a654fffe994532c26554cac996532d26614cb8995d32da65d4cc0997d32f26674cc699a933126644cda9999332a66b4cd299b933626704ce299bd33aa6724ce699d933ba6744cf299e933c2593419e7018b9e92741b56238820ca5c4fffe99ed33e267d4cfe9a0133f26814d049a0d34226854d0c9a1d347a6884d129a39346a68a4d2c9a4134626914d249a4d34aa6944d349a5d34ca69c4d3e9a752e07fff4d309a6d350269e4d429aa1351a6a44d4a9a8935326a94d4e9ab1356a6b14d549abd35826b24d569acd35ba6b44d6a9ad935c26b94d749af935e26bd4d769b0d35fa6c24d809b15360a6c64d929b292e120fc38665dc49510ddc12221137fffa6c44d969b2136926cd4d989b39363a6d64da09b5d36ca6cf4da69b5136d26d54db09b7936ea6db4db89b8136fa6e34dc29b9137126e54dce9b99375a6e84dd5fffd374a6f04dd89bd9376a6ee4dea9bbd378a6f24de69bf537ba6fc4df09c0137d26fb4e069be5382a7024dfe9c1138327014e0e9bf938427094e169c3138527114e1a9c51387a7164e209c61389270e4e26971507d1c352ede4a8c6ec89120897fffd38aa7194e349c6d38fa71c4e3a9c7939027234e429c9539127274e489c9939727294e589ca9395a7284e5a9cbd398a7324e6a9cc139a27334e6c9cdd39c27394e769cf3fffa73d4e7c9d0939fa7404e829d113a1a7454e909d1d3a527464e969d313a827494e9c9d353a7a7534ea49d553a8a7574ea89d6d3aca7584eb89d693afa7564ebc9d8d3b0a7624eca9d913b027694b9283fce1917742548377c48a04504ecffffd3b327684ed49dad3b6276d4ee09db93b7a7724ee89dcd3b8a7784eec9dd53bca7774ef49df53bda77c4f049e0d3bf277f4f0c9e053c5a78a4f089e1d3c427854f1a9e27fffa78c4f1e9e413c727914f249e4d3ca27964f2a9e613cd27994f369e5d3ce279d4f429e7d3d227a54f3c9e813d3a7a64f529e893d427aa4f5c9eb13d5a7af4f5a9ec93d827ba4f629ee13da25c641fa70d0bb912a81bc024582271be1fffe9ed93d9a7b54f6e9ef53dca7be4f789eed3dfa7c04f829f313e227c34f8e9f093e427ca4f8a9f393e5a7cd4f9e9f253e9a7d14fa09f493ea27d54fac9f5ffffa7d84fb29f693eda7dc37b69f7d3ef27dd4fc29f8d3f227e04fca9fa93f127e64fd09f9d3f5a7ed4fe09fc53f627ee4fde9fd13f927ff4fe69fe13fb27f54fee9fe93fca7fb4ffa9ff93fe28015004a0212e5a10138725dc09530dde122a11314007fff5006a0154022806500ea02d404a80d5014a039408280f5024a045409a8155028a05940ca8175030a06940e281b503aa07d411a81e5040a08541328255044a0914142827505dfffd414a82b5054a0c5416282d5064a0d141aa8305066a0d941ba8385076a0e541e283d507ca0fd420283a5082a10d4212845508ea1114232849509aa121425284c5096a139428284f50a896b10741c1f2eac4a346e208fb0864a14ffffa85150aca15542ba85c50b2a16142d285b50bca175430a86650bea18d430286750caa1a1435a86250c8a1a5435286e50e0a1b5436286f50e2a1c943a287650eea1cd43c287950f4a1ed43e287e50fbfffd43fa8815104a21d44228805106a2154452888510ca225445a88f5118a235448a88e512aa24d44b28905124a25d44d289b5128a265450a89d513ca271452a89f4a168108dbc96b023ce347842a838c5140a28945428a3fffea299455a8a4514ea2a545528ac515ea2b545728b05164a2cd45b28b15168a2d545ba8b9517ca2e145ea8ba517ea2f146028c25182a311462ffff518ca321463a8ca5192a30d465a8cc519ca33d466a8d051a2a35146ba8d351b0a36d46928d551b2a35946d28dd51bea38147128e151b8a38d472a8e751d0a39147328ea51d2a3b5475a8ec51dca3c547925c841fc70d8bb992a51bc22460227ffff51e8a3d9477a8f851e0a3dd47ca8f351eaa3e947da8fc51fca3f547fa9005206a4114812905520ea41948429095216a439485290c5224a435489a9155220a451488a917521ea467fffa91a5230a46d48e291e522ca47548fa920524ca48d492a9215252a49d494292c5254a4b5497292b5260a489497a9315266a4d149aa9385264a4dd49ca936527aa4e949da93e527ea4f12d6a0eb38445d649480dc711fc10d54a0ffff5280a5094a22945528ca50d4a429495296a5294a6a94e529ea5454a6295252a0a54d4aa295852aaa5594aba95a52b8a5654af295b52c2a5754b0295f52c7fffd4b1296452caa5994b5a96852d2a59d4b6296d52e0a5b94b7a97152e8a5cd4baa97752e4a5e14bca97a52f6a5d94be297d52fca5fd4c129805302a6154c1a9895308a6194c3a9885318a6294c5a98e531e973907d9c3a2eec4aa86ee891908a5fffd4c829925322a64d4ca29975330a6554cca99a5338a6594cea99b533ca6814d1a9a15348a67d4d3a9a9534aa6894d529a65356a6b54d629ae5366a6a14d8a9b6fffea6c94d7a9b45374a6d54dba9b85378a6f54dca9bf537ca7014e129bb5382a70d4e229c65390a72d4e2a9c75394a7314e4a9cd539ea7394e829d253aca7454ea29d853aea7654eaa9da53b6a7754ee29e24b9a8408e1c17752552378848d045153bdfffd4efa9e053c2a7914f1a9e653caa7a54f429e753d4a7b54f8a9ee53e0a7ad4f629f253dea7d14fca9fc53eea7cd4fd29f853f6a7f550029f553fea8054ff2a02fffea8115032a05540ea80d5042a0a5412a835505aa10541ca831507aa135422a84950aaa165428a85d5102a1a5444a87150eaa21543ea8a1511aa1e5448a895513aa265456a8a55152a2c545aa8b9517a5ca420c70dcbbc12ac1bcc246c22a7fff5464973d51aaa30546ea8c5519aa345470a8fd51b2a395482a90951d2a435480a9115232a455490a92d523aa495494a931526ab125622ac5158b2b135630ac5558bffff5634ac6d58ca5985638ac7558f2b1f5642ac815922b265646ac895942b275652aca95972b2b5658ac95596ab30565eacd1598ab335664acd559c2b39566cacf559bab3b5678ace959f2b465680a9392e8210038785ddc9538de5122e114ffffab3f5684ad255a0ab44568ead215a2ab4a569aad4d5a1ab4b569ead315a82b5256a2ad515a72b5556aead595adab5956b8ad615aeab5a56c0ad795afab6256c3fffd5b1ab6456caada95b32b6756d0ada55b62b6b56deadc15b72b7256e2adb55bdab7356eaadd15bb2b7756f2ade15bd2b7c56fcadf55bfab815700ae095c22b83570aae1d5c32b8a5716ae215c62b8954a097310821c3f2ef44aac6f1891c08acae3d5c87fff5722ae395c6ab975724ae4d5cb2b98572aae655ca2b9e5734ae6d5d0ab9c573aae7d5d22ba6574aaea15d02ba2574eae8d5d4abad575eaeb15d8ababfffeaeb95d52bb25766aec15db2bba576eaed55da2bbb5772aee15dfabbc577caf055e02bbd5786af095e22bc8578eaf155e32bcc5792af295e5abcd579caf3d5e92bd057a2af5d5ea2bd657a6af6d5eaaa514baa840ce1d977d255a37ac48e8459fffeaf615ecabde57b8af695f0abe257baaf915f2abdf57ceaf8d5f32be057d2afa95f62be857daafad5f7abee57e2afd15faabf257eeafcd5feabf057ecaff15fc7fff57f4afe55fdabfe57feb0056002c025806b015603ac04580cb0296042c0b581ab0256062c0e581eb0456092c105826b05160aac165830b06560bac1c5834b06d60eac1e583eb08d6122c205844b085527a5d2420a70f8bbd92ae1bc8247c22bffff584cb0a1614ac255854b09d6162c2e5856b0bd616ac305868b0c56192c365866b0d561bac385876b0e561d2c3d587eb0f1620ac405884b0f9623ac435888b1156237fff5894b121624ac4b589cb1356282c4f58a4b14d6262c5158a8b15562b2c5958aeb16962dac5c58beb16162eac6058c6b1856312c5e58c8b1996342c6758d6b1956362c6a58dab1a56372c7058e2a95d2e8a109387a5de49578de7123c1157fffac7258deb1d163aac7958e6b1dd63b2c7858f4b1ed63e2c7d58feb20963f2c80590cb21d640ac835908b229642ac895918b239646ac8f5910b22d648ac905926b2556492c94fffeb25d64cac965938b26164eac9a5940b28964f2ca15936b28d64faca55948b2a16562ca6594eb2d56552cab595ab2c1654acb2595cb2bd658acb3596cb2d165bacb85978b2e565d2cbb54a8974d0839c422efc4ac86f6092008b5fffd6612cc0597cb2f5660acc4597eb30d6642cc7598ab319664acce59a0b3316652ccd5996b33d668acd459a6b35966c2cd759b4b34966eacd559b2b36d66f2cdc59c0b37fffface159c4b38d673ace459d6b3956742ce959d4b3996762cef59e4b3dd6782cee59e6b3d1676acf159eab3d967d2cf859f6b40167cacfe59f8b40967ead0159feb411681ad075a0ab4256852a564bb28434e201784256237a04910460fffe710d2ea2d065a16b4316842d0d5a1cb43d6882d125a28b44d688ad165a2eb46d68c2d155a34b46568ead1e5a38b47d6902d225a4cb48d690ad245a4ab4a9696ffff3882b49d69425af5a58b4b9699ad2b5a52b4c569c2d305a5eb4d56992d3b5a6cb4dd69ead345a72b4f169fad3a5a80b5056a12d435a7cb5116a2ad475a8cb5256a52d4b5a98b5216a6ad515a9cb54152925d642107110bc512b51bd2248c2332d525a9eb54d6ac2d545ab6b5556acffff5aacb5696abad5c5abcb57d6aead605ac2b5896b22d675ac6b5956b32d685ad4b5a56b62d6b5adab5b96b7ad715ae0b5d16baffff5ae4b5d96bbad735af0b5ed6bfad7c5af2b5e96bead825b02b60d6c2ad845b00b5f96c4ad875b0cb6216c52d8e5b18b62d6c8ad8d5b20b63d6c9ad925b28b6556ccad975b30b6596cd2d9c5b36a94d2eba10c388a5df09598dea12421163fffad9d5b3cb67d6d02da35b44b6916d0ada65b4ab69d6d42dab5b58b6a56d52dae5b5ab6c56d7adb05b68b6cd6daadb25b6eb6d96dcadba5b78b6e16deadbe5b77fffd6dfadc05b86b7196e12dc15b88b7156e42dc75b94b72d6e4adcd5ba4b7396e62dd05baab73d6e8add45ba6b76d6eb2dd85bb2b75d6ed2ddc5bbab7796efade05bc4b7856f1ade45bccb7a16f3ade554aa97690851c462efe4ac06f6892408b6b7a56f52debfffeb7b16f6adef5be0b7c56f9adf25bdcb7d16fcadf55beeb7e16fd2df65bfeb7f16feadfb5bfcb8057002e025c06b8157022e065c0eb8257042e0bfffeb83d7062e0a5c24b8357072e115c26b85170aae105c34b86170bae165c32b86d70e2e1d5c3cb88d70fae215c44b8817132e255c48b8ad7142e275c52b8c17162e2d5c5eb8c57152e2e5c64b8cd71c2a5a4bb08468e239788256837c849684645c69fffd71aae375c74b8e571b2e3b5c78b8f5720ae3f5c80b90971f2e435c8cb921724ae455c88b91d727ae4b5c98b9357252e4e5ca0b94972a2e515ca6b95572bae58fffeb97572d2e565cb6b96572f2e645cb8b97d7302e655cc2b989731ae6a5cccb99d7342e695cdab9ad7372e6f5ce4b9c1738ae755cd8b9d9739ae745cf0b9dd73d2e795cf6b9f973eae7c5cfeba0552da5df421e7120bc312b61be824a42312a58fffeba01741ae845d12ba09742ae8a5d0eba21745ae865d1aba3d7462e8e5d22ba4d7482e945d3cba557492e965d2eba6174dae995d38ba6974faea05d3aba8bfffaa595d48ba85752aea65d4eba8d754aeac5d50baa97572eb05d56bab5758aeb25d68bad575b2eb35d5ebadd75daeba5d70bae575faebd5d78baf97602ec15d84bb11761aeca5d8ebb19762aec85d92a98d2f0a10b389a5e1c95d8df51256118ffffaecb5d9ebb417662ecd5d9cbb517692ed85da2bb5d769aeda5daabb6d76caede5dacbb757702ee15db8bb7d772aee35dc8bb997742ee95dd4bb9d775aeec5dddfffd776aef25ddebbc1778aef35de8bbd977c2efa5deabbdd77caefb5dfabbfd77e2efe5e02bc017812f035e12bc2d7822f085e1abc297872f105e22bc317892f0f5e28bc6578aaf165e34bc4d78e2f1f54ce97890881c502f164b086fc892c08cffffd78c2f1b5e3cbc5d78eaf215e44bc957902f245e46bf69795afdd5fb8bf6d7ef2fdf5fc0bf8d7f2afe15fc8bf997f42fe75fc4bfa97f5afec5fdabfb97f82fe9fffebfc9793af2d5fdebfc57f9aff45feabfd97fc2ff75ff2bff57fe2ffe5ff4bffd800b0066000c009801b004600ac025803b00b6018c029804300d601ec041808b0126028c03980c30176026c0557962a1b4bc68474e29978c257c37d84978468fffe96c180cb0166034c06d80fb0206038c075810b0226050c08d812302c604ec09581330296054c0ad816b02e605ec0c1818b0346070c0c9819b035606cc0dd81db03e4bccc10981effff6072c0f1822303a607ec101821b047608ac119824304b609cc129824b04f6098c135829305360a0c14582a305560aec15982c305b60b4c17582cb05f60c0c171830b05e60c6bca953125b141d27080bab928e1b8a23f0219b065fffec199834306760c4c1a5835b06a60dac1b1837b06e60e0c1c5839b07260e8c1d583b307760f0c1e583db07a60f8c1f5843307f6106c20583f308d6104c2018423088610ac227fffb08a6116c23184730916120c24d847b092612ac25d84c3094612cc26584d309f613ac26d84f309c6146c28585030a26148c295853b0ab614cc2a1854b0ad615cc2bd85630b05e5ca9912d9a0ea38425d609478dc611fa10d3fffb0b16164c2cd85a30b56170c2d985d30b76172c2f585db0be6178c305861b0bf6184c311862b0c7618cc32186030c96196c33986630d26194c33d86830d561a2c34d86a30d8fffec35d86d30dc61b2c35986f30db61bac38186fb0e161c8c38d87530e261cec3a587330e561d8c3a1875b0ed61dcc3bd878b0f361e8c3c987ab0f661f8c3e587bb0fb61f0c3f587d2f3054ca97710871c4a2f024ae06f7892608bbfffd87f310261fec40588031036208c4218833105620ec425886310b621ac429887b10e6220c44588931186228c45588bb1166234c46588e311b623ec48188eb121fffec47989131256248c49989531286246c49d894b1306256c4b18973133625ec4c5896b1326268c4d589cb13a6270c4dd89e313d6276c4fd89f31426288c5058a03145628ec50d8a431466292c529797aa684bc08444e271785257837cc4950461fffec52d8a6314d629ec5398a8315162a4c54d8ac315462aac5598abb15b62b4c5758ae316262bcc5818afb16562c2c5918b3b16662c6c5a98b4317062d8c5a58b6b16b62ddfffd8b7b17162e4c5cd8ba317662f2c5d58bc317762f4c5f58bdb17e62fec6058c031826310c6158c23183630cc6258c3b18b6314c6318c7318d631ec6458c831946324c65d8c9b1966330bccd53325e9422c7144bc712bd1bf024c02357fff632abcc98ccaa696334c66d8ceb1a1633cc6718d1b1a46344c6818d3b1a6634ac6a18d4b1aa6356c6b18d731ad635ec6c18d8b1b4636ec6cd8dc31b6636ac6e7fffaa6a5e62c6c98de31c06376c6e98deb1be6382c7118e1b1bf638cc7218e2b1c9638ec7318e531cb639ac7418e731cf63a2c7498e9b1d963a8c7558eb31d863aec7698ee31dd63bcc77d8edb1e15e68a9ad2f2211838a45e2495f8df7125c1197fffb1e363c0c7898f3b1e663d2c7918f431ee63d4c7ad8f631ed63e4c7bd8f831f163e6c7d58fa31f663f0c7e98fcb1fc63eec7f98ffb1fd63f6c801900b2056407fffd901320a6408c81d903320c641cc825905b20d641ec84d90932116420c85590b32196428c86190bb21a6436c871910321d6446c89590f3224643ec889913b2216452c8a1913322a6458c8b591c2f3754d8979d08c9c552f1e4b186fe893408d6a9b7fffaf356462c8b991ab22f6460c8c991b32336468c8e991bb2396478c8ed91f323f647ac901921b2426482c9119233247648ac921926b24a6492c92d926324ffffebcd9537325364a0c955929325464acc96992c325c64b2c94592bb25b64c4c975931b26064c2c979933325f64c8c995933b26864d2c9bd935326b64dac9c9936326e64e0c9cd93ab27664e8c9dd79caa6f4bd0845ce27978d258037e84990469fffebce15382a7164f6c9e193e327964f4ca0193eb28364fcca05941327f6508ca19943b2896510ca15945328b6524ca35948328f6526ca319473295652eca4594b7fff54e4a9d594caf3a6540ca6194d329c6536ca8594eb29e6546ca89952329f654acaa195332a76554caa5955b2ac655acab995832b2655ecac595ab2b3656ccae995db2bd6568cae195cb2c0657cbced53a25e542367150bc992c11bf824c4237b2bcfffe97b995fb2c16586cb1196132c56590cb1996532c76598cb39967b2c96596cb4196932d165aacb35969b2d965b8cb5196c32d765b6cb7997132dd65c0cb7d974ffff65c2cb8d2da32e465cacbad97332e865cecbb197532ed65e6cbb997ab2f065e8cbc597bb2ef65eccbc997cb2f865f4cbed97e32fe6600cbfd981b304660ccc0598133056610cc25983b30a5e7aa9cd2f5211f38ac5e409618dfb126611b3fffaf3c6616bcf9986330d661ecc4598cb3106626cc3998933176628cc5598b331a6638cc6198eb31e6636cc85991331f664acc8d9933324664ecca1994b32a6656ccb3fffb32e5e7ebd19997b3306664ccd5999b32d6672ccdd998b3366668cce199d333d6678cced99fb33e6680cd059a333456684cd1d9a4334a669ccd2d9a7b34c66a2cd259a6b35266a8cd419a9af4354ec97b108e1c572f224b106ff093608da97affffb35566accd5d9acb35a66b0cd6d9ae335e66bacd7d9b0b36366c8cd819b2b36266cecda19b8336966d4cdc99b5b37366dacdb19b7336f66eacdd19bcb37666f1fffd9b8b3774b64cded9be337a66fccdf59bfb3806702ce099c1b3856708ce199c3b38a6710ce2d9c7338d6718ce3d9c833956722ce4d9c933966728ce7d9cc33976736ce659cd339c673ace897a22a784bda8478e2d1792258a37fc49a846e5e80ce7bfffb3a0674a716d9d0b3a36748ce9d9d433a96760cec59d533ad675ccec99da33af676acee59dbb3b36770ced99dd33bb6778cef99dfb3bd6780cf459e0ffff5e8271619e133d26948d28da54b4a56954d29da5334a86956d2b1a56b4af6960d2d9a5734b26962d2cda5ab4ba6968d2dda5cb4be6970d2f5a6334bc699ed2eda64b4c8698ed329a6134cb67a6bd3d53ba5f142407164bcb12c71c0224ec2397fff69a0bd39a6634cd699cd34da6a34d169b0d359a6934d769aad369a6db4d969bad379a6e34e069c2d3a5a6fb4eb69d8d3b9a72b4ed69d4d3bda7834f269e2d3dbfffb4f35ea0d3d5a7c34f469f2d3e9a7e34f769fcd3f5a7db4ff6a00d405a81b50c6a04d411a84350d6a1cd43da8935116a26d441a8a35156a32d45da8c35166a40d469a8db51d6a38d479a8fb3d45ea6aa15302212138e45ea49648e1712701217fffb3c3678cd495a90b5236a48d499a91352f6a4ed4c1a95b5336a62d4d1a9935356a6cd4dda9c35396a76d501a9e353e6a74d509a9eb53f6a82d515aa235436a91fffd9eab3d66a8ed529aa3354e6a92d555aa9b5566aa4d569aabb5546ab0d565aadb55d6abcd571aafb5616ac8d595ab135606ac6d599ab3b5696ad0d5a9ab5b57a6aead5b1ab8b5776adad5e19ebaf5154bc98090921c702f4e4b2070009370907fffdabcb57b6af8d5d9abfb5806afad609abf35836b02d611ac335856b12d621ac3b58f6b18d62dac6b5946b14d661ac835996b3ad639ace359a6b3ed66dacf35a16b46d683fffb5a26b48d6a5ad335a56b4ed6a9ad5b5a86b5ed6b1ad835ae6b62d6b5ad935bb6b66d6fdadbb5be6b7ad701ade35c26b88d705ae2b5c66b90d70dae3b5c96b94d72dae735cf6b98cf697a92a794bde848ce2e97942594380849c84706b9ad741ae9ffff6ba2d749aea35d66bbed781aeab5da6bbcd785af2b5e26bc6d79daf335e46bd2d7a1af5b5ee6bd4d7b1af835ef6bdad7c5af9b5f56beed7c9afb7fff6be8d7e1afeb6036c02d809b0236056c0ed819b05b60c6bf2d821b04b60e6c14d835b07b6116c24d851b0836136c2ed855b0b361b6c30d881b0d36196c48d895b0e36266c52d8a9b13b62c67b2bd5953d2606424471d0bd592de1c2a2538243b62bfffed8b5b14362e6c5ed8c1b1936336c68d8e5b18b6356c6cd8ddb1c363c6c74d8f9b1eb63b6c7ed90db2536476c96d921b2636516c9cd925b2936506c9ad93db2a3655fffed95db29b65a6cb6d971b2b36596cb0d975b2f365f6cc2d9adb3636606cc4d999b37366d6cded9a9b3836716ce6d9c9b3b36746ceed9e9b3db6756cf0d9e5b3e367d6cfcda05b3fb3db5ea8aa192f9212638b85e5c9670e05127811cdb42b680fffeda0db4136846d12ce99b48368d6d1cda45b47b6926d28da5db49b6966d32da55b4db6986d3ada69b4f369f6d40da85b51b69c6d48da89b5636a56d4cda9db5836a86d68cf61b58b6b2fffedacdb5bb6b66d70dad5b5cb6bb6d74daf1b5eb6bf6d7cdb05b6136c56d88db0db6036c66d90db1db6536c96d96db3db6d36d46dacdb4db6ab6d76dbadb619d5aee2543095410439bbe2dea48b06b1889a07a2bd5d9eeb6d9fffedb71b6db6e26dbcdb7db70b6e06dc6db91b7336e96dcadb9db7536eb6dd0dbddb7636ed6ddcdbe1b7b36f26df2dbedb7d36fd6df8dbf9b81b6fffffedc057aab70067bcdc09b8237056e0cdc1db86370a6e1adc39b84b70b6e20dc3db8437116e34dc55b8e37196e3adc85b90371f6e3cdc8db8db7246e44dc99b93b7256e52dca1b95b72c6e54cf817ac2a874be08494e2f17952598380c49d0471fffebd69b97b72d6e5cdcc1b98b7336e68dcc9b9e373f6e80dcf5b9c373e6e82dd09ba1b7446e8add21ba3b7496e94dd2dba3374f6e9add39ba8b7526e98dd41baaaf5d6ea9fffdbabb7606ec4dd8dbb3b75f6ec8dd85bb2b7686ed6ddb1bb4b7666ed4ddbdbb7376d6ee0ddc5bb9b7726eeadde1bba37776eecdde5bbd37ac6f4adea5bd337a76f56dea1bd837aa67b8bd6d54425f6424e717cbcd92cb1c12250023b9c6067bffffdbd937ad6f5cdebdbd8b7b46f66ded9bdab7b76f70dee5bddb7c46f74df25bde37ca6f98def5be437cb6f9adf39be837d26f9edf45be9b7d46faadf5bfffb7d738c8cf89bec37db6fb4df65beeb7dc6fdedf7dcb6b96c6fd6e5b9cb8396f72e8e5c5cb9397372f0e5d5cbb397c72eee5e9cbcb97b72fae609cc2397e7302e601cbfb9857306e61dbf633e35eb2aa25301a12d38e25ea096f8e1612981211bf6ffff6fe0e619bf739887312dfc5cc5398f7316e631cc7398d7320e649cc8b9947326e655ccbb9967336e661cccb99a7338e675ccf39a0733ee685cd239a37344ddfbfffb7f36fe4dfd1cd2b9a67350e69dcd4b9aa735ce6b5cd639b17356e6bdcd939b0736ae6cdcdbb9b87368e6e5cdb39ba7376e6f5cdfb9bc7382e701ce2b9c2738ee6f9ce439c3738cdfe19f22f5c551a981509c9c732f544b8470c094f090ccf959f33756fffee72dce4b9cd739ee729ce239ce7398e741ce939d173a6e751ceb39d573b2e761cedb9da73bae75dcee39de73bee781cf139e673c2e79dcf2b9e3fffecf859f3b9e46feae7a1cf639e973d4e7adcf6b9ef73dce7c1cf939f673e2e7d1cfab9f373f6e7e5cfc39fa73fae7f1cfbb9ff7400e7f9d013a01740ae80dd023a077414e819d043a096eb6cfa17b0aa8c4c1084ece3b17ad25c4386c4a684896fbdfffdd05ba0d7418e83dd083a117424e859d073a13742ee851d0aba187432e875d0e3a1a7440e879d0fba1b7442e889d123a23744ee895d133a297454e8b1d147fff6feee8add16ba2e745ee8c1d18ba32746ae8d1d19ba367472e8e1d1bba3c7474e8f5d1dba3e747ee901d20ba44748ae90dd233a42748ee921d26ba497496e929d263a4f749ce945d2937e067d2bd795452607427a71d4bd612d21c3225442447fff6fece941d2a3a5374aae95dd2c3a5974b4e959d2eba5c74b6e98dd2fba5e74c0e985d313a6474cce9add32ba6d74d4e99dd363a6874dee9b9d34ba7074e6e9c5d397fff74eadfe5d3a3a7d74ece9e9d3f3a7774f2e9e1d3dba8074f8ea09d41ba7f7508ea1dd42ba817512ea19d463a887514ea2dd473a8d7520ea45d47ba937528ea59d4c3a997524ea5dbfd33eb5ebeaa2d306213a38f45ec49740e1a12a012357b037fd752aea69d4e7fff7536ea79d4fbaa07544ea85d51baa57548eaa5d4ebaa7754ceaa9d543aac7556eab5d573ab07562eabdd59bab4756aeae1d5bbab2756dfffd7b13aba7576dff9d5ebab97582eaf9d61babc757eeb01d623ac9758ceb09d63bac57596eb29d643acf759aeb31d683ace75aceb45d693ad375a8eb5dd6c3ad575b8eb65d6d3adb75c0e0059f52f63551e982909e1c782f5e4b8070e89540917fffc971b7fc75bcbd91d6ebae15ecceb7dd713ae475cceb8dd73bae575d0eba5d753af075d6ebb1d773aef75e6ebc5d76baf475e4ebd5d7b3af775f0ebe9d7e3b02fffe4b997b2baf975f6bda9c003b007608ebfdd7ebafe760aec19d81bb017610ec31d83bb0a7616ec25d873b0d7620ec3dd893b117628ec4dd8b3b17762aec65d8c3b1b7634ec91d8f3b1c6ffecfd17b72a7d4c1a84f8e3d97b225d2387c4a9048efffeec75bfdbb215ed2cfb5d913b207646ec95d933b2b7650ec9dd963b1f765aeca9d97bb297660ecb9d993b367662ecd5d99bb34766eece5d9e3b3b7670ecf5d9d7fff5ed6cfb1d9f3806767eed05da13b407686ed11da53b45768ced1dda43b497696ed31da7bb4d769ced41da8bb5676a6ed55da93b5476b0ed5ddaebb5c76b2ed69daf3b6076b6ed7ddb1380e67eebdc95472609428071dcbd712e41c38254c2453b6176c9fffdc07bb6576d2ed99db43b6776c6edaddb63b6a76dcedbddb83b6d76e8edc5db9bb7276eaedd9dbe3b7776f0ede9dbdbb7d7702edf9dc13b7976feee11c01bb85fffeee01dc1bb877710ee25dc53b8d7716ee19dc83b8c771eee39dc93b93772aee51dc8bb96772eee6ddcc3b997734ee79dcebb9f7746ee81dd13b9c774aee99dd0bba77748eea1c0833f65ee6aa412fba12838ca5e709668e04128211e1c0a7fff7004eea9c08bbb17756eeb5dd4bbb37758eeb9dd7bbb47760eec9ddb3bb8776eeed5ddcbbbb7774eef5dde3bc1777eef0dde03bbe7788ef09de33bc5778ee057fffb8047790ef29c09bbcb7792ef39de9bbcf7798ef35de83bd277a2ef51deabbd977aeef59dec3bdc77b4ef6ddf0bbdd77bcef89df23be377caef7ddf03be677ceefa5df43bea77d6e0499faaf715526983d0a19c7d2f684b9471109560920e029548ffff77dae05dc0b3bec77dcefbddf8bbf477e0efc9dfabbf777e6efd9dfcbbf877f4efeddfe3bfd77fcf001e013bff7802f015e01bc04780ef021e04bc06fffeaa51c02b8187814e065e05bc0c781af051e083c0e781ef045e093c13782af061e0bbc167832f069e0dbc1c783ef075e103c1e7844f091e10bc23784cf09de12bc287854f0a5e16bc2b7036cfed7ba2a924c1c84fce3e17b325d438844ab848f5eedfffde163c2e7866f0c5e17bc327860f0d9e1bbc357870f0e5e1dbc34787af0f9e1d3c427878f0fde20bc407896f10de22bc4a788ef119e24bc4478a2f121e267fff5eeaf135e293c4e789ef14de2a3c5678aef169e283c5578b0f165e2dbc5c78baf17de2f3c6178ccf189e303c6578c6f1a5e343c6478d6f1b5e33bc6a78d8f1b9e383c6f78e2f1cde3a381c67f0bded54b260b428471e4bd812e71c3c25542467fff7040f1c9e3b3c7a78eef1e1e3dbc7978f8f1f5e433c7578fcf1fde403c837902f209e423c857916f221e43bc8c7914f225e46bc8e7920f23de493c947926f255e4b7fff7922f25dc0d3c997930f269e4dbc9c793af281e4f3ca37942f291e4fbca27950f299e52bcaa7952f29de56bcab7958f2bde573cb1796af2c1e59bcb27976f2d1e5bbcb8796cf2f9c0f33c55ef2aa55309214139005edc9770e2512b0124d54bffff7974f2e57bd3cbd7978f2fde603cc37982f309e623cc97990f319e63bccb798af331e66bcca79a2f339e6a3ccf79a4f341e6bbcd979b0f369e703cdb79babdf154cffff79c4f391e6fbcdc79bcf385e71bce679cef3a9e743ce979caf3b5e75bcec79e6f3b9e783cf279def3c5e7a3cf879eaf3e5e7bbcf679f6f3f1e7fbcfd79f4f3f9e81bd027a00e07d9fcaf78553097cd0949c612f304b3c703093d08e9fffdc193d057a02f41de843d0a7a08f425e833d0b7a18f435e873d0f7a24f441e88bd137a28f455e8b3d177a32f479e8c3d1d7a40f47de913d237a42f491e933d277a52e0c5e943d2afffef4ade963d257a5cf4b5e97bd307a64f4cde9a3e367c70f8d5f1cbe3a7c78f8f9f1dbe377c7af905f203e3f7c86f91df22be497c84f919f223e4c7c90f935f2c3d31706acff17a3aa7c4b6a8398e11975a2522372047f8436fffee0cdc2a38347ca8f93de9bbe4a7c96f4d9f28be557cb2f941f2d3e5e7cb6f97df2e3e607cc6f9a1f30be627cc8f975f32be667ccef9a5f353e6b7cd8f9b5f387fff706cdf85c1bbd357ce6f4e9f373e747cdef9ddf393e7f7cf6f9e1f3ebe7e7d00fa05f3e3e827d06fa15f433e887d16fa25f43be8a7d1afa11f463e8f7d22fa39f493e907d26fa59e9c383867f4bddd54da6254288724cbe513011c4025bc2533d3bfffefa69f4fbea07d2afa6df4bbe9e7d44fa8df50bea57d48fa9df543eaa7d58fa99f54beab7d5afab9f57beb17d64fad9f5a3eb07d6afacdf5cbeba7d70fb07fffbebe7d7afb15f61bec27a72fb11f633ec77d9afb25f643eca7d96fb39f68becc7da4fb41f67bed37daafb59f6bbed87db6fb51f6ebedc7db2fb81f70bee57dc8fb99f73bee97ddaf501c1e33ff5f02aa693142146392c5f349820e3b12e412a7fffaf7e7dd0fbc1a0138557dd6fbbdf763d3c7dd4fbc5f7b3eee7de4fbcdf7a3ef87deafbe5f7d3efe7deefbedf803efc7e08fc0df86bf077e12fc2df843f0c7dfefc2bfffaf82682ef509c1f3f0e7e24fc45f87bf107e26fc51f8b3f157e2efc69f8fbf187e38fc65f8dbf277e3cfc75f913f217e4cfc91f80bede7d76fa61f3abe527e54fc8df95bf2c7a8ae1599feaf96553898410a29c7e2f6a4bac71189590923fffda0cb4187a82fcb5f97bf2e7e62fcc9ea23f337e6efcc1f9abf3a7e6cfcd1f9dbf387e72fcf5f9e3f467e80fcf9f9fbf417e88fd09fa2bf477e92fd29fa6bf4e7a8ffffda00341a7a86fd3dfa83f557ea2fd49fa9bf587ea8fd59fabbf597eb6fd69faebf5c7ebcfd7dfb1bf607ec4fd95fb0bf647ecefda5fb43f6d7ed4fdc5fb83f6c7ee4fdcdfba3d4870b0d0757caaaa84c28852ce4117b925e0389c4af0495fffebe5dc2bbd4a7a8cf525fbabf7a7ef0fdddfbb3f797ef6fdf1fbebf7e7efefe05fc13f837f0afe01fc23f867f0efe21fc5bf8a7f18fe35fc9bf8f7f2afe59fcbbd4cfffebe0dfcc385a7a9af541fc83f947f34fe6dfccbf9c7f3cfe85fd03f9d7f3efe8dfd13fa47f54fe99fd2bfa97f4efea1fd5bfae7f5afebdfd83fb27f6cfee9fd9bfb77f7afeedea9385b6838be51555a611429071fcbdb12ec1c48256c2497fff7a96e171a0dbfb87f72ff09fde3fbe7f80ff05fdfbfc57f86ff11fe3bfc67f90ff29fe63fcb7f92ff35fe73fd07fb4ff49fecbfd17facff55feebfd37fb6ff73fffb41e70baf545fef3fe07fc2ff7dff1bfe27fd0ff91ff33feb7fd8ff9dff53fe57fdeffa5ff73ff37fdaffd1ff83ff57fe2ffe1fff3ffc7fed0001fffc0018004ffe5ffec004800af599c2f34205f30aa79315214739305f3c9830e3812e812adbf1bd4effff000dea7bd638017001e007c0088015001a004c00c801b004e008c018801d004a00840168033005200dc020802f008600e4023803f008a012c0248050f591eb2b7e2804ffffe014bd538057009a016c02a805900c601a402e806100be019c03a806b00ca01b4037807300ee01e403e8085010e023403f80890c0a17f4301808b011e18240487acee26da01af4254fc96d90761c242eb64a486e48900086ffffd9ff404f80950125eb4404b80a50132026c04e80a3014202ac05480ad014e02c405780b5016602ec05c80bf017a031406880c3019a032c06b80d301aa036c07080e5019ffffc06f6808f5a6038c06c80dd01de03ac07380e901f603b407880f301ea03dc07f80f902060424080810502220464089810b022a046c08b811d024a047c09081230bfe04a3d6a7134d07d7bfaaa94be884a8e31179925a0381c49f0475fffedef9c2cbd3e7adf024deb5c098812b025e04b40998135027204ec09e81370292055c0a0814502b2053c09f81470296056c0b0815102ba057c0b1816902d605937bffffee272059bd6d8176f5b1eb840b6816f02e205d40c0817902e605ec0bf8185031605f40c18187031a063c0c88195033a069c0cb81a1033e06940d181ab035206bc0d986070359eb8b89f6842be6d555261342927204bdc12ef1c4c257024a215ffffecf11bd0b423680ad089bceb79c6f36de69bccb7986f2ede59bcab7946f26de49bc8b7906f1ede39bc6b78c6f16de29bc4b7886f0ede19bc2b7846f06de0bfffb4264256e275a1d389e678ee181c1cb821700edf91be0b2d66ef6dd61b9ab7126ddedb31b54b6866cc6d901b0eb5fa6baed6d1ac8b56e6a96d4a1a82b4e2697f036a06c430b81b6f5cdbcf34245f3caab1313a15e392a5f309818e3a12e212a3fffbd7281b90375ebb3d7781bd037e07040e181c9038e07140e581cd03a2074c0ea81d703b6079432281e303d207740f781e703d61924321864b0c9a07b43498688f5b9ebaffff81f0f5d207cc0fe81f503ee07e40fd8201042208140ff8203041208341058217041e084c1038219043a08ac11886910436193c367868b0d1a191c300822f045a1a8c11a7af6e28da12af80555a97e10971c662f3a4b50705894208f3fffdebc3d798229046608dc11c823b047a090411f82430492091c125824504a2094c126825f04aa1974130825d049e095c13782710d1e1b4c36c86950da21ba436b7af5fffdebe4139827d04ea09e413b827f050e182c140860f0c1a184430c86150c26186c30f862f0c4a188430e86530c4618ac36d86d50e361c5436f86990cae18b431386310e320a33d8670bed0b17ccaaae4c2c8534e4217bb25da38a44ad0497fffed09da14bd87685104f60a2414186350ca2196c32a86590cc2197c33186650cd2199c33586730e2e19c433a867b0d2e1c7434e87210e3e1cbc3ad87a10eba1c9343efffecd11a1541427b11052a19dc336869f0d4e0a3c34d86a10d561a9435786ad0d661aa435b86bb0d621af436086b90ec21d8c3b5875f0e4e1b8436e86e30dce1bac37287a50515ec5b8246876be85565a6154294720cbdd12f11c50257c24b3d1a7044e18bfffb8a07b1304c5ec53d8d829f05360a5c14886f70dda1bd437c86ef0de61bc438086ff0e461bf4381872d0e561c1c39887330e7e1ca439b8fd70e6bfffc14e7b1ce381ec6382770c30525eaa3d9082a30e760a6415a873d0e861d1439c87490e8e1d943a687690ece1dbc3b687710eea1de43be87730eee1dfc3c187810f121dec3d182b6f649c50b43c5f34ab35313215d39285f2c9810e3912e0129ffffafb77aaaf3557dc37537aacbee471ec3c282a5055a1e343c587a90f1e1e9c3c987af0f5a1eac3d987b10f6a1edc3dc87bb0f861f1c3e087c50f961ef43df87c9fffd7ce0e0a5ed8be19ec8b8237b2705761f53d8f87d3057a1f443e787d90fce1fa43f587f90fda1fbc3f887f30fee1ff43ff87f51002200c3fd8807100a2024406880b101e204415c7b2ce0fda1eaf9d556298b10ae1c9a2fa24c2071f8976095ad005a15ffff5566d119e8dc40a7b29102e206440d882d057e207c4178831106620d441b8839108220fc41d8843109e211441e884b108e2124428884d10ae214c43afffeab41a033430885510b5a2141617b5910b9ed5442f886110f621cc432888310ee21e4442887d10fe2204443888d1132219c41087db0f2a1d3c38486c30cfa18dc4478f8f11220b13d957144d1217ddaab54c528580e4b97ce260a38f04b984aafffef6a5a20bdaf888905820b2c1638893112e222c44a889d114a228444d88a71156228c45c88bf115a22ec46088bd1186232c4628f911f26231c7ca8f991f363f57fff7be0d10e0b23dab82d1059a232446688d111a6236446788df11ba235447088db11ce235c47688e311d223cc4758fdb12023f7c7ec8f9d20ca3f8c4789969324664847f0890305a5ed738676900be7d550262b42c47264be813071c7c25d42562a61fffecf25eac2f84890711fdead4487890512162424153890d1222245448b89131236246448e8921124a248c497891f124e24b449c8931126625144a38949129952e2fbdfffef6c2252c4a8685f059e255c4a77b5b125225544ae896512b6254c4ac895f12c2258c4b3896b1256239444f885910261f343c387410df61ad43378629324a418c4b782d4f6cdc21b43f5f0aaabd2ff212f38d85e8c96d0e11129011fffffc4b482d6f6c60b644b8897512fe262c4bc897312da26444c98995133625dc4be898f131a265c4cf89a1133226ac4d489b12052409c4ce89a32042407c80e901bfffdef9c16e89a5135e0b6c4d389ad136626dc4da89b9137626f44df89c313b227544e289d113ae274c4ed89dd1f4241844ef906d20d63e5c856906713c63f747cf996b2046279416f7b64e101a412fc4559c98c90b09ca02fae4c38722897c0967fffd7d0342d79a705c227844f67b3713ce27a44f789eb13e227cc4fa89f913f627dc50189ff141227f450b8a19143a286c5118a1f144a28845138a29145a28bc518fffebe89a223db48a2b14660b8c51b8a39147de6b451a8a41147628f45238a49148a290c5258a01138e260449d88f5115e21a441187dd0f2e1d4438586c50cfe18e4c9390a9149e0bebdb571c2d21d7dd2ab64c5a858ce4d97d2261239004bb84ae707af6da2947fff82fd14a60bfc1818a5d14ce298c52f8a6114d629945348a6f14f229cc536906920de409453890b5215642bc853992921da66b4cb6992d335e66c7fff7082f6e20c2453b8a75060e29f41808a7b150629fc5438a81151a2a2c5548a89150a2a8c7da8aa51fd23f948389133216243c4879902b32ce65cccd99975325e66e487a8a8f0615ee7b863690cbef954ea62e42c87270be9930a1c8225e0257ffff4226df9da173db77b790551eddc17482e505d62a5c177893715563e8c5538ab315622ab45578ab5156e2af455d8ab9216644dc87d90ef21ee44d489d913d2271edcc18270c9fffd076bd7d6795061deadc1868313157e0c645638ac515862b245608acf15962b345688ad31f4e3fb489f907921f2451c88090bb20ea40bc7fa8faf33f6494456a8310f6e9c5234325eceaa7d2ef211538985e0c95d0df11250117ffffafa312baf6060c5418d831715d22bb45778aeb15e22bdc57a8af315fe2be457e8b0315f62c045838ffb160a421c7f3907332de66d458499f533e667dccff99bbfffc4b02fa483210639ee941a18b0f16162c3458a8b1115ae2cbc5988b1316662c5c59c8b35166e2cf459d90b91f5645fc83e9a3b347a3fc4d229a05337e65e4c999a3924262cfc1a07b9ae295a41afbc556498c10b29c9e2faa4c30721897a0962f4719e5ffff7aaecfb9eacc176831f06460d141a78b1916362c7456d8b4116862d1481d8b47206e2d248198b4d228240b485b917921fa45ec8a191c522fa47048df69030691ee641a37b43fffd9e441a67ab906960d545a88b4b16a62d6c5aa8b4f16ee2de47d48fef206a41ec8609183240e46148c09149220642f483b90311fd63e94d23918717760d43d7e714ccfbd7932a5d4b2c8334e02173b24e436a447004175599fffdec03d5e7088f7c608812f25f4d16ae2c841118b7b16c62dfc5ba8bc5177e41045de8bcb178e420486390c334824334d009a8b220a692cd1f9a83350269fb81dfffe4b4d55baf7d7afef701ee8c1a98bc306ae2d645c08b7d17062d845e68bc11f622f245ec90831fee42fc87f91c3358e6b34d43903d349267e4cde997732626a3c9078bd30711ef7b8e36810bea95692618429e7218bde92f41c56258824cb4477b7ffffe0cbc5068a0b15bdee9c5028b6716ba2d7c5918b8517122e345c38b8b17a22f545e78bd717ba2f6c5ef8c0117c62fd46038c03181a30146048c0b181da427fff7ba0f756312460883271832304c6238c4b189a306c5f08b9716ca2c7c56c8a91149a281c4e0897b126a23bc4548863103a1f5c3c8874b0e0a1afc33c863335a2462462a838cf759c5434405f4eab5530ca14c390e5ef897a8e2c12c6126bfffbdce8c1506b20e2c60b838718a2313c6298c5718b6317c925918d19223234904924f239247549269293252a4a44d629a0335226b2494c9ad5350a6c2cd899acbfffe3173dd7838f18c2323c1c88c9507263354649918f220e48148a691cd2416494c8e3929d24aa473c96b9257263a4d8cd6b9b0d359e6a24d2199fd336e65c4c959b17298231941ce7beae39da42afc2559e98c50b39c9f2fac4c34722097b0965fffd51da168705abc159e738297074e109c1db845708ce195c34b86870cce1b5c443887710ce1b1c4238837104e205c40387f70fce1f5c3e387b70f4e1e5c3c3877fffe85417d2b8e5689ce29d56bb86a708ee095c0437e56f80de7dbbe37596e6cdc4db7836cd6d54da1db3236416c3cd7edaec35b56b24d5bdaa635296a0cd38da604da8950719a60e53df27112d2257dfaab94c5e8598e4e97d4261639084bc84b0fffebea20bcbdf68b6b16d20d741cb8c1f183a316464b921123a6487c6338c6b2326472c90d921524b2497c94b92d9361e6c54da99b1136aa6d5cd8c9b5936b66d72fc1ffff05e9edf41af839917ca32747f98c6318d232647d68c9b2072431483f914523a24424885920d23164a8492e9b5f36c26c6cd699a9734a2682cce2997f327273d49518c9f0735efbb8ac6862beb1568a61a42a27220bdf92f61c5a259024dffff6892f751eecbdd8836506b62a4c192836706d632846108a951532443c66b919b221a465c8ca929f2322499495291db242e4a9c92d929b25ba4aac970931f25bffffbdf468950651ecbc1cf7bb506de0f4c1d18c73194a32b47d98ca31ff240fc8ce90c923b2444484292e3255a498491091df2332453c88990cb2112410c7fe8fb739f24c8466c83ccf7e9c7134885f80a9ed319a16a39425f609878e4612fa12d3fffbdf87bf7079e0f441ed8b9517222e3c5cc8ba1172631bc5cf8b9d1736433c65491152296454c8aa9add22ae4544dcb9b2337326e6cdd09ba3373a72cce589caef7f3fffbddb832b07ae0f546128ba31856339c6558c6d194e32bc63b90d32002336c7dd9119396e4234823915f233e6e7cdb49b1d35ca6a7cd2c9a13339a661cca09ba525ca337c1ec7bfee2a9a1a2fa955a6985d0a71c852f784bcc71509610931fffda453dbd83dd17d62e945f38be917de2fb46148c2f185a308c6188c27186630dc6388c35196a32ec63a8c7f19ba32e46708cb719c633946748ced19de33ac678fffed01e33d3df98cf31abe0f8c6b08cb119ee32cc63c8c3f17ee2ecc5b68b2515c22a6c52a8a0f1392260c49e88f7116221ac41287df0f321d4c38686c70d0218ece7b93231aca104be1271d2d2317e1aab44c6885a4e5117d92620391c4bf04b5fffef84df0a41ef8c3b187a0e8467c8cfd23c23ef490c92db25d2499c973932726566cac9969365264a6ebc9b3936b374e6ea4d469bb7385a70ace149c27384a708ffff7bfcf7720e9c1f08d671a4230e48018ded211e412488d915b21aa46948eb91dd243a4cbce7d9cbb25de4aa49319bab36c66c7cd6c9a93349a681cce0997b326a70dc9b68def0835f0ab8e4691cbf15558263542d8728cbed13111c9025fc25b33f3fffef57555dc12c8419082e2fc420e841f164e45848d38bad234245648f291e323ce488c975922525e24bb4998933326d24dbc9bc937327624ebc9b893ab27dd55e7fff836d1a359f841f27c2d07520f9c20a8d631a3250d49d693b3298651f4a1b93f1276a4dd499a92f5255e49a491391e92346457488b90d1211641147ff8fb9396a55346b48424f7f5c74340a5f5eab5130ea15439165f0897c8e3012ce127bfffc15783351a4dc55b8af8d1d1c6237d468f8deb1ad647ac71a922b1c6e48a49169b7124624bcc97c9c3b25f670d4e3d9c79386270bce199c7138de71b4e359c68e129c4541f485bbfffe32f467d8ba71a5635b46f98df11bf64cdc9c093a927e62b749be943939fa71cca629c3d2b2e6ec4db29b2535be6a64d299a0d338e6604c9d9c752bb637dc2107b32e2a5a04af4854fe96e50781c272ebc4a546e609030875fffd7c546978d29084610a46b78d231a4a35c46b98d77245e35d4935926d24e249bce21927324ee6dace5c9275398272f4e7f9c77397e740cec49d013b0a760cec0ffff08b57c442138e3918f633045d48d3119fe35ec6fc8dff276e4fdca6494832a1e50f4aa89d0d39867204e1f95dd37666db4d939ae135366954d0799c9330664f4ec695951c661173e177162d22d7e4aad64c6e85b8e5297dc262639284c084b86817fffda07b40d686ad039a19b4396896d13da22b4746898d1c9a38b47068ded1b9a36b46c68d6d1a9a34b46868ced199a32b46468c6d189a30b46068bed179a2eb48dfffed135a1bb41067e2cf319d6338966cccd0d99032fd65b4cadd94a3271649cc8ad90431e56384c67d8be3159626cc44d87830cd6154c21d8323041603cbfee720cacd8e4108bdf00b8ea68e6bead56da61e42aa7230be192fa1c6225a024fffff84311a6e34cc22c8d350b7a4ce4696937f265250fc9de93b9278a51049dd943b37fa511cdfc9bf737ea510cdf89bef37da6facdf49be737ca6f8cdf09bdf37bbfffc681846107de390c71e842d1afa4acc8f694cb26ee4fe499f9385277e5424a3d9d8b2aaa7424e639c7d38924decdde9b7736626bacd529a5f3432674ccc699473806511472385b8f861c45b48f5f90ab6131b216d39485f6c9890e49130012dffffc1d6557108d234e471d8e3f278e4bfc99d944928965134a279453391e5204a469ccb28fe7214e839d53290a753ce879d4b3a92751cea29d433a8274fce9e9d3b0b7ffffaabd83ab1bfa380472292b125ee4cf4a6393c327ea4e0cac994512916553cec795533a0a7314e3f9c3937e66eb4db39b2135b66a54d279a09338665f4c9b9d4d2a1639242317c04e1b9a3bafae55b898710a99c8a2f824be07178966093abe25a08ffff7092bf19be1382a7056e0a1c26b82670d6e2c1c38b8d17096e2b5c57386f7198e2cdc6538707190e31dc6338c57188e30dc6138c17180e2fdc5f38bdfffebec17c838ee68a2e2c9c42b8727090e0b1c04b7e66f86de81bbeb75a6e6edc51b78b6ce6d56da21b32b6426c3ed7f1aecb5b66b26d5c1aa6b52a6a0ed391a60ce8593c11cee16dbe19719ad2417e3aad94c7285c0e5397de262a39304c184bafffed149a2cb88d7118e239c47b8927122e241c5a38ce7192e32dc5b38cf71a4e399c7638ef71dae3c1c78b8eb71e4e3d5c7a390a71eee421c83b906720ae411c81b49168f1fffdc79b8d07172e251c39b84c705ee031bf4b7c66f46de01baeb73a6e2edbd1b68b6ae6d16d9a1b22b6226bfed771adcb5966ae6d541a96b50a69ced3127644ace8e7b08c9eeeb90c68a0be1d55f25f54258718cbcd12d11c1024fc23b7fff70eaaae9c69b8b5709ce351c6b38d771aae3d9c7cb8f87216e435c7db909721ee439c89391072ace445caa395372a4e545ca8394f729ce535ca6394b7294e527fffaabf7226e3f1c6c38bc7126e1d9c283830701adfa9be3b7a46f02dd79b9db7186deadb49b57b68c6cd2d919b11b6006bbad6e9acbb5746aa2d4b9a85b4e8698b3aa2543475e85c2f869caab4925f94ab6931c216b394c5f7498a0e4b130412e60ecc69e85c5fffe34ec6a08d3f1a8635146a38d4924664f2493c930127964ffc9fe93fb281a502ca049407280a500ca00948f2912521ca48955729265764aef961ffffe0e942338cbf1c9a380c5fc8d791a96341473c95e32b3e5564a8894cd292e5154a0793cd270e4d0497e92b524f648d48f791a922c6447486b9091209640147df9d112c423afc2e07c36e565a4a2fcb554298e90b79ca82fbe4c58726898409771a9a0cc47028e0ad24ffffc7038e091b02383c9828e0d260638449a39cd5260e4d0ce8a93453b0e7324ecc9d933aaa7654f0e9e1b3b2e785cf0a9e133c22783cf06fffed1d62ebc2358e4b198e341c6c48d531d8239f4640962529aa569ca8d95e52ac2766ceac9d13399a721ce209bfb376a6dbcd949ae3353a695cd0899cb330a64fcf0c94591c26171be1c72aed2557e72ac04c7885c4e5517e12630393c4c304bdfffed14e0e0413371fb06f60ccc1bb8374f7060fac1fc842b07ee0da41f983f106c60d84219842f07da10d4201843909ee10f421b84f109de13b427584e909ce13942e668f3fffdc7d3d98846d087e10141d8837106760be41598269044e07840cd8155021e0324041803cffedfec3fb57f24fdbdfa63f297e0cfb8df603e9d7cf4f95e7674acc8ec509e5eef391468aabe31560a5fa426271a0bcf92d61c1a251023dc73fffff1d0639442e48e871d0235fc70a8e85256e3a2495c92bd2576746c95f92c1399e756ceab9de13bbe7774eed9dd93ac27754ee99dd13b9e7734ee59dc93b8ffffc2398bab1986394c70b8c7d1b06353c6808e8d28265784a8c95a529a6787caaf9d9f3aba745ce689c89388a6ffcddc9b73365a6b9cd509a5b342a673ccc499433bae57ac76185d2f875cac34985f98ab7531ea17339565f8898c8e50130e12fbfffb95a8e191b09eefc70d9457292a5264a4d949d293e579caf995e93b4657b4e459da13bca778cef39de93c4a78a4f119e2f3cc2797cf2e9e5b3cb2795cf2a9e53fffe3433de171fd1cae362c9c4955d28224f3ca6894a12c46516ca8b95a33c4e77aced29d5f3a32734ce469c4738026eecdba9b2f35d26a8cd2e9a1733a2662cca29e652bde3a2c2e57c42e57da4b2fcd55bc98ed0b91ca92fc04c5c72709850979fffdf0fc2e78c851762393c5f98e551cb239747308e5f1d1e3a4c7488e951d323b3c74b8e9b1eca3b2c7b08f5f1d923d6c7ac8f571eaa3d4c7a88f4f1e9a3d2c7a4fffef80e3b1c74e8e671c42112c6c38d511a1233146438c4117f62ed45b78b2915c62a7452b8a111396261449f88f9116621b441387e10f361d5438786c90d0618f4f1696271ec61743e1e72b8d2657e7aae24c7c85d0e5617e3263439444c404bffffe84d5e9ebdc2722af7120ce49a67b871992518c136945d28c2517ced39e313c42798cf159e673cea79acf349e6d3de27bbcf399e713dd27b9cf729ee33dc27b7a175709ffffdee2bd9c7c4507f9e9fc2378d0b2a42528cb15956729b679bcf199df13b567594e8f9cd939267134e039bc136f66cd4d779aa934c66874ceb999132967bacad68ecd09f1ef0391768acbe3556225fb426471a4bd012d71c1c251423e4a67ffff0badf10476a8f7129be535ca5394d929ba5384a739e3729ca79dcf5e9ebb3d7279e4f5a9eb33d627abcf569eab3d527a9cf529ea33d427a7cf4e9e9b3d33fffc27a8ed0f71a4e2c75194152ac652ac9e894e32bea5474f7695a93cf678d4ef79da93ac67474e6b9c9138967014ddf9b7936666bb4d539a6134366754cc799493d6e58a47ae85d4f891caeb4975fa6ab81320a178395e5f9898e8e5413161309c8f46c6ffff1da63a847328ed71dc23b6476e941726964d24a5294652a2655c4ab7956d2ad655a4b1795652c6a57c4b1896bb2ab655ccb1996b32d625abcb5696aae5963337fff8ea51cc6387c6ac8d8f1ece344cb1695f72b4255d4a8a94e9295251a4a0e93d727224d4498592c524fe48e48f991ad22ce448486d9095209e40247e19ef32d6e3b7c2387bc4e459a2baf8e558a97f10999c6a2f424b60707894608faf617fffaf287b04f60e11e423a8e1d272e0de49c99535271e4e34a97952d2a5654a4a9395252a465b14a8f97932f225e3cbc6978b2f125e1cbc297832f025dfcbbe5fa109fdef2c7b47b3dfffdeb041dd96bd0bb258e4afe95af2aee54c4a7594ad28ce50649e99395269e4c24961927d246e47c48d59165223e4364849904d200e3f04f7c97971c4a11dbd84716ecfc9794aa604b2e8338e02973c24e636a8470841895abfffe11ec7148ea72b6256ccadb95b92b6a56f4ae095bb3dea7becef69ef73f1a7bf4f7f9f873f0a7e0cfc09f7f3efa7decfbc9f773eea7dccfb89f6f3eda7dac7b5847f2b87fffc9ec8e23283e55eca9b94f12d6a57e4b1f9f033d7e7a0cf1e9df73b6275ace929cdf3932714ce069bc737026cecd7a9aaf34d2688ccee999732a27e2cbce8ead09f5ee438ff686cbdb555125db42247124bc012b71bdc249422e2ac35547fffd56faae755c2ac295732ae3560eac19582ab045606ac09580ab0055feabf957eaafc55f6abe957caaf855eeabd957aaaf455e6abc9578aaf055deabbbfffaae5558eaa915412a5f5478a8654fb29d35360a6354b529475248a40546f28bb5130a1d5429282f50189fa53e327a34f009d7539d27174de89b45357268b4cd13d825b1c7b785daf895cb0349a5fa2ac2131fa176395a5f9098d8e5213121303fffb9627c4ef815cadc6aa83b52841caf4a0d9ec9067e508cf619f013e967c3cfa39f453e867d04f9f9f3d3e767ce4f9b9f353e667cc4f979f2d3e567ca4f939f25fffdf05b91f7204e365ef2423e84fd2d863b94afd9f8f2c6e7c1cf629e7f3c7277cced69d673a42736ce4a9c4f38126f0cdbe9b3735e26aacd329a1f33b2664cca69f492f2a3dcc2ee7c46e591a4dafd2561299010bb9cae2fca4c70729898a0983fffd552bdcb7b9319064f6c28293dcbda24f54fc483af3e9a79f4f849f913f2a7e5cfc99fcf3f9a7f2cfe49fc73f8a7f0cfe09fbf3f7a7eecfdc9fb73f6a7eccfd87c4cf803fffaaa75ee1077a1204aff96b91b225e6cfce9f4f3e0a7b2cf429e3f3bf276cceb69d2739c2726ce2a9c0f37926e0cd9e9af7356269acd1299df3332654cfea963d1db61403de77232d1617c7aac64bfa84d0e3597a225b238404a3847e9603fffe3ddca577c532c125804bd097a33e227d44bcc9f0b3fa67f450319fd940be7f7502d9fd740ae8155029a051409e8135025a049408e8115021a041407e80f7fff8d972b7dee3ca9996052c8255e4b5f94ed3fd27e6cfaa9f173da27a2cf229dff3b7275cce969ce73942716ce0a9bcf37126d0cd7e9ab734e268accf2999f32b28164bcf8f750bc5f1439616938bf5d587264542f872ccbf513211cb0263c2637fff7c0cf8aa121428384890a12332ca7795392c9e54ecb2596072c8e5914b2196c1316a5b24b1d98af315a5ea4c5498a7314a628cc50989f313a626cc4c9897312bfffbe0a848f1dc5ed04bd2844707f65b2c28196492c22572cac2953f29f252cca36942727c24e6c9aa930f25924a0c91e91f7236245ac89290df2132414c8068fc740c262c47b685e0f8adcb3349d5fa8ac2d321217939605f9c98f0e551318130ffffb41483bf078a0edc1e096571a2253d4a79957d2c9a5a44b47968d2d165a24b4396852d065a04b3f967d2cf659e4b3b96752ce659c4b37966d2cd659a4b339664d28262cc2868f79fffe5eac21d83f52d9a177cb29960d2b8e5604a9e94f7296251aca1293df27324d4c98692c7250248ec8fa91af22d2448c86e909720a2402c7e2a0652d2639a41e57b34e369a062f4a550296e10779c262eba4a506e589020873fffdef4c288851b1c4e5714fae95c90a1e7d5d03a850b3f467f6d036a135426684c5097a12d425684a5093a1254246848508fa11d4236846508ba1154226844508785e7080ffffc2207b3b2d9e121cc55a0671c567f7cfcc9f533e1a7b1cf409e3b3bea76bceb49d2339ba725ce289c0b378a6dfcd9c9af3355a699cd1099db332a653d09b97a71dd6144bde37230d1717c9aaca4c0284e0e3797a625ba38504a584828d931d3e3bd4774ffff2afe80bcac18ea940527f85012a0234042807d00ea01b4032805d00aa0134022803d006a00b4012801d002a00340027ffcffe9ffb3ff27fdc7bdffff1d5e5b4472da1391b2a5a5502e8d0f3fce7e84fad9f153d9e7a24f219dfd3b6e75c4e959ce5393e7164e099bcd370e6d04d7d9ab534de68a4cf1999d32ae80b4c5c8eef0905f02389568ecbeb5572261b42a47224be012f71c5c259424e385370a5fffdc8db8b87176e509ca0b91a727ee4f9c9eb93c7276e4e9c9cb938726ee4d9c9ab9347266e4c9c98b930725ee4b9c96b92c7256e4a9c94b928724ee499cb1ffff7238e401c6e38ba712ce1d1c28b82e7016dfa1be2b7a26efedd71b9cb7166de6db41b56b68a6cced911b10b5fe6bb6d6e1acab5726a9ed4b1a84b4e6698740e662dc7768492f81dca1b47a5f62aba130fa156391a5f1097d8e3212d21283fffbd5f712ecf360f1c6cc969d2d365a64b4b96d52db25b5cb8d96d32e2e5c54b8997112e1e5c34b8597092e0e5c14b8197012dfe5bf4b7d96f92dee5bd4b7996f0f8ba62eb9228f80d04e5ec7fff85eb2dce5a84b2d96152b9e5624aa194fd296e51c4a1593e5273e4d6498992cd250e49048fd91b522de44a4871909d20ae40447e5a0272e3a366c2217ac2e2619e7af06547a95d10559be22e3249406c388be07eb070bfffc224837ee48614542b185190801ef442ad851f0aae15542a985510a9e15342a585490a8e15142a185410a7e14f429d85390a6e14d429985310a5e14b429585e5fffdc90428b7b3f091611141ff83b906e60cb417382a104b608540e78189028603f405b80710055ff93fcf7f58fe25fb33f437e40fbf5f6d3eb77d28f9c5f27509e98bd1dee1563e087288d1ed7d92ae94c40855ce4717c525f838cc4b504a18529fffe367c6ce8eab1df23cec79c8f371e6a3ccc7988f2f1e5a3cac7948f271e4a3c8c7908f1f1e3a3c6c78c8f171e2a3c4c7888f0f1e1a3c2c7848f071e0a3c0c7beffff1df63acc7358e2d089a36846ab8d15199e32246218bfd176e2dc45958ae5153e296450989cd130e250447d88b510de20a43f1879d0eae1c4436586850c7e81a4c5f8f3d0a45f07394068f8becd575262142b0723cbe312fd1c6825ac2517fff728b0815f064b289655417682e3e099fe3416681ad057a0ad415682a5053a0a54146828504fa09d4136826504ba09541268245047a08d41168225043a0854105cb4ffff7bdd2dc5ed1d09f849d2e32820501d9ff53f5e7da4f919edd3d2e7944f059dc53afe74e4e799cad38ce7084ded9b95369e6c24d619a7d346e67c4cd599654162630c7a0856ef845ca4347f5f6cabb5312215b39245f249800e3712dc129617b7fff85f10aba5c7c6ad97292db65c94b6e97212eca5d8cb93975f2eba5d6cbac97572eaa5d4cba8974f2e9a5d2cba497472e8a5d0cba0973f2e7a5cecb9c9737fffe63142b08ef3081a5eb4229972b2dca5a7cb2c96132b9a561caa094fb296a51bca1493e3273a4d5c98892cb250a48fc8fc91b322da449c870909b20aa403c7e4a1412ece3dfc2f47c5ae5a1a4fafd6561a99110bd9cb22fd24c8072b898e098b416a3cfffff97b9319a633d0a3a25d3192896512ba25542768945127a24d44968925123a2454486890511fa23d447688e511ba235446688c5117a22d445688a51139723fffe582c75a97af42925da505ea06f40627facfd29f5f3e327b4cf469e473c0276eceba9d2f39d2728ce2e9c1737a26e2cda29aff357269ccd1699e73342656d13098c71e861493e0f728cd1f57da2aeb4c448564e4817c725fc38d44b604a3724af7abfffc773988b2f6a621cb0796df310261fcc3e987b30f261dcc3a987330e261bcc36986b30d2619cc32986330c2617cc2e985b30b2615cc2a985330a2613be2f98d3fffe3e1b8dd97b72ec25cbcb7496a32cba585cae8958b2a8a53fca5c9473285a4f9c9d0935b262a4b3c944924323fa46dc8b8912b21ca427c82c90131f9a81dcc448efd0ac9ef6392368b4be4556425ff426c71b4bd212db1c2425242403e32ffff1d625dd4bb998432ede5b84bb5983b307260dcc1a9833306260bcc16982b3052609cc1298233042607cc0e981b3032605cc0a98133022603cc06980b3013fffcc6098851d6ded14bd9976d2e665bb4b5396612c365754ac795492a0652f4a3b943127d64e949af931925a64a349239201237645d489790e92146417480b8fd144a660fc7c185eef8c1cb3b49e5faaac31321a17a39625fa098f8e56131a1312831af4b8450f69a5dc5081a10141fffffd07da0f941ee83d5079a0f141de83b5075a0e941ce8395071a0e141be837506da0d941ae8355069a0d1419e8335065a0c8f8b2896ffff983cbd16850c246a0b740e280acff29f9f3eb27c4cf669e873c8277eceda9d6f3a52738ce4e9c5738226f2cdc29b3f35f26accd369a2733c2666ccaaa0fd31063bc42af7bcce475a2a2f8b558497e50981c672f3c4b54706094308f5fffe5efc73797bb2e5a5ff4bfd97f92fee5fd4bf997f12fde5fb4bf597e92fce5f94bf197e12fbe5f74bed97d92fae5f54be997d12f9e5f34be597c92f8e5f14be18f8531966234c20ffff2f7a5ddcb9896eb2d4a597cb0c95d32b1a551ca8094bb28ea50bc9f493a326ba4c5c968928b248a47fc8dc9173225a439c850905b202a3f3d0a998031ce21043da871bed0597a6aa844b7683c8e149760252e3738482843c85b5fffe16c42d77c1b0b5616a42d385a50b4616842cf859d0b3616642cb85950b2616442c7858d0b1616242c385850b0616042bf857d0af615e42bb85750ae615c42faffff0ad21473da5849108aa103c1e48383067a0bdc158826b044a077c0cc8153021a031c040803affe9febbfb47f22fdb9fa5bf287e0afb89f5fbe9c7cf2f95a897cc688f450b65f08394768fcbed5576262342b47244be412ff1c6c25b42527fff98d731aa6464c8b991532266444c87990d32166424c83990532066404c7f98fd31f663e4c7b98f531e663c4c7798ed31d663a4c7398e531c66384c6f98dd31b7fffcc6c9893309a601cbe097792e6a5bbcb5496632c3a575cac8954b2a0a52fca3c943327da4e9c9b0931b25aa4a3c9249203237a45dc89890eb214a417c80c8fd344d6647c7c485faf8d1cb5b4a25fb2ac41323a17e396a5fb09918e5a13221322138c24d8499092ffffc26c84d709aa134c26884cf099a132c26484c7098a130c26084bf097a12ec25c84b7096a12cc25884af095a12ac25484a7094a128c250849f0be616b42b38521fffe1254227840907860df419b82f10556099410f81d90326053408380c100f600d3ff77fa8fec5fc73f6b7e90fc95f813edf7d78fa65f3b3e53a1452ffe39b426d7b48e36da092f49550096dd0771c252eb84a4c6e509010871444bfffc2b57bd7311e886d10ca217442a884d108a20f441a882d104a207440a880d100a1ff43fa87ed0fca1f743ea87cd0f8a1ef43da87ad0f4a1e743ca878d0f07c6344c7fffcc2284dd4296841505fa07940667fb4fd39f613e367b54f479e493c0676f4ebb9d3139d67294e2f9c1937a66e34da39b01357669d4d1799e93346657510e98911dfe15b3ded7248d16d7c92ac94c0084dce3717a525b8384c4a50481a2b1fffe17dcc8da2a9454e8a95151a2a1453e8a7514da299452e8a55149a291451e8a35145a289450e8a15141a28144fe89f513da27944ee89d5139a27144de89b7fffa2674442612426fa14f4212830d03ea0373fe27eacfb29f1f3db27a4cf269e073b8275ece9a9cef3952718ce0e9bd737226d2cd829abf34f268cccf699a732c28ab4c8e8f8b0bf1f19b96a6942bf61587a64642fa72d0bf593221cb22640263d0ccffff432a60050c8a18f431a862d0c4a187430a860d0c0a17f42fa85ed0bca17742ea85cd0b8a16f42da85ad0b4a16742ca858d0b0a15f42ba856d0aca15742aa8aad132a21f308ffffd0a6a107418281ed01a9fef3f527d8cf8e9ed73d22792cf029dbf3af274cce769ca738c2706cdea9b8f36926c0cd5e9a77346267accd2995f4326601473984e0f69dc6f34155e98aa0d2dd20f138505d7c94b0dcd120810ee877ffffa1db43b2875d0eaa1d343a2873d0e6a1cb4392871d0e2a1c3438286fd0dea1bb437286dd0daa1b3436286bd0d6a1ab4352869d0d2a1a34342867d0cea19b455e89a5111ffff432e8545085a0c540fe80e4ff99fad3ece7c84f6d9e953c9e7824ee19d7d3a6e73c4e559c65383e6f64dc99b4d360e6b04d3d9a3533de66a4cb1a1dd30963ae42937b94e405a1c2f6f554c977508a1c4b2f044ae46f8092708bdfffe379c6f28de31bc2377c6ee8ddb1bb2375c6ea8dd31ba2373c6e68dcb1b92371c6e28dc31b8236fc6de8dbb1b7236dc6da8db31b6236bc6d68dab1b52369c6d28f8d1e8e3c0475d8e751c5ffffc6d18d5d1a2e33446458c4517fe2ee45b98b2d15ce2a8452d8a15139e26244a188fd116e21c441587e50f3e1d6438986cd0d0e1905086977b1bd2115bd627132cf41783aa3e4aea82b0df1971a24a2362045f83f6
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 20825 21315)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 20825 21315 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n83 := eval% (catRows 20825 (row 17 35 35 P) 83 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n83eq : catRows 20825 (row 17 35 35 P) 83 0 = block0n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block83n83 := eval% (catRows 20825 (row 17 35 35 P) 83 83)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block83n83eq : catRows 20825 (row 17 35 35 P) 83 83 = block83n83 := by decide +kernel
def block0n166 := block0n83 + (block83n83 <<< 1728475)
theorem block0n166eq : catRows 20825 (row 17 35 35 P) 166 0 = block0n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 0 block0n83 block83n83 block0n83eq block83n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block166n83 := eval% (catRows 20825 (row 17 35 35 P) 83 166)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block166n83eq : catRows 20825 (row 17 35 35 P) 83 166 = block166n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block249n84 := eval% (catRows 20825 (row 17 35 35 P) 84 249)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block249n84eq : catRows 20825 (row 17 35 35 P) 84 249 = block249n84 := by decide +kernel
def block166n167 := block166n83 + (block249n84 <<< 1728475)
theorem block166n167eq : catRows 20825 (row 17 35 35 P) 167 166 = block166n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 166 block166n83 block249n84 block166n83eq block249n84eq
def block0n333 := block0n166 + (block166n167 <<< 3456950)
theorem block0n333eq : catRows 20825 (row 17 35 35 P) 333 0 = block0n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 0 block0n166 block166n167 block0n166eq block166n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block333n83 := eval% (catRows 20825 (row 17 35 35 P) 83 333)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block333n83eq : catRows 20825 (row 17 35 35 P) 83 333 = block333n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block416n83 := eval% (catRows 20825 (row 17 35 35 P) 83 416)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block416n83eq : catRows 20825 (row 17 35 35 P) 83 416 = block416n83 := by decide +kernel
def block333n166 := block333n83 + (block416n83 <<< 1728475)
theorem block333n166eq : catRows 20825 (row 17 35 35 P) 166 333 = block333n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 333 block333n83 block416n83 block333n83eq block416n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block499n83 := eval% (catRows 20825 (row 17 35 35 P) 83 499)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block499n83eq : catRows 20825 (row 17 35 35 P) 83 499 = block499n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block582n84 := eval% (catRows 20825 (row 17 35 35 P) 84 582)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block582n84eq : catRows 20825 (row 17 35 35 P) 84 582 = block582n84 := by decide +kernel
def block499n167 := block499n83 + (block582n84 <<< 1728475)
theorem block499n167eq : catRows 20825 (row 17 35 35 P) 167 499 = block499n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 499 block499n83 block582n84 block499n83eq block582n84eq
def block333n333 := block333n166 + (block499n167 <<< 3456950)
theorem block333n333eq : catRows 20825 (row 17 35 35 P) 333 333 = block333n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 333 block333n166 block499n167 block333n166eq block499n167eq
def block0n666 := block0n333 + (block333n333 <<< 6934725)
theorem block0n666eq : catRows 20825 (row 17 35 35 P) 666 0 = block0n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 0 block0n333 block333n333 block0n333eq block333n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block666n83 := eval% (catRows 20825 (row 17 35 35 P) 83 666)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block666n83eq : catRows 20825 (row 17 35 35 P) 83 666 = block666n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block749n83 := eval% (catRows 20825 (row 17 35 35 P) 83 749)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block749n83eq : catRows 20825 (row 17 35 35 P) 83 749 = block749n83 := by decide +kernel
def block666n166 := block666n83 + (block749n83 <<< 1728475)
theorem block666n166eq : catRows 20825 (row 17 35 35 P) 166 666 = block666n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 666 block666n83 block749n83 block666n83eq block749n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block832n83 := eval% (catRows 20825 (row 17 35 35 P) 83 832)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block832n83eq : catRows 20825 (row 17 35 35 P) 83 832 = block832n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block915n84 := eval% (catRows 20825 (row 17 35 35 P) 84 915)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block915n84eq : catRows 20825 (row 17 35 35 P) 84 915 = block915n84 := by decide +kernel
def block832n167 := block832n83 + (block915n84 <<< 1728475)
theorem block832n167eq : catRows 20825 (row 17 35 35 P) 167 832 = block832n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 832 block832n83 block915n84 block832n83eq block915n84eq
def block666n333 := block666n166 + (block832n167 <<< 3456950)
theorem block666n333eq : catRows 20825 (row 17 35 35 P) 333 666 = block666n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 666 block666n166 block832n167 block666n166eq block832n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block999n83 := eval% (catRows 20825 (row 17 35 35 P) 83 999)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block999n83eq : catRows 20825 (row 17 35 35 P) 83 999 = block999n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1082n83 := eval% (catRows 20825 (row 17 35 35 P) 83 1082)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1082n83eq : catRows 20825 (row 17 35 35 P) 83 1082 = block1082n83 := by decide +kernel
def block999n166 := block999n83 + (block1082n83 <<< 1728475)
theorem block999n166eq : catRows 20825 (row 17 35 35 P) 166 999 = block999n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 999 block999n83 block1082n83 block999n83eq block1082n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1165n83 := eval% (catRows 20825 (row 17 35 35 P) 83 1165)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1165n83eq : catRows 20825 (row 17 35 35 P) 83 1165 = block1165n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1248n84 := eval% (catRows 20825 (row 17 35 35 P) 84 1248)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1248n84eq : catRows 20825 (row 17 35 35 P) 84 1248 = block1248n84 := by decide +kernel
def block1165n167 := block1165n83 + (block1248n84 <<< 1728475)
theorem block1165n167eq : catRows 20825 (row 17 35 35 P) 167 1165 = block1165n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 1165 block1165n83 block1248n84 block1165n83eq block1248n84eq
def block999n333 := block999n166 + (block1165n167 <<< 3456950)
theorem block999n333eq : catRows 20825 (row 17 35 35 P) 333 999 = block999n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 999 block999n166 block1165n167 block999n166eq block1165n167eq
def block666n666 := block666n333 + (block999n333 <<< 6934725)
theorem block666n666eq : catRows 20825 (row 17 35 35 P) 666 666 = block666n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 666 block666n333 block999n333 block666n333eq block999n333eq
def block0n1332 := block0n666 + (block666n666 <<< 13869450)
theorem block0n1332eq : catRows 20825 (row 17 35 35 P) 1332 0 = block0n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 0 block0n666 block666n666 block0n666eq block666n666eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1332n83 := eval% (catRows 20825 (row 17 35 35 P) 83 1332)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1332n83eq : catRows 20825 (row 17 35 35 P) 83 1332 = block1332n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1415n83 := eval% (catRows 20825 (row 17 35 35 P) 83 1415)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1415n83eq : catRows 20825 (row 17 35 35 P) 83 1415 = block1415n83 := by decide +kernel
def block1332n166 := block1332n83 + (block1415n83 <<< 1728475)
theorem block1332n166eq : catRows 20825 (row 17 35 35 P) 166 1332 = block1332n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 1332 block1332n83 block1415n83 block1332n83eq block1415n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1498n83 := eval% (catRows 20825 (row 17 35 35 P) 83 1498)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1498n83eq : catRows 20825 (row 17 35 35 P) 83 1498 = block1498n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1581n84 := eval% (catRows 20825 (row 17 35 35 P) 84 1581)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1581n84eq : catRows 20825 (row 17 35 35 P) 84 1581 = block1581n84 := by decide +kernel
def block1498n167 := block1498n83 + (block1581n84 <<< 1728475)
theorem block1498n167eq : catRows 20825 (row 17 35 35 P) 167 1498 = block1498n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 1498 block1498n83 block1581n84 block1498n83eq block1581n84eq
def block1332n333 := block1332n166 + (block1498n167 <<< 3456950)
theorem block1332n333eq : catRows 20825 (row 17 35 35 P) 333 1332 = block1332n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 1332 block1332n166 block1498n167 block1332n166eq block1498n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1665n83 := eval% (catRows 20825 (row 17 35 35 P) 83 1665)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1665n83eq : catRows 20825 (row 17 35 35 P) 83 1665 = block1665n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1748n83 := eval% (catRows 20825 (row 17 35 35 P) 83 1748)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1748n83eq : catRows 20825 (row 17 35 35 P) 83 1748 = block1748n83 := by decide +kernel
def block1665n166 := block1665n83 + (block1748n83 <<< 1728475)
theorem block1665n166eq : catRows 20825 (row 17 35 35 P) 166 1665 = block1665n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 1665 block1665n83 block1748n83 block1665n83eq block1748n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1831n83 := eval% (catRows 20825 (row 17 35 35 P) 83 1831)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1831n83eq : catRows 20825 (row 17 35 35 P) 83 1831 = block1831n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1914n84 := eval% (catRows 20825 (row 17 35 35 P) 84 1914)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1914n84eq : catRows 20825 (row 17 35 35 P) 84 1914 = block1914n84 := by decide +kernel
def block1831n167 := block1831n83 + (block1914n84 <<< 1728475)
theorem block1831n167eq : catRows 20825 (row 17 35 35 P) 167 1831 = block1831n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 1831 block1831n83 block1914n84 block1831n83eq block1914n84eq
def block1665n333 := block1665n166 + (block1831n167 <<< 3456950)
theorem block1665n333eq : catRows 20825 (row 17 35 35 P) 333 1665 = block1665n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 1665 block1665n166 block1831n167 block1665n166eq block1831n167eq
def block1332n666 := block1332n333 + (block1665n333 <<< 6934725)
theorem block1332n666eq : catRows 20825 (row 17 35 35 P) 666 1332 = block1332n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 1332 block1332n333 block1665n333 block1332n333eq block1665n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1998n83 := eval% (catRows 20825 (row 17 35 35 P) 83 1998)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1998n83eq : catRows 20825 (row 17 35 35 P) 83 1998 = block1998n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2081n83 := eval% (catRows 20825 (row 17 35 35 P) 83 2081)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2081n83eq : catRows 20825 (row 17 35 35 P) 83 2081 = block2081n83 := by decide +kernel
def block1998n166 := block1998n83 + (block2081n83 <<< 1728475)
theorem block1998n166eq : catRows 20825 (row 17 35 35 P) 166 1998 = block1998n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 1998 block1998n83 block2081n83 block1998n83eq block2081n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2164n83 := eval% (catRows 20825 (row 17 35 35 P) 83 2164)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2164n83eq : catRows 20825 (row 17 35 35 P) 83 2164 = block2164n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2247n84 := eval% (catRows 20825 (row 17 35 35 P) 84 2247)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2247n84eq : catRows 20825 (row 17 35 35 P) 84 2247 = block2247n84 := by decide +kernel
def block2164n167 := block2164n83 + (block2247n84 <<< 1728475)
theorem block2164n167eq : catRows 20825 (row 17 35 35 P) 167 2164 = block2164n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 2164 block2164n83 block2247n84 block2164n83eq block2247n84eq
def block1998n333 := block1998n166 + (block2164n167 <<< 3456950)
theorem block1998n333eq : catRows 20825 (row 17 35 35 P) 333 1998 = block1998n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 1998 block1998n166 block2164n167 block1998n166eq block2164n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2331n83 := eval% (catRows 20825 (row 17 35 35 P) 83 2331)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2331n83eq : catRows 20825 (row 17 35 35 P) 83 2331 = block2331n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2414n83 := eval% (catRows 20825 (row 17 35 35 P) 83 2414)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2414n83eq : catRows 20825 (row 17 35 35 P) 83 2414 = block2414n83 := by decide +kernel
def block2331n166 := block2331n83 + (block2414n83 <<< 1728475)
theorem block2331n166eq : catRows 20825 (row 17 35 35 P) 166 2331 = block2331n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 2331 block2331n83 block2414n83 block2331n83eq block2414n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2497n83 := eval% (catRows 20825 (row 17 35 35 P) 83 2497)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2497n83eq : catRows 20825 (row 17 35 35 P) 83 2497 = block2497n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2580n84 := eval% (catRows 20825 (row 17 35 35 P) 84 2580)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2580n84eq : catRows 20825 (row 17 35 35 P) 84 2580 = block2580n84 := by decide +kernel
def block2497n167 := block2497n83 + (block2580n84 <<< 1728475)
theorem block2497n167eq : catRows 20825 (row 17 35 35 P) 167 2497 = block2497n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 2497 block2497n83 block2580n84 block2497n83eq block2580n84eq
def block2331n333 := block2331n166 + (block2497n167 <<< 3456950)
theorem block2331n333eq : catRows 20825 (row 17 35 35 P) 333 2331 = block2331n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 2331 block2331n166 block2497n167 block2331n166eq block2497n167eq
def block1998n666 := block1998n333 + (block2331n333 <<< 6934725)
theorem block1998n666eq : catRows 20825 (row 17 35 35 P) 666 1998 = block1998n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 1998 block1998n333 block2331n333 block1998n333eq block2331n333eq
def block1332n1332 := block1332n666 + (block1998n666 <<< 13869450)
theorem block1332n1332eq : catRows 20825 (row 17 35 35 P) 1332 1332 = block1332n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 1332 block1332n666 block1998n666 block1332n666eq block1998n666eq
def block0n2664 := block0n1332 + (block1332n1332 <<< 27738900)
theorem block0n2664eq : catRows 20825 (row 17 35 35 P) 2664 0 = block0n2664 :=
  PivotSteps.join 20825 (row 17 35 35 P) 1332 1332 0 block0n1332 block1332n1332 block0n1332eq block1332n1332eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2664n83 := eval% (catRows 20825 (row 17 35 35 P) 83 2664)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2664n83eq : catRows 20825 (row 17 35 35 P) 83 2664 = block2664n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2747n83 := eval% (catRows 20825 (row 17 35 35 P) 83 2747)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2747n83eq : catRows 20825 (row 17 35 35 P) 83 2747 = block2747n83 := by decide +kernel
def block2664n166 := block2664n83 + (block2747n83 <<< 1728475)
theorem block2664n166eq : catRows 20825 (row 17 35 35 P) 166 2664 = block2664n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 2664 block2664n83 block2747n83 block2664n83eq block2747n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2830n83 := eval% (catRows 20825 (row 17 35 35 P) 83 2830)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2830n83eq : catRows 20825 (row 17 35 35 P) 83 2830 = block2830n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2913n84 := eval% (catRows 20825 (row 17 35 35 P) 84 2913)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2913n84eq : catRows 20825 (row 17 35 35 P) 84 2913 = block2913n84 := by decide +kernel
def block2830n167 := block2830n83 + (block2913n84 <<< 1728475)
theorem block2830n167eq : catRows 20825 (row 17 35 35 P) 167 2830 = block2830n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 2830 block2830n83 block2913n84 block2830n83eq block2913n84eq
def block2664n333 := block2664n166 + (block2830n167 <<< 3456950)
theorem block2664n333eq : catRows 20825 (row 17 35 35 P) 333 2664 = block2664n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 2664 block2664n166 block2830n167 block2664n166eq block2830n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2997n83 := eval% (catRows 20825 (row 17 35 35 P) 83 2997)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2997n83eq : catRows 20825 (row 17 35 35 P) 83 2997 = block2997n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3080n83 := eval% (catRows 20825 (row 17 35 35 P) 83 3080)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3080n83eq : catRows 20825 (row 17 35 35 P) 83 3080 = block3080n83 := by decide +kernel
def block2997n166 := block2997n83 + (block3080n83 <<< 1728475)
theorem block2997n166eq : catRows 20825 (row 17 35 35 P) 166 2997 = block2997n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 2997 block2997n83 block3080n83 block2997n83eq block3080n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3163n83 := eval% (catRows 20825 (row 17 35 35 P) 83 3163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3163n83eq : catRows 20825 (row 17 35 35 P) 83 3163 = block3163n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3246n84 := eval% (catRows 20825 (row 17 35 35 P) 84 3246)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3246n84eq : catRows 20825 (row 17 35 35 P) 84 3246 = block3246n84 := by decide +kernel
def block3163n167 := block3163n83 + (block3246n84 <<< 1728475)
theorem block3163n167eq : catRows 20825 (row 17 35 35 P) 167 3163 = block3163n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 3163 block3163n83 block3246n84 block3163n83eq block3246n84eq
def block2997n333 := block2997n166 + (block3163n167 <<< 3456950)
theorem block2997n333eq : catRows 20825 (row 17 35 35 P) 333 2997 = block2997n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 2997 block2997n166 block3163n167 block2997n166eq block3163n167eq
def block2664n666 := block2664n333 + (block2997n333 <<< 6934725)
theorem block2664n666eq : catRows 20825 (row 17 35 35 P) 666 2664 = block2664n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 2664 block2664n333 block2997n333 block2664n333eq block2997n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3330n83 := eval% (catRows 20825 (row 17 35 35 P) 83 3330)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3330n83eq : catRows 20825 (row 17 35 35 P) 83 3330 = block3330n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3413n83 := eval% (catRows 20825 (row 17 35 35 P) 83 3413)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3413n83eq : catRows 20825 (row 17 35 35 P) 83 3413 = block3413n83 := by decide +kernel
def block3330n166 := block3330n83 + (block3413n83 <<< 1728475)
theorem block3330n166eq : catRows 20825 (row 17 35 35 P) 166 3330 = block3330n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 3330 block3330n83 block3413n83 block3330n83eq block3413n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3496n83 := eval% (catRows 20825 (row 17 35 35 P) 83 3496)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3496n83eq : catRows 20825 (row 17 35 35 P) 83 3496 = block3496n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3579n84 := eval% (catRows 20825 (row 17 35 35 P) 84 3579)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3579n84eq : catRows 20825 (row 17 35 35 P) 84 3579 = block3579n84 := by decide +kernel
def block3496n167 := block3496n83 + (block3579n84 <<< 1728475)
theorem block3496n167eq : catRows 20825 (row 17 35 35 P) 167 3496 = block3496n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 3496 block3496n83 block3579n84 block3496n83eq block3579n84eq
def block3330n333 := block3330n166 + (block3496n167 <<< 3456950)
theorem block3330n333eq : catRows 20825 (row 17 35 35 P) 333 3330 = block3330n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 3330 block3330n166 block3496n167 block3330n166eq block3496n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3663n83 := eval% (catRows 20825 (row 17 35 35 P) 83 3663)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3663n83eq : catRows 20825 (row 17 35 35 P) 83 3663 = block3663n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3746n83 := eval% (catRows 20825 (row 17 35 35 P) 83 3746)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3746n83eq : catRows 20825 (row 17 35 35 P) 83 3746 = block3746n83 := by decide +kernel
def block3663n166 := block3663n83 + (block3746n83 <<< 1728475)
theorem block3663n166eq : catRows 20825 (row 17 35 35 P) 166 3663 = block3663n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 3663 block3663n83 block3746n83 block3663n83eq block3746n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3829n83 := eval% (catRows 20825 (row 17 35 35 P) 83 3829)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3829n83eq : catRows 20825 (row 17 35 35 P) 83 3829 = block3829n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3912n84 := eval% (catRows 20825 (row 17 35 35 P) 84 3912)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3912n84eq : catRows 20825 (row 17 35 35 P) 84 3912 = block3912n84 := by decide +kernel
def block3829n167 := block3829n83 + (block3912n84 <<< 1728475)
theorem block3829n167eq : catRows 20825 (row 17 35 35 P) 167 3829 = block3829n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 3829 block3829n83 block3912n84 block3829n83eq block3912n84eq
def block3663n333 := block3663n166 + (block3829n167 <<< 3456950)
theorem block3663n333eq : catRows 20825 (row 17 35 35 P) 333 3663 = block3663n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 3663 block3663n166 block3829n167 block3663n166eq block3829n167eq
def block3330n666 := block3330n333 + (block3663n333 <<< 6934725)
theorem block3330n666eq : catRows 20825 (row 17 35 35 P) 666 3330 = block3330n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 3330 block3330n333 block3663n333 block3330n333eq block3663n333eq
def block2664n1332 := block2664n666 + (block3330n666 <<< 13869450)
theorem block2664n1332eq : catRows 20825 (row 17 35 35 P) 1332 2664 = block2664n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 2664 block2664n666 block3330n666 block2664n666eq block3330n666eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3996n83 := eval% (catRows 20825 (row 17 35 35 P) 83 3996)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3996n83eq : catRows 20825 (row 17 35 35 P) 83 3996 = block3996n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4079n83 := eval% (catRows 20825 (row 17 35 35 P) 83 4079)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4079n83eq : catRows 20825 (row 17 35 35 P) 83 4079 = block4079n83 := by decide +kernel
def block3996n166 := block3996n83 + (block4079n83 <<< 1728475)
theorem block3996n166eq : catRows 20825 (row 17 35 35 P) 166 3996 = block3996n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 3996 block3996n83 block4079n83 block3996n83eq block4079n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4162n83 := eval% (catRows 20825 (row 17 35 35 P) 83 4162)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4162n83eq : catRows 20825 (row 17 35 35 P) 83 4162 = block4162n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4245n84 := eval% (catRows 20825 (row 17 35 35 P) 84 4245)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4245n84eq : catRows 20825 (row 17 35 35 P) 84 4245 = block4245n84 := by decide +kernel
def block4162n167 := block4162n83 + (block4245n84 <<< 1728475)
theorem block4162n167eq : catRows 20825 (row 17 35 35 P) 167 4162 = block4162n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 4162 block4162n83 block4245n84 block4162n83eq block4245n84eq
def block3996n333 := block3996n166 + (block4162n167 <<< 3456950)
theorem block3996n333eq : catRows 20825 (row 17 35 35 P) 333 3996 = block3996n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 3996 block3996n166 block4162n167 block3996n166eq block4162n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4329n83 := eval% (catRows 20825 (row 17 35 35 P) 83 4329)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4329n83eq : catRows 20825 (row 17 35 35 P) 83 4329 = block4329n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4412n83 := eval% (catRows 20825 (row 17 35 35 P) 83 4412)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4412n83eq : catRows 20825 (row 17 35 35 P) 83 4412 = block4412n83 := by decide +kernel
def block4329n166 := block4329n83 + (block4412n83 <<< 1728475)
theorem block4329n166eq : catRows 20825 (row 17 35 35 P) 166 4329 = block4329n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 4329 block4329n83 block4412n83 block4329n83eq block4412n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4495n83 := eval% (catRows 20825 (row 17 35 35 P) 83 4495)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4495n83eq : catRows 20825 (row 17 35 35 P) 83 4495 = block4495n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4578n84 := eval% (catRows 20825 (row 17 35 35 P) 84 4578)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4578n84eq : catRows 20825 (row 17 35 35 P) 84 4578 = block4578n84 := by decide +kernel
def block4495n167 := block4495n83 + (block4578n84 <<< 1728475)
theorem block4495n167eq : catRows 20825 (row 17 35 35 P) 167 4495 = block4495n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 4495 block4495n83 block4578n84 block4495n83eq block4578n84eq
def block4329n333 := block4329n166 + (block4495n167 <<< 3456950)
theorem block4329n333eq : catRows 20825 (row 17 35 35 P) 333 4329 = block4329n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 4329 block4329n166 block4495n167 block4329n166eq block4495n167eq
def block3996n666 := block3996n333 + (block4329n333 <<< 6934725)
theorem block3996n666eq : catRows 20825 (row 17 35 35 P) 666 3996 = block3996n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 3996 block3996n333 block4329n333 block3996n333eq block4329n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4662n83 := eval% (catRows 20825 (row 17 35 35 P) 83 4662)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4662n83eq : catRows 20825 (row 17 35 35 P) 83 4662 = block4662n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4745n83 := eval% (catRows 20825 (row 17 35 35 P) 83 4745)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4745n83eq : catRows 20825 (row 17 35 35 P) 83 4745 = block4745n83 := by decide +kernel
def block4662n166 := block4662n83 + (block4745n83 <<< 1728475)
theorem block4662n166eq : catRows 20825 (row 17 35 35 P) 166 4662 = block4662n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 4662 block4662n83 block4745n83 block4662n83eq block4745n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4828n83 := eval% (catRows 20825 (row 17 35 35 P) 83 4828)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4828n83eq : catRows 20825 (row 17 35 35 P) 83 4828 = block4828n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4911n84 := eval% (catRows 20825 (row 17 35 35 P) 84 4911)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4911n84eq : catRows 20825 (row 17 35 35 P) 84 4911 = block4911n84 := by decide +kernel
def block4828n167 := block4828n83 + (block4911n84 <<< 1728475)
theorem block4828n167eq : catRows 20825 (row 17 35 35 P) 167 4828 = block4828n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 4828 block4828n83 block4911n84 block4828n83eq block4911n84eq
def block4662n333 := block4662n166 + (block4828n167 <<< 3456950)
theorem block4662n333eq : catRows 20825 (row 17 35 35 P) 333 4662 = block4662n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 4662 block4662n166 block4828n167 block4662n166eq block4828n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4995n83 := eval% (catRows 20825 (row 17 35 35 P) 83 4995)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4995n83eq : catRows 20825 (row 17 35 35 P) 83 4995 = block4995n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5078n83 := eval% (catRows 20825 (row 17 35 35 P) 83 5078)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5078n83eq : catRows 20825 (row 17 35 35 P) 83 5078 = block5078n83 := by decide +kernel
def block4995n166 := block4995n83 + (block5078n83 <<< 1728475)
theorem block4995n166eq : catRows 20825 (row 17 35 35 P) 166 4995 = block4995n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 4995 block4995n83 block5078n83 block4995n83eq block5078n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5161n83 := eval% (catRows 20825 (row 17 35 35 P) 83 5161)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5161n83eq : catRows 20825 (row 17 35 35 P) 83 5161 = block5161n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5244n84 := eval% (catRows 20825 (row 17 35 35 P) 84 5244)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5244n84eq : catRows 20825 (row 17 35 35 P) 84 5244 = block5244n84 := by decide +kernel
def block5161n167 := block5161n83 + (block5244n84 <<< 1728475)
theorem block5161n167eq : catRows 20825 (row 17 35 35 P) 167 5161 = block5161n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 5161 block5161n83 block5244n84 block5161n83eq block5244n84eq
def block4995n333 := block4995n166 + (block5161n167 <<< 3456950)
theorem block4995n333eq : catRows 20825 (row 17 35 35 P) 333 4995 = block4995n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 4995 block4995n166 block5161n167 block4995n166eq block5161n167eq
def block4662n666 := block4662n333 + (block4995n333 <<< 6934725)
theorem block4662n666eq : catRows 20825 (row 17 35 35 P) 666 4662 = block4662n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 4662 block4662n333 block4995n333 block4662n333eq block4995n333eq
def block3996n1332 := block3996n666 + (block4662n666 <<< 13869450)
theorem block3996n1332eq : catRows 20825 (row 17 35 35 P) 1332 3996 = block3996n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 3996 block3996n666 block4662n666 block3996n666eq block4662n666eq
def block2664n2664 := block2664n1332 + (block3996n1332 <<< 27738900)
theorem block2664n2664eq : catRows 20825 (row 17 35 35 P) 2664 2664 = block2664n2664 :=
  PivotSteps.join 20825 (row 17 35 35 P) 1332 1332 2664 block2664n1332 block3996n1332 block2664n1332eq block3996n1332eq
def block0n5328 := block0n2664 + (block2664n2664 <<< 55477800)
theorem block0n5328eq : catRows 20825 (row 17 35 35 P) 5328 0 = block0n5328 :=
  PivotSteps.join 20825 (row 17 35 35 P) 2664 2664 0 block0n2664 block2664n2664 block0n2664eq block2664n2664eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5328n83 := eval% (catRows 20825 (row 17 35 35 P) 83 5328)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5328n83eq : catRows 20825 (row 17 35 35 P) 83 5328 = block5328n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5411n83 := eval% (catRows 20825 (row 17 35 35 P) 83 5411)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5411n83eq : catRows 20825 (row 17 35 35 P) 83 5411 = block5411n83 := by decide +kernel
def block5328n166 := block5328n83 + (block5411n83 <<< 1728475)
theorem block5328n166eq : catRows 20825 (row 17 35 35 P) 166 5328 = block5328n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 5328 block5328n83 block5411n83 block5328n83eq block5411n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5494n83 := eval% (catRows 20825 (row 17 35 35 P) 83 5494)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5494n83eq : catRows 20825 (row 17 35 35 P) 83 5494 = block5494n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5577n84 := eval% (catRows 20825 (row 17 35 35 P) 84 5577)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5577n84eq : catRows 20825 (row 17 35 35 P) 84 5577 = block5577n84 := by decide +kernel
def block5494n167 := block5494n83 + (block5577n84 <<< 1728475)
theorem block5494n167eq : catRows 20825 (row 17 35 35 P) 167 5494 = block5494n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 5494 block5494n83 block5577n84 block5494n83eq block5577n84eq
def block5328n333 := block5328n166 + (block5494n167 <<< 3456950)
theorem block5328n333eq : catRows 20825 (row 17 35 35 P) 333 5328 = block5328n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 5328 block5328n166 block5494n167 block5328n166eq block5494n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5661n83 := eval% (catRows 20825 (row 17 35 35 P) 83 5661)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5661n83eq : catRows 20825 (row 17 35 35 P) 83 5661 = block5661n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5744n83 := eval% (catRows 20825 (row 17 35 35 P) 83 5744)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5744n83eq : catRows 20825 (row 17 35 35 P) 83 5744 = block5744n83 := by decide +kernel
def block5661n166 := block5661n83 + (block5744n83 <<< 1728475)
theorem block5661n166eq : catRows 20825 (row 17 35 35 P) 166 5661 = block5661n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 5661 block5661n83 block5744n83 block5661n83eq block5744n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5827n83 := eval% (catRows 20825 (row 17 35 35 P) 83 5827)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5827n83eq : catRows 20825 (row 17 35 35 P) 83 5827 = block5827n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5910n84 := eval% (catRows 20825 (row 17 35 35 P) 84 5910)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5910n84eq : catRows 20825 (row 17 35 35 P) 84 5910 = block5910n84 := by decide +kernel
def block5827n167 := block5827n83 + (block5910n84 <<< 1728475)
theorem block5827n167eq : catRows 20825 (row 17 35 35 P) 167 5827 = block5827n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 5827 block5827n83 block5910n84 block5827n83eq block5910n84eq
def block5661n333 := block5661n166 + (block5827n167 <<< 3456950)
theorem block5661n333eq : catRows 20825 (row 17 35 35 P) 333 5661 = block5661n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 5661 block5661n166 block5827n167 block5661n166eq block5827n167eq
def block5328n666 := block5328n333 + (block5661n333 <<< 6934725)
theorem block5328n666eq : catRows 20825 (row 17 35 35 P) 666 5328 = block5328n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 5328 block5328n333 block5661n333 block5328n333eq block5661n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5994n83 := eval% (catRows 20825 (row 17 35 35 P) 83 5994)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5994n83eq : catRows 20825 (row 17 35 35 P) 83 5994 = block5994n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6077n83 := eval% (catRows 20825 (row 17 35 35 P) 83 6077)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6077n83eq : catRows 20825 (row 17 35 35 P) 83 6077 = block6077n83 := by decide +kernel
def block5994n166 := block5994n83 + (block6077n83 <<< 1728475)
theorem block5994n166eq : catRows 20825 (row 17 35 35 P) 166 5994 = block5994n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 5994 block5994n83 block6077n83 block5994n83eq block6077n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6160n83 := eval% (catRows 20825 (row 17 35 35 P) 83 6160)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6160n83eq : catRows 20825 (row 17 35 35 P) 83 6160 = block6160n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6243n84 := eval% (catRows 20825 (row 17 35 35 P) 84 6243)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6243n84eq : catRows 20825 (row 17 35 35 P) 84 6243 = block6243n84 := by decide +kernel
def block6160n167 := block6160n83 + (block6243n84 <<< 1728475)
theorem block6160n167eq : catRows 20825 (row 17 35 35 P) 167 6160 = block6160n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 6160 block6160n83 block6243n84 block6160n83eq block6243n84eq
def block5994n333 := block5994n166 + (block6160n167 <<< 3456950)
theorem block5994n333eq : catRows 20825 (row 17 35 35 P) 333 5994 = block5994n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 5994 block5994n166 block6160n167 block5994n166eq block6160n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6327n83 := eval% (catRows 20825 (row 17 35 35 P) 83 6327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6327n83eq : catRows 20825 (row 17 35 35 P) 83 6327 = block6327n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6410n83 := eval% (catRows 20825 (row 17 35 35 P) 83 6410)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6410n83eq : catRows 20825 (row 17 35 35 P) 83 6410 = block6410n83 := by decide +kernel
def block6327n166 := block6327n83 + (block6410n83 <<< 1728475)
theorem block6327n166eq : catRows 20825 (row 17 35 35 P) 166 6327 = block6327n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 6327 block6327n83 block6410n83 block6327n83eq block6410n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6493n83 := eval% (catRows 20825 (row 17 35 35 P) 83 6493)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6493n83eq : catRows 20825 (row 17 35 35 P) 83 6493 = block6493n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6576n84 := eval% (catRows 20825 (row 17 35 35 P) 84 6576)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6576n84eq : catRows 20825 (row 17 35 35 P) 84 6576 = block6576n84 := by decide +kernel
def block6493n167 := block6493n83 + (block6576n84 <<< 1728475)
theorem block6493n167eq : catRows 20825 (row 17 35 35 P) 167 6493 = block6493n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 6493 block6493n83 block6576n84 block6493n83eq block6576n84eq
def block6327n333 := block6327n166 + (block6493n167 <<< 3456950)
theorem block6327n333eq : catRows 20825 (row 17 35 35 P) 333 6327 = block6327n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 6327 block6327n166 block6493n167 block6327n166eq block6493n167eq
def block5994n666 := block5994n333 + (block6327n333 <<< 6934725)
theorem block5994n666eq : catRows 20825 (row 17 35 35 P) 666 5994 = block5994n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 5994 block5994n333 block6327n333 block5994n333eq block6327n333eq
def block5328n1332 := block5328n666 + (block5994n666 <<< 13869450)
theorem block5328n1332eq : catRows 20825 (row 17 35 35 P) 1332 5328 = block5328n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 5328 block5328n666 block5994n666 block5328n666eq block5994n666eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6660n83 := eval% (catRows 20825 (row 17 35 35 P) 83 6660)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6660n83eq : catRows 20825 (row 17 35 35 P) 83 6660 = block6660n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6743n83 := eval% (catRows 20825 (row 17 35 35 P) 83 6743)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6743n83eq : catRows 20825 (row 17 35 35 P) 83 6743 = block6743n83 := by decide +kernel
def block6660n166 := block6660n83 + (block6743n83 <<< 1728475)
theorem block6660n166eq : catRows 20825 (row 17 35 35 P) 166 6660 = block6660n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 6660 block6660n83 block6743n83 block6660n83eq block6743n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6826n83 := eval% (catRows 20825 (row 17 35 35 P) 83 6826)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6826n83eq : catRows 20825 (row 17 35 35 P) 83 6826 = block6826n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6909n84 := eval% (catRows 20825 (row 17 35 35 P) 84 6909)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6909n84eq : catRows 20825 (row 17 35 35 P) 84 6909 = block6909n84 := by decide +kernel
def block6826n167 := block6826n83 + (block6909n84 <<< 1728475)
theorem block6826n167eq : catRows 20825 (row 17 35 35 P) 167 6826 = block6826n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 6826 block6826n83 block6909n84 block6826n83eq block6909n84eq
def block6660n333 := block6660n166 + (block6826n167 <<< 3456950)
theorem block6660n333eq : catRows 20825 (row 17 35 35 P) 333 6660 = block6660n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 6660 block6660n166 block6826n167 block6660n166eq block6826n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6993n83 := eval% (catRows 20825 (row 17 35 35 P) 83 6993)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6993n83eq : catRows 20825 (row 17 35 35 P) 83 6993 = block6993n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7076n83 := eval% (catRows 20825 (row 17 35 35 P) 83 7076)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7076n83eq : catRows 20825 (row 17 35 35 P) 83 7076 = block7076n83 := by decide +kernel
def block6993n166 := block6993n83 + (block7076n83 <<< 1728475)
theorem block6993n166eq : catRows 20825 (row 17 35 35 P) 166 6993 = block6993n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 6993 block6993n83 block7076n83 block6993n83eq block7076n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7159n83 := eval% (catRows 20825 (row 17 35 35 P) 83 7159)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7159n83eq : catRows 20825 (row 17 35 35 P) 83 7159 = block7159n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7242n84 := eval% (catRows 20825 (row 17 35 35 P) 84 7242)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7242n84eq : catRows 20825 (row 17 35 35 P) 84 7242 = block7242n84 := by decide +kernel
def block7159n167 := block7159n83 + (block7242n84 <<< 1728475)
theorem block7159n167eq : catRows 20825 (row 17 35 35 P) 167 7159 = block7159n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 7159 block7159n83 block7242n84 block7159n83eq block7242n84eq
def block6993n333 := block6993n166 + (block7159n167 <<< 3456950)
theorem block6993n333eq : catRows 20825 (row 17 35 35 P) 333 6993 = block6993n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 6993 block6993n166 block7159n167 block6993n166eq block7159n167eq
def block6660n666 := block6660n333 + (block6993n333 <<< 6934725)
theorem block6660n666eq : catRows 20825 (row 17 35 35 P) 666 6660 = block6660n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 6660 block6660n333 block6993n333 block6660n333eq block6993n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7326n83 := eval% (catRows 20825 (row 17 35 35 P) 83 7326)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7326n83eq : catRows 20825 (row 17 35 35 P) 83 7326 = block7326n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7409n83 := eval% (catRows 20825 (row 17 35 35 P) 83 7409)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7409n83eq : catRows 20825 (row 17 35 35 P) 83 7409 = block7409n83 := by decide +kernel
def block7326n166 := block7326n83 + (block7409n83 <<< 1728475)
theorem block7326n166eq : catRows 20825 (row 17 35 35 P) 166 7326 = block7326n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 7326 block7326n83 block7409n83 block7326n83eq block7409n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7492n83 := eval% (catRows 20825 (row 17 35 35 P) 83 7492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7492n83eq : catRows 20825 (row 17 35 35 P) 83 7492 = block7492n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7575n84 := eval% (catRows 20825 (row 17 35 35 P) 84 7575)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7575n84eq : catRows 20825 (row 17 35 35 P) 84 7575 = block7575n84 := by decide +kernel
def block7492n167 := block7492n83 + (block7575n84 <<< 1728475)
theorem block7492n167eq : catRows 20825 (row 17 35 35 P) 167 7492 = block7492n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 7492 block7492n83 block7575n84 block7492n83eq block7575n84eq
def block7326n333 := block7326n166 + (block7492n167 <<< 3456950)
theorem block7326n333eq : catRows 20825 (row 17 35 35 P) 333 7326 = block7326n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 7326 block7326n166 block7492n167 block7326n166eq block7492n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7659n83 := eval% (catRows 20825 (row 17 35 35 P) 83 7659)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7659n83eq : catRows 20825 (row 17 35 35 P) 83 7659 = block7659n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7742n83 := eval% (catRows 20825 (row 17 35 35 P) 83 7742)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7742n83eq : catRows 20825 (row 17 35 35 P) 83 7742 = block7742n83 := by decide +kernel
def block7659n166 := block7659n83 + (block7742n83 <<< 1728475)
theorem block7659n166eq : catRows 20825 (row 17 35 35 P) 166 7659 = block7659n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 7659 block7659n83 block7742n83 block7659n83eq block7742n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7825n83 := eval% (catRows 20825 (row 17 35 35 P) 83 7825)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7825n83eq : catRows 20825 (row 17 35 35 P) 83 7825 = block7825n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7908n84 := eval% (catRows 20825 (row 17 35 35 P) 84 7908)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7908n84eq : catRows 20825 (row 17 35 35 P) 84 7908 = block7908n84 := by decide +kernel
def block7825n167 := block7825n83 + (block7908n84 <<< 1728475)
theorem block7825n167eq : catRows 20825 (row 17 35 35 P) 167 7825 = block7825n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 7825 block7825n83 block7908n84 block7825n83eq block7908n84eq
def block7659n333 := block7659n166 + (block7825n167 <<< 3456950)
theorem block7659n333eq : catRows 20825 (row 17 35 35 P) 333 7659 = block7659n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 7659 block7659n166 block7825n167 block7659n166eq block7825n167eq
def block7326n666 := block7326n333 + (block7659n333 <<< 6934725)
theorem block7326n666eq : catRows 20825 (row 17 35 35 P) 666 7326 = block7326n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 7326 block7326n333 block7659n333 block7326n333eq block7659n333eq
def block6660n1332 := block6660n666 + (block7326n666 <<< 13869450)
theorem block6660n1332eq : catRows 20825 (row 17 35 35 P) 1332 6660 = block6660n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 6660 block6660n666 block7326n666 block6660n666eq block7326n666eq
def block5328n2664 := block5328n1332 + (block6660n1332 <<< 27738900)
theorem block5328n2664eq : catRows 20825 (row 17 35 35 P) 2664 5328 = block5328n2664 :=
  PivotSteps.join 20825 (row 17 35 35 P) 1332 1332 5328 block5328n1332 block6660n1332 block5328n1332eq block6660n1332eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7992n83 := eval% (catRows 20825 (row 17 35 35 P) 83 7992)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7992n83eq : catRows 20825 (row 17 35 35 P) 83 7992 = block7992n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8075n83 := eval% (catRows 20825 (row 17 35 35 P) 83 8075)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8075n83eq : catRows 20825 (row 17 35 35 P) 83 8075 = block8075n83 := by decide +kernel
def block7992n166 := block7992n83 + (block8075n83 <<< 1728475)
theorem block7992n166eq : catRows 20825 (row 17 35 35 P) 166 7992 = block7992n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 7992 block7992n83 block8075n83 block7992n83eq block8075n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8158n83 := eval% (catRows 20825 (row 17 35 35 P) 83 8158)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8158n83eq : catRows 20825 (row 17 35 35 P) 83 8158 = block8158n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8241n84 := eval% (catRows 20825 (row 17 35 35 P) 84 8241)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8241n84eq : catRows 20825 (row 17 35 35 P) 84 8241 = block8241n84 := by decide +kernel
def block8158n167 := block8158n83 + (block8241n84 <<< 1728475)
theorem block8158n167eq : catRows 20825 (row 17 35 35 P) 167 8158 = block8158n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 8158 block8158n83 block8241n84 block8158n83eq block8241n84eq
def block7992n333 := block7992n166 + (block8158n167 <<< 3456950)
theorem block7992n333eq : catRows 20825 (row 17 35 35 P) 333 7992 = block7992n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 7992 block7992n166 block8158n167 block7992n166eq block8158n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8325n83 := eval% (catRows 20825 (row 17 35 35 P) 83 8325)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8325n83eq : catRows 20825 (row 17 35 35 P) 83 8325 = block8325n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8408n83 := eval% (catRows 20825 (row 17 35 35 P) 83 8408)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8408n83eq : catRows 20825 (row 17 35 35 P) 83 8408 = block8408n83 := by decide +kernel
def block8325n166 := block8325n83 + (block8408n83 <<< 1728475)
theorem block8325n166eq : catRows 20825 (row 17 35 35 P) 166 8325 = block8325n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 8325 block8325n83 block8408n83 block8325n83eq block8408n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8491n83 := eval% (catRows 20825 (row 17 35 35 P) 83 8491)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8491n83eq : catRows 20825 (row 17 35 35 P) 83 8491 = block8491n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8574n84 := eval% (catRows 20825 (row 17 35 35 P) 84 8574)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8574n84eq : catRows 20825 (row 17 35 35 P) 84 8574 = block8574n84 := by decide +kernel
def block8491n167 := block8491n83 + (block8574n84 <<< 1728475)
theorem block8491n167eq : catRows 20825 (row 17 35 35 P) 167 8491 = block8491n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 8491 block8491n83 block8574n84 block8491n83eq block8574n84eq
def block8325n333 := block8325n166 + (block8491n167 <<< 3456950)
theorem block8325n333eq : catRows 20825 (row 17 35 35 P) 333 8325 = block8325n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 8325 block8325n166 block8491n167 block8325n166eq block8491n167eq
def block7992n666 := block7992n333 + (block8325n333 <<< 6934725)
theorem block7992n666eq : catRows 20825 (row 17 35 35 P) 666 7992 = block7992n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 7992 block7992n333 block8325n333 block7992n333eq block8325n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8658n83 := eval% (catRows 20825 (row 17 35 35 P) 83 8658)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8658n83eq : catRows 20825 (row 17 35 35 P) 83 8658 = block8658n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8741n83 := eval% (catRows 20825 (row 17 35 35 P) 83 8741)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8741n83eq : catRows 20825 (row 17 35 35 P) 83 8741 = block8741n83 := by decide +kernel
def block8658n166 := block8658n83 + (block8741n83 <<< 1728475)
theorem block8658n166eq : catRows 20825 (row 17 35 35 P) 166 8658 = block8658n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 8658 block8658n83 block8741n83 block8658n83eq block8741n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8824n83 := eval% (catRows 20825 (row 17 35 35 P) 83 8824)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8824n83eq : catRows 20825 (row 17 35 35 P) 83 8824 = block8824n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8907n84 := eval% (catRows 20825 (row 17 35 35 P) 84 8907)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8907n84eq : catRows 20825 (row 17 35 35 P) 84 8907 = block8907n84 := by decide +kernel
def block8824n167 := block8824n83 + (block8907n84 <<< 1728475)
theorem block8824n167eq : catRows 20825 (row 17 35 35 P) 167 8824 = block8824n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 8824 block8824n83 block8907n84 block8824n83eq block8907n84eq
def block8658n333 := block8658n166 + (block8824n167 <<< 3456950)
theorem block8658n333eq : catRows 20825 (row 17 35 35 P) 333 8658 = block8658n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 8658 block8658n166 block8824n167 block8658n166eq block8824n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8991n83 := eval% (catRows 20825 (row 17 35 35 P) 83 8991)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8991n83eq : catRows 20825 (row 17 35 35 P) 83 8991 = block8991n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9074n83 := eval% (catRows 20825 (row 17 35 35 P) 83 9074)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9074n83eq : catRows 20825 (row 17 35 35 P) 83 9074 = block9074n83 := by decide +kernel
def block8991n166 := block8991n83 + (block9074n83 <<< 1728475)
theorem block8991n166eq : catRows 20825 (row 17 35 35 P) 166 8991 = block8991n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 8991 block8991n83 block9074n83 block8991n83eq block9074n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9157n83 := eval% (catRows 20825 (row 17 35 35 P) 83 9157)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9157n83eq : catRows 20825 (row 17 35 35 P) 83 9157 = block9157n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9240n84 := eval% (catRows 20825 (row 17 35 35 P) 84 9240)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9240n84eq : catRows 20825 (row 17 35 35 P) 84 9240 = block9240n84 := by decide +kernel
def block9157n167 := block9157n83 + (block9240n84 <<< 1728475)
theorem block9157n167eq : catRows 20825 (row 17 35 35 P) 167 9157 = block9157n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 9157 block9157n83 block9240n84 block9157n83eq block9240n84eq
def block8991n333 := block8991n166 + (block9157n167 <<< 3456950)
theorem block8991n333eq : catRows 20825 (row 17 35 35 P) 333 8991 = block8991n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 8991 block8991n166 block9157n167 block8991n166eq block9157n167eq
def block8658n666 := block8658n333 + (block8991n333 <<< 6934725)
theorem block8658n666eq : catRows 20825 (row 17 35 35 P) 666 8658 = block8658n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 8658 block8658n333 block8991n333 block8658n333eq block8991n333eq
def block7992n1332 := block7992n666 + (block8658n666 <<< 13869450)
theorem block7992n1332eq : catRows 20825 (row 17 35 35 P) 1332 7992 = block7992n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 7992 block7992n666 block8658n666 block7992n666eq block8658n666eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9324n83 := eval% (catRows 20825 (row 17 35 35 P) 83 9324)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9324n83eq : catRows 20825 (row 17 35 35 P) 83 9324 = block9324n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9407n83 := eval% (catRows 20825 (row 17 35 35 P) 83 9407)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9407n83eq : catRows 20825 (row 17 35 35 P) 83 9407 = block9407n83 := by decide +kernel
def block9324n166 := block9324n83 + (block9407n83 <<< 1728475)
theorem block9324n166eq : catRows 20825 (row 17 35 35 P) 166 9324 = block9324n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 9324 block9324n83 block9407n83 block9324n83eq block9407n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9490n83 := eval% (catRows 20825 (row 17 35 35 P) 83 9490)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9490n83eq : catRows 20825 (row 17 35 35 P) 83 9490 = block9490n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9573n84 := eval% (catRows 20825 (row 17 35 35 P) 84 9573)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9573n84eq : catRows 20825 (row 17 35 35 P) 84 9573 = block9573n84 := by decide +kernel
def block9490n167 := block9490n83 + (block9573n84 <<< 1728475)
theorem block9490n167eq : catRows 20825 (row 17 35 35 P) 167 9490 = block9490n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 9490 block9490n83 block9573n84 block9490n83eq block9573n84eq
def block9324n333 := block9324n166 + (block9490n167 <<< 3456950)
theorem block9324n333eq : catRows 20825 (row 17 35 35 P) 333 9324 = block9324n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 9324 block9324n166 block9490n167 block9324n166eq block9490n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9657n83 := eval% (catRows 20825 (row 17 35 35 P) 83 9657)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9657n83eq : catRows 20825 (row 17 35 35 P) 83 9657 = block9657n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9740n83 := eval% (catRows 20825 (row 17 35 35 P) 83 9740)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9740n83eq : catRows 20825 (row 17 35 35 P) 83 9740 = block9740n83 := by decide +kernel
def block9657n166 := block9657n83 + (block9740n83 <<< 1728475)
theorem block9657n166eq : catRows 20825 (row 17 35 35 P) 166 9657 = block9657n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 9657 block9657n83 block9740n83 block9657n83eq block9740n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9823n83 := eval% (catRows 20825 (row 17 35 35 P) 83 9823)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9823n83eq : catRows 20825 (row 17 35 35 P) 83 9823 = block9823n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9906n84 := eval% (catRows 20825 (row 17 35 35 P) 84 9906)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9906n84eq : catRows 20825 (row 17 35 35 P) 84 9906 = block9906n84 := by decide +kernel
def block9823n167 := block9823n83 + (block9906n84 <<< 1728475)
theorem block9823n167eq : catRows 20825 (row 17 35 35 P) 167 9823 = block9823n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 9823 block9823n83 block9906n84 block9823n83eq block9906n84eq
def block9657n333 := block9657n166 + (block9823n167 <<< 3456950)
theorem block9657n333eq : catRows 20825 (row 17 35 35 P) 333 9657 = block9657n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 9657 block9657n166 block9823n167 block9657n166eq block9823n167eq
def block9324n666 := block9324n333 + (block9657n333 <<< 6934725)
theorem block9324n666eq : catRows 20825 (row 17 35 35 P) 666 9324 = block9324n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 9324 block9324n333 block9657n333 block9324n333eq block9657n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9990n83 := eval% (catRows 20825 (row 17 35 35 P) 83 9990)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9990n83eq : catRows 20825 (row 17 35 35 P) 83 9990 = block9990n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10073n83 := eval% (catRows 20825 (row 17 35 35 P) 83 10073)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10073n83eq : catRows 20825 (row 17 35 35 P) 83 10073 = block10073n83 := by decide +kernel
def block9990n166 := block9990n83 + (block10073n83 <<< 1728475)
theorem block9990n166eq : catRows 20825 (row 17 35 35 P) 166 9990 = block9990n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 9990 block9990n83 block10073n83 block9990n83eq block10073n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10156n83 := eval% (catRows 20825 (row 17 35 35 P) 83 10156)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10156n83eq : catRows 20825 (row 17 35 35 P) 83 10156 = block10156n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10239n84 := eval% (catRows 20825 (row 17 35 35 P) 84 10239)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10239n84eq : catRows 20825 (row 17 35 35 P) 84 10239 = block10239n84 := by decide +kernel
def block10156n167 := block10156n83 + (block10239n84 <<< 1728475)
theorem block10156n167eq : catRows 20825 (row 17 35 35 P) 167 10156 = block10156n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 10156 block10156n83 block10239n84 block10156n83eq block10239n84eq
def block9990n333 := block9990n166 + (block10156n167 <<< 3456950)
theorem block9990n333eq : catRows 20825 (row 17 35 35 P) 333 9990 = block9990n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 9990 block9990n166 block10156n167 block9990n166eq block10156n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10323n83 := eval% (catRows 20825 (row 17 35 35 P) 83 10323)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10323n83eq : catRows 20825 (row 17 35 35 P) 83 10323 = block10323n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10406n84 := eval% (catRows 20825 (row 17 35 35 P) 84 10406)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10406n84eq : catRows 20825 (row 17 35 35 P) 84 10406 = block10406n84 := by decide +kernel
def block10323n167 := block10323n83 + (block10406n84 <<< 1728475)
theorem block10323n167eq : catRows 20825 (row 17 35 35 P) 167 10323 = block10323n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 10323 block10323n83 block10406n84 block10323n83eq block10406n84eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10490n83 := eval% (catRows 20825 (row 17 35 35 P) 83 10490)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10490n83eq : catRows 20825 (row 17 35 35 P) 83 10490 = block10490n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10573n84 := eval% (catRows 20825 (row 17 35 35 P) 84 10573)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10573n84eq : catRows 20825 (row 17 35 35 P) 84 10573 = block10573n84 := by decide +kernel
def block10490n167 := block10490n83 + (block10573n84 <<< 1728475)
theorem block10490n167eq : catRows 20825 (row 17 35 35 P) 167 10490 = block10490n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 10490 block10490n83 block10573n84 block10490n83eq block10573n84eq
def block10323n334 := block10323n167 + (block10490n167 <<< 3477775)
theorem block10323n334eq : catRows 20825 (row 17 35 35 P) 334 10323 = block10323n334 :=
  PivotSteps.join 20825 (row 17 35 35 P) 167 167 10323 block10323n167 block10490n167 block10323n167eq block10490n167eq
def block9990n667 := block9990n333 + (block10323n334 <<< 6934725)
theorem block9990n667eq : catRows 20825 (row 17 35 35 P) 667 9990 = block9990n667 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 334 9990 block9990n333 block10323n334 block9990n333eq block10323n334eq
def block9324n1333 := block9324n666 + (block9990n667 <<< 13869450)
theorem block9324n1333eq : catRows 20825 (row 17 35 35 P) 1333 9324 = block9324n1333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 667 9324 block9324n666 block9990n667 block9324n666eq block9990n667eq
def block7992n2665 := block7992n1332 + (block9324n1333 <<< 27738900)
theorem block7992n2665eq : catRows 20825 (row 17 35 35 P) 2665 7992 = block7992n2665 :=
  PivotSteps.join 20825 (row 17 35 35 P) 1332 1333 7992 block7992n1332 block9324n1333 block7992n1332eq block9324n1333eq
def block5328n5329 := block5328n2664 + (block7992n2665 <<< 55477800)
theorem block5328n5329eq : catRows 20825 (row 17 35 35 P) 5329 5328 = block5328n5329 :=
  PivotSteps.join 20825 (row 17 35 35 P) 2664 2665 5328 block5328n2664 block7992n2665 block5328n2664eq block7992n2665eq
def block0n10657 := block0n5328 + (block5328n5329 <<< 110955600)
theorem block0n10657eq : catRows 20825 (row 17 35 35 P) 10657 0 = block0n10657 :=
  PivotSteps.join 20825 (row 17 35 35 P) 5328 5329 0 block0n5328 block5328n5329 block0n5328eq block5328n5329eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10657n83 := eval% (catRows 20825 (row 17 35 35 P) 83 10657)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10657n83eq : catRows 20825 (row 17 35 35 P) 83 10657 = block10657n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10740n83 := eval% (catRows 20825 (row 17 35 35 P) 83 10740)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10740n83eq : catRows 20825 (row 17 35 35 P) 83 10740 = block10740n83 := by decide +kernel
def block10657n166 := block10657n83 + (block10740n83 <<< 1728475)
theorem block10657n166eq : catRows 20825 (row 17 35 35 P) 166 10657 = block10657n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 10657 block10657n83 block10740n83 block10657n83eq block10740n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10823n83 := eval% (catRows 20825 (row 17 35 35 P) 83 10823)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10823n83eq : catRows 20825 (row 17 35 35 P) 83 10823 = block10823n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10906n84 := eval% (catRows 20825 (row 17 35 35 P) 84 10906)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10906n84eq : catRows 20825 (row 17 35 35 P) 84 10906 = block10906n84 := by decide +kernel
def block10823n167 := block10823n83 + (block10906n84 <<< 1728475)
theorem block10823n167eq : catRows 20825 (row 17 35 35 P) 167 10823 = block10823n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 10823 block10823n83 block10906n84 block10823n83eq block10906n84eq
def block10657n333 := block10657n166 + (block10823n167 <<< 3456950)
theorem block10657n333eq : catRows 20825 (row 17 35 35 P) 333 10657 = block10657n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 10657 block10657n166 block10823n167 block10657n166eq block10823n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10990n83 := eval% (catRows 20825 (row 17 35 35 P) 83 10990)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10990n83eq : catRows 20825 (row 17 35 35 P) 83 10990 = block10990n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11073n83 := eval% (catRows 20825 (row 17 35 35 P) 83 11073)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11073n83eq : catRows 20825 (row 17 35 35 P) 83 11073 = block11073n83 := by decide +kernel
def block10990n166 := block10990n83 + (block11073n83 <<< 1728475)
theorem block10990n166eq : catRows 20825 (row 17 35 35 P) 166 10990 = block10990n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 10990 block10990n83 block11073n83 block10990n83eq block11073n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11156n83 := eval% (catRows 20825 (row 17 35 35 P) 83 11156)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11156n83eq : catRows 20825 (row 17 35 35 P) 83 11156 = block11156n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11239n84 := eval% (catRows 20825 (row 17 35 35 P) 84 11239)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11239n84eq : catRows 20825 (row 17 35 35 P) 84 11239 = block11239n84 := by decide +kernel
def block11156n167 := block11156n83 + (block11239n84 <<< 1728475)
theorem block11156n167eq : catRows 20825 (row 17 35 35 P) 167 11156 = block11156n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 11156 block11156n83 block11239n84 block11156n83eq block11239n84eq
def block10990n333 := block10990n166 + (block11156n167 <<< 3456950)
theorem block10990n333eq : catRows 20825 (row 17 35 35 P) 333 10990 = block10990n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 10990 block10990n166 block11156n167 block10990n166eq block11156n167eq
def block10657n666 := block10657n333 + (block10990n333 <<< 6934725)
theorem block10657n666eq : catRows 20825 (row 17 35 35 P) 666 10657 = block10657n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 10657 block10657n333 block10990n333 block10657n333eq block10990n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11323n83 := eval% (catRows 20825 (row 17 35 35 P) 83 11323)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11323n83eq : catRows 20825 (row 17 35 35 P) 83 11323 = block11323n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11406n83 := eval% (catRows 20825 (row 17 35 35 P) 83 11406)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11406n83eq : catRows 20825 (row 17 35 35 P) 83 11406 = block11406n83 := by decide +kernel
def block11323n166 := block11323n83 + (block11406n83 <<< 1728475)
theorem block11323n166eq : catRows 20825 (row 17 35 35 P) 166 11323 = block11323n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 11323 block11323n83 block11406n83 block11323n83eq block11406n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11489n83 := eval% (catRows 20825 (row 17 35 35 P) 83 11489)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11489n83eq : catRows 20825 (row 17 35 35 P) 83 11489 = block11489n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11572n84 := eval% (catRows 20825 (row 17 35 35 P) 84 11572)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11572n84eq : catRows 20825 (row 17 35 35 P) 84 11572 = block11572n84 := by decide +kernel
def block11489n167 := block11489n83 + (block11572n84 <<< 1728475)
theorem block11489n167eq : catRows 20825 (row 17 35 35 P) 167 11489 = block11489n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 11489 block11489n83 block11572n84 block11489n83eq block11572n84eq
def block11323n333 := block11323n166 + (block11489n167 <<< 3456950)
theorem block11323n333eq : catRows 20825 (row 17 35 35 P) 333 11323 = block11323n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 11323 block11323n166 block11489n167 block11323n166eq block11489n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11656n83 := eval% (catRows 20825 (row 17 35 35 P) 83 11656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11656n83eq : catRows 20825 (row 17 35 35 P) 83 11656 = block11656n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11739n83 := eval% (catRows 20825 (row 17 35 35 P) 83 11739)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11739n83eq : catRows 20825 (row 17 35 35 P) 83 11739 = block11739n83 := by decide +kernel
def block11656n166 := block11656n83 + (block11739n83 <<< 1728475)
theorem block11656n166eq : catRows 20825 (row 17 35 35 P) 166 11656 = block11656n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 11656 block11656n83 block11739n83 block11656n83eq block11739n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11822n83 := eval% (catRows 20825 (row 17 35 35 P) 83 11822)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11822n83eq : catRows 20825 (row 17 35 35 P) 83 11822 = block11822n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11905n84 := eval% (catRows 20825 (row 17 35 35 P) 84 11905)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11905n84eq : catRows 20825 (row 17 35 35 P) 84 11905 = block11905n84 := by decide +kernel
def block11822n167 := block11822n83 + (block11905n84 <<< 1728475)
theorem block11822n167eq : catRows 20825 (row 17 35 35 P) 167 11822 = block11822n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 11822 block11822n83 block11905n84 block11822n83eq block11905n84eq
def block11656n333 := block11656n166 + (block11822n167 <<< 3456950)
theorem block11656n333eq : catRows 20825 (row 17 35 35 P) 333 11656 = block11656n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 11656 block11656n166 block11822n167 block11656n166eq block11822n167eq
def block11323n666 := block11323n333 + (block11656n333 <<< 6934725)
theorem block11323n666eq : catRows 20825 (row 17 35 35 P) 666 11323 = block11323n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 11323 block11323n333 block11656n333 block11323n333eq block11656n333eq
def block10657n1332 := block10657n666 + (block11323n666 <<< 13869450)
theorem block10657n1332eq : catRows 20825 (row 17 35 35 P) 1332 10657 = block10657n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 10657 block10657n666 block11323n666 block10657n666eq block11323n666eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11989n83 := eval% (catRows 20825 (row 17 35 35 P) 83 11989)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11989n83eq : catRows 20825 (row 17 35 35 P) 83 11989 = block11989n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12072n83 := eval% (catRows 20825 (row 17 35 35 P) 83 12072)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12072n83eq : catRows 20825 (row 17 35 35 P) 83 12072 = block12072n83 := by decide +kernel
def block11989n166 := block11989n83 + (block12072n83 <<< 1728475)
theorem block11989n166eq : catRows 20825 (row 17 35 35 P) 166 11989 = block11989n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 11989 block11989n83 block12072n83 block11989n83eq block12072n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12155n83 := eval% (catRows 20825 (row 17 35 35 P) 83 12155)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12155n83eq : catRows 20825 (row 17 35 35 P) 83 12155 = block12155n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12238n84 := eval% (catRows 20825 (row 17 35 35 P) 84 12238)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12238n84eq : catRows 20825 (row 17 35 35 P) 84 12238 = block12238n84 := by decide +kernel
def block12155n167 := block12155n83 + (block12238n84 <<< 1728475)
theorem block12155n167eq : catRows 20825 (row 17 35 35 P) 167 12155 = block12155n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 12155 block12155n83 block12238n84 block12155n83eq block12238n84eq
def block11989n333 := block11989n166 + (block12155n167 <<< 3456950)
theorem block11989n333eq : catRows 20825 (row 17 35 35 P) 333 11989 = block11989n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 11989 block11989n166 block12155n167 block11989n166eq block12155n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12322n83 := eval% (catRows 20825 (row 17 35 35 P) 83 12322)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12322n83eq : catRows 20825 (row 17 35 35 P) 83 12322 = block12322n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12405n83 := eval% (catRows 20825 (row 17 35 35 P) 83 12405)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12405n83eq : catRows 20825 (row 17 35 35 P) 83 12405 = block12405n83 := by decide +kernel
def block12322n166 := block12322n83 + (block12405n83 <<< 1728475)
theorem block12322n166eq : catRows 20825 (row 17 35 35 P) 166 12322 = block12322n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 12322 block12322n83 block12405n83 block12322n83eq block12405n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12488n83 := eval% (catRows 20825 (row 17 35 35 P) 83 12488)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12488n83eq : catRows 20825 (row 17 35 35 P) 83 12488 = block12488n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12571n84 := eval% (catRows 20825 (row 17 35 35 P) 84 12571)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12571n84eq : catRows 20825 (row 17 35 35 P) 84 12571 = block12571n84 := by decide +kernel
def block12488n167 := block12488n83 + (block12571n84 <<< 1728475)
theorem block12488n167eq : catRows 20825 (row 17 35 35 P) 167 12488 = block12488n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 12488 block12488n83 block12571n84 block12488n83eq block12571n84eq
def block12322n333 := block12322n166 + (block12488n167 <<< 3456950)
theorem block12322n333eq : catRows 20825 (row 17 35 35 P) 333 12322 = block12322n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 12322 block12322n166 block12488n167 block12322n166eq block12488n167eq
def block11989n666 := block11989n333 + (block12322n333 <<< 6934725)
theorem block11989n666eq : catRows 20825 (row 17 35 35 P) 666 11989 = block11989n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 11989 block11989n333 block12322n333 block11989n333eq block12322n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12655n83 := eval% (catRows 20825 (row 17 35 35 P) 83 12655)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12655n83eq : catRows 20825 (row 17 35 35 P) 83 12655 = block12655n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12738n83 := eval% (catRows 20825 (row 17 35 35 P) 83 12738)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12738n83eq : catRows 20825 (row 17 35 35 P) 83 12738 = block12738n83 := by decide +kernel
def block12655n166 := block12655n83 + (block12738n83 <<< 1728475)
theorem block12655n166eq : catRows 20825 (row 17 35 35 P) 166 12655 = block12655n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 12655 block12655n83 block12738n83 block12655n83eq block12738n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12821n83 := eval% (catRows 20825 (row 17 35 35 P) 83 12821)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12821n83eq : catRows 20825 (row 17 35 35 P) 83 12821 = block12821n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12904n84 := eval% (catRows 20825 (row 17 35 35 P) 84 12904)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12904n84eq : catRows 20825 (row 17 35 35 P) 84 12904 = block12904n84 := by decide +kernel
def block12821n167 := block12821n83 + (block12904n84 <<< 1728475)
theorem block12821n167eq : catRows 20825 (row 17 35 35 P) 167 12821 = block12821n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 12821 block12821n83 block12904n84 block12821n83eq block12904n84eq
def block12655n333 := block12655n166 + (block12821n167 <<< 3456950)
theorem block12655n333eq : catRows 20825 (row 17 35 35 P) 333 12655 = block12655n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 12655 block12655n166 block12821n167 block12655n166eq block12821n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12988n83 := eval% (catRows 20825 (row 17 35 35 P) 83 12988)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12988n83eq : catRows 20825 (row 17 35 35 P) 83 12988 = block12988n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13071n83 := eval% (catRows 20825 (row 17 35 35 P) 83 13071)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13071n83eq : catRows 20825 (row 17 35 35 P) 83 13071 = block13071n83 := by decide +kernel
def block12988n166 := block12988n83 + (block13071n83 <<< 1728475)
theorem block12988n166eq : catRows 20825 (row 17 35 35 P) 166 12988 = block12988n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 12988 block12988n83 block13071n83 block12988n83eq block13071n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13154n83 := eval% (catRows 20825 (row 17 35 35 P) 83 13154)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13154n83eq : catRows 20825 (row 17 35 35 P) 83 13154 = block13154n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13237n84 := eval% (catRows 20825 (row 17 35 35 P) 84 13237)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13237n84eq : catRows 20825 (row 17 35 35 P) 84 13237 = block13237n84 := by decide +kernel
def block13154n167 := block13154n83 + (block13237n84 <<< 1728475)
theorem block13154n167eq : catRows 20825 (row 17 35 35 P) 167 13154 = block13154n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 13154 block13154n83 block13237n84 block13154n83eq block13237n84eq
def block12988n333 := block12988n166 + (block13154n167 <<< 3456950)
theorem block12988n333eq : catRows 20825 (row 17 35 35 P) 333 12988 = block12988n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 12988 block12988n166 block13154n167 block12988n166eq block13154n167eq
def block12655n666 := block12655n333 + (block12988n333 <<< 6934725)
theorem block12655n666eq : catRows 20825 (row 17 35 35 P) 666 12655 = block12655n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 12655 block12655n333 block12988n333 block12655n333eq block12988n333eq
def block11989n1332 := block11989n666 + (block12655n666 <<< 13869450)
theorem block11989n1332eq : catRows 20825 (row 17 35 35 P) 1332 11989 = block11989n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 11989 block11989n666 block12655n666 block11989n666eq block12655n666eq
def block10657n2664 := block10657n1332 + (block11989n1332 <<< 27738900)
theorem block10657n2664eq : catRows 20825 (row 17 35 35 P) 2664 10657 = block10657n2664 :=
  PivotSteps.join 20825 (row 17 35 35 P) 1332 1332 10657 block10657n1332 block11989n1332 block10657n1332eq block11989n1332eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13321n83 := eval% (catRows 20825 (row 17 35 35 P) 83 13321)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13321n83eq : catRows 20825 (row 17 35 35 P) 83 13321 = block13321n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13404n83 := eval% (catRows 20825 (row 17 35 35 P) 83 13404)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13404n83eq : catRows 20825 (row 17 35 35 P) 83 13404 = block13404n83 := by decide +kernel
def block13321n166 := block13321n83 + (block13404n83 <<< 1728475)
theorem block13321n166eq : catRows 20825 (row 17 35 35 P) 166 13321 = block13321n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 13321 block13321n83 block13404n83 block13321n83eq block13404n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13487n83 := eval% (catRows 20825 (row 17 35 35 P) 83 13487)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13487n83eq : catRows 20825 (row 17 35 35 P) 83 13487 = block13487n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13570n84 := eval% (catRows 20825 (row 17 35 35 P) 84 13570)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13570n84eq : catRows 20825 (row 17 35 35 P) 84 13570 = block13570n84 := by decide +kernel
def block13487n167 := block13487n83 + (block13570n84 <<< 1728475)
theorem block13487n167eq : catRows 20825 (row 17 35 35 P) 167 13487 = block13487n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 13487 block13487n83 block13570n84 block13487n83eq block13570n84eq
def block13321n333 := block13321n166 + (block13487n167 <<< 3456950)
theorem block13321n333eq : catRows 20825 (row 17 35 35 P) 333 13321 = block13321n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 13321 block13321n166 block13487n167 block13321n166eq block13487n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13654n83 := eval% (catRows 20825 (row 17 35 35 P) 83 13654)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13654n83eq : catRows 20825 (row 17 35 35 P) 83 13654 = block13654n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13737n83 := eval% (catRows 20825 (row 17 35 35 P) 83 13737)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13737n83eq : catRows 20825 (row 17 35 35 P) 83 13737 = block13737n83 := by decide +kernel
def block13654n166 := block13654n83 + (block13737n83 <<< 1728475)
theorem block13654n166eq : catRows 20825 (row 17 35 35 P) 166 13654 = block13654n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 13654 block13654n83 block13737n83 block13654n83eq block13737n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13820n83 := eval% (catRows 20825 (row 17 35 35 P) 83 13820)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13820n83eq : catRows 20825 (row 17 35 35 P) 83 13820 = block13820n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13903n84 := eval% (catRows 20825 (row 17 35 35 P) 84 13903)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13903n84eq : catRows 20825 (row 17 35 35 P) 84 13903 = block13903n84 := by decide +kernel
def block13820n167 := block13820n83 + (block13903n84 <<< 1728475)
theorem block13820n167eq : catRows 20825 (row 17 35 35 P) 167 13820 = block13820n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 13820 block13820n83 block13903n84 block13820n83eq block13903n84eq
def block13654n333 := block13654n166 + (block13820n167 <<< 3456950)
theorem block13654n333eq : catRows 20825 (row 17 35 35 P) 333 13654 = block13654n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 13654 block13654n166 block13820n167 block13654n166eq block13820n167eq
def block13321n666 := block13321n333 + (block13654n333 <<< 6934725)
theorem block13321n666eq : catRows 20825 (row 17 35 35 P) 666 13321 = block13321n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 13321 block13321n333 block13654n333 block13321n333eq block13654n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13987n83 := eval% (catRows 20825 (row 17 35 35 P) 83 13987)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13987n83eq : catRows 20825 (row 17 35 35 P) 83 13987 = block13987n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14070n83 := eval% (catRows 20825 (row 17 35 35 P) 83 14070)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14070n83eq : catRows 20825 (row 17 35 35 P) 83 14070 = block14070n83 := by decide +kernel
def block13987n166 := block13987n83 + (block14070n83 <<< 1728475)
theorem block13987n166eq : catRows 20825 (row 17 35 35 P) 166 13987 = block13987n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 13987 block13987n83 block14070n83 block13987n83eq block14070n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14153n83 := eval% (catRows 20825 (row 17 35 35 P) 83 14153)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14153n83eq : catRows 20825 (row 17 35 35 P) 83 14153 = block14153n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14236n84 := eval% (catRows 20825 (row 17 35 35 P) 84 14236)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14236n84eq : catRows 20825 (row 17 35 35 P) 84 14236 = block14236n84 := by decide +kernel
def block14153n167 := block14153n83 + (block14236n84 <<< 1728475)
theorem block14153n167eq : catRows 20825 (row 17 35 35 P) 167 14153 = block14153n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 14153 block14153n83 block14236n84 block14153n83eq block14236n84eq
def block13987n333 := block13987n166 + (block14153n167 <<< 3456950)
theorem block13987n333eq : catRows 20825 (row 17 35 35 P) 333 13987 = block13987n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 13987 block13987n166 block14153n167 block13987n166eq block14153n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14320n83 := eval% (catRows 20825 (row 17 35 35 P) 83 14320)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14320n83eq : catRows 20825 (row 17 35 35 P) 83 14320 = block14320n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14403n83 := eval% (catRows 20825 (row 17 35 35 P) 83 14403)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14403n83eq : catRows 20825 (row 17 35 35 P) 83 14403 = block14403n83 := by decide +kernel
def block14320n166 := block14320n83 + (block14403n83 <<< 1728475)
theorem block14320n166eq : catRows 20825 (row 17 35 35 P) 166 14320 = block14320n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 14320 block14320n83 block14403n83 block14320n83eq block14403n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14486n83 := eval% (catRows 20825 (row 17 35 35 P) 83 14486)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14486n83eq : catRows 20825 (row 17 35 35 P) 83 14486 = block14486n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14569n84 := eval% (catRows 20825 (row 17 35 35 P) 84 14569)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14569n84eq : catRows 20825 (row 17 35 35 P) 84 14569 = block14569n84 := by decide +kernel
def block14486n167 := block14486n83 + (block14569n84 <<< 1728475)
theorem block14486n167eq : catRows 20825 (row 17 35 35 P) 167 14486 = block14486n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 14486 block14486n83 block14569n84 block14486n83eq block14569n84eq
def block14320n333 := block14320n166 + (block14486n167 <<< 3456950)
theorem block14320n333eq : catRows 20825 (row 17 35 35 P) 333 14320 = block14320n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 14320 block14320n166 block14486n167 block14320n166eq block14486n167eq
def block13987n666 := block13987n333 + (block14320n333 <<< 6934725)
theorem block13987n666eq : catRows 20825 (row 17 35 35 P) 666 13987 = block13987n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 13987 block13987n333 block14320n333 block13987n333eq block14320n333eq
def block13321n1332 := block13321n666 + (block13987n666 <<< 13869450)
theorem block13321n1332eq : catRows 20825 (row 17 35 35 P) 1332 13321 = block13321n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 13321 block13321n666 block13987n666 block13321n666eq block13987n666eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14653n83 := eval% (catRows 20825 (row 17 35 35 P) 83 14653)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14653n83eq : catRows 20825 (row 17 35 35 P) 83 14653 = block14653n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14736n83 := eval% (catRows 20825 (row 17 35 35 P) 83 14736)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14736n83eq : catRows 20825 (row 17 35 35 P) 83 14736 = block14736n83 := by decide +kernel
def block14653n166 := block14653n83 + (block14736n83 <<< 1728475)
theorem block14653n166eq : catRows 20825 (row 17 35 35 P) 166 14653 = block14653n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 14653 block14653n83 block14736n83 block14653n83eq block14736n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14819n83 := eval% (catRows 20825 (row 17 35 35 P) 83 14819)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14819n83eq : catRows 20825 (row 17 35 35 P) 83 14819 = block14819n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14902n84 := eval% (catRows 20825 (row 17 35 35 P) 84 14902)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14902n84eq : catRows 20825 (row 17 35 35 P) 84 14902 = block14902n84 := by decide +kernel
def block14819n167 := block14819n83 + (block14902n84 <<< 1728475)
theorem block14819n167eq : catRows 20825 (row 17 35 35 P) 167 14819 = block14819n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 14819 block14819n83 block14902n84 block14819n83eq block14902n84eq
def block14653n333 := block14653n166 + (block14819n167 <<< 3456950)
theorem block14653n333eq : catRows 20825 (row 17 35 35 P) 333 14653 = block14653n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 14653 block14653n166 block14819n167 block14653n166eq block14819n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14986n83 := eval% (catRows 20825 (row 17 35 35 P) 83 14986)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14986n83eq : catRows 20825 (row 17 35 35 P) 83 14986 = block14986n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15069n83 := eval% (catRows 20825 (row 17 35 35 P) 83 15069)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15069n83eq : catRows 20825 (row 17 35 35 P) 83 15069 = block15069n83 := by decide +kernel
def block14986n166 := block14986n83 + (block15069n83 <<< 1728475)
theorem block14986n166eq : catRows 20825 (row 17 35 35 P) 166 14986 = block14986n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 14986 block14986n83 block15069n83 block14986n83eq block15069n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15152n83 := eval% (catRows 20825 (row 17 35 35 P) 83 15152)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15152n83eq : catRows 20825 (row 17 35 35 P) 83 15152 = block15152n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15235n84 := eval% (catRows 20825 (row 17 35 35 P) 84 15235)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15235n84eq : catRows 20825 (row 17 35 35 P) 84 15235 = block15235n84 := by decide +kernel
def block15152n167 := block15152n83 + (block15235n84 <<< 1728475)
theorem block15152n167eq : catRows 20825 (row 17 35 35 P) 167 15152 = block15152n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 15152 block15152n83 block15235n84 block15152n83eq block15235n84eq
def block14986n333 := block14986n166 + (block15152n167 <<< 3456950)
theorem block14986n333eq : catRows 20825 (row 17 35 35 P) 333 14986 = block14986n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 14986 block14986n166 block15152n167 block14986n166eq block15152n167eq
def block14653n666 := block14653n333 + (block14986n333 <<< 6934725)
theorem block14653n666eq : catRows 20825 (row 17 35 35 P) 666 14653 = block14653n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 14653 block14653n333 block14986n333 block14653n333eq block14986n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15319n83 := eval% (catRows 20825 (row 17 35 35 P) 83 15319)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15319n83eq : catRows 20825 (row 17 35 35 P) 83 15319 = block15319n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15402n83 := eval% (catRows 20825 (row 17 35 35 P) 83 15402)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15402n83eq : catRows 20825 (row 17 35 35 P) 83 15402 = block15402n83 := by decide +kernel
def block15319n166 := block15319n83 + (block15402n83 <<< 1728475)
theorem block15319n166eq : catRows 20825 (row 17 35 35 P) 166 15319 = block15319n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 15319 block15319n83 block15402n83 block15319n83eq block15402n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15485n83 := eval% (catRows 20825 (row 17 35 35 P) 83 15485)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15485n83eq : catRows 20825 (row 17 35 35 P) 83 15485 = block15485n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15568n84 := eval% (catRows 20825 (row 17 35 35 P) 84 15568)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15568n84eq : catRows 20825 (row 17 35 35 P) 84 15568 = block15568n84 := by decide +kernel
def block15485n167 := block15485n83 + (block15568n84 <<< 1728475)
theorem block15485n167eq : catRows 20825 (row 17 35 35 P) 167 15485 = block15485n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 15485 block15485n83 block15568n84 block15485n83eq block15568n84eq
def block15319n333 := block15319n166 + (block15485n167 <<< 3456950)
theorem block15319n333eq : catRows 20825 (row 17 35 35 P) 333 15319 = block15319n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 15319 block15319n166 block15485n167 block15319n166eq block15485n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15652n83 := eval% (catRows 20825 (row 17 35 35 P) 83 15652)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15652n83eq : catRows 20825 (row 17 35 35 P) 83 15652 = block15652n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15735n84 := eval% (catRows 20825 (row 17 35 35 P) 84 15735)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15735n84eq : catRows 20825 (row 17 35 35 P) 84 15735 = block15735n84 := by decide +kernel
def block15652n167 := block15652n83 + (block15735n84 <<< 1728475)
theorem block15652n167eq : catRows 20825 (row 17 35 35 P) 167 15652 = block15652n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 15652 block15652n83 block15735n84 block15652n83eq block15735n84eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15819n83 := eval% (catRows 20825 (row 17 35 35 P) 83 15819)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15819n83eq : catRows 20825 (row 17 35 35 P) 83 15819 = block15819n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15902n84 := eval% (catRows 20825 (row 17 35 35 P) 84 15902)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15902n84eq : catRows 20825 (row 17 35 35 P) 84 15902 = block15902n84 := by decide +kernel
def block15819n167 := block15819n83 + (block15902n84 <<< 1728475)
theorem block15819n167eq : catRows 20825 (row 17 35 35 P) 167 15819 = block15819n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 15819 block15819n83 block15902n84 block15819n83eq block15902n84eq
def block15652n334 := block15652n167 + (block15819n167 <<< 3477775)
theorem block15652n334eq : catRows 20825 (row 17 35 35 P) 334 15652 = block15652n334 :=
  PivotSteps.join 20825 (row 17 35 35 P) 167 167 15652 block15652n167 block15819n167 block15652n167eq block15819n167eq
def block15319n667 := block15319n333 + (block15652n334 <<< 6934725)
theorem block15319n667eq : catRows 20825 (row 17 35 35 P) 667 15319 = block15319n667 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 334 15319 block15319n333 block15652n334 block15319n333eq block15652n334eq
def block14653n1333 := block14653n666 + (block15319n667 <<< 13869450)
theorem block14653n1333eq : catRows 20825 (row 17 35 35 P) 1333 14653 = block14653n1333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 667 14653 block14653n666 block15319n667 block14653n666eq block15319n667eq
def block13321n2665 := block13321n1332 + (block14653n1333 <<< 27738900)
theorem block13321n2665eq : catRows 20825 (row 17 35 35 P) 2665 13321 = block13321n2665 :=
  PivotSteps.join 20825 (row 17 35 35 P) 1332 1333 13321 block13321n1332 block14653n1333 block13321n1332eq block14653n1333eq
def block10657n5329 := block10657n2664 + (block13321n2665 <<< 55477800)
theorem block10657n5329eq : catRows 20825 (row 17 35 35 P) 5329 10657 = block10657n5329 :=
  PivotSteps.join 20825 (row 17 35 35 P) 2664 2665 10657 block10657n2664 block13321n2665 block10657n2664eq block13321n2665eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15986n83 := eval% (catRows 20825 (row 17 35 35 P) 83 15986)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15986n83eq : catRows 20825 (row 17 35 35 P) 83 15986 = block15986n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16069n83 := eval% (catRows 20825 (row 17 35 35 P) 83 16069)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16069n83eq : catRows 20825 (row 17 35 35 P) 83 16069 = block16069n83 := by decide +kernel
def block15986n166 := block15986n83 + (block16069n83 <<< 1728475)
theorem block15986n166eq : catRows 20825 (row 17 35 35 P) 166 15986 = block15986n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 15986 block15986n83 block16069n83 block15986n83eq block16069n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16152n83 := eval% (catRows 20825 (row 17 35 35 P) 83 16152)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16152n83eq : catRows 20825 (row 17 35 35 P) 83 16152 = block16152n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16235n84 := eval% (catRows 20825 (row 17 35 35 P) 84 16235)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16235n84eq : catRows 20825 (row 17 35 35 P) 84 16235 = block16235n84 := by decide +kernel
def block16152n167 := block16152n83 + (block16235n84 <<< 1728475)
theorem block16152n167eq : catRows 20825 (row 17 35 35 P) 167 16152 = block16152n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 16152 block16152n83 block16235n84 block16152n83eq block16235n84eq
def block15986n333 := block15986n166 + (block16152n167 <<< 3456950)
theorem block15986n333eq : catRows 20825 (row 17 35 35 P) 333 15986 = block15986n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 15986 block15986n166 block16152n167 block15986n166eq block16152n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16319n83 := eval% (catRows 20825 (row 17 35 35 P) 83 16319)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16319n83eq : catRows 20825 (row 17 35 35 P) 83 16319 = block16319n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16402n83 := eval% (catRows 20825 (row 17 35 35 P) 83 16402)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16402n83eq : catRows 20825 (row 17 35 35 P) 83 16402 = block16402n83 := by decide +kernel
def block16319n166 := block16319n83 + (block16402n83 <<< 1728475)
theorem block16319n166eq : catRows 20825 (row 17 35 35 P) 166 16319 = block16319n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 16319 block16319n83 block16402n83 block16319n83eq block16402n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16485n83 := eval% (catRows 20825 (row 17 35 35 P) 83 16485)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16485n83eq : catRows 20825 (row 17 35 35 P) 83 16485 = block16485n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16568n84 := eval% (catRows 20825 (row 17 35 35 P) 84 16568)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16568n84eq : catRows 20825 (row 17 35 35 P) 84 16568 = block16568n84 := by decide +kernel
def block16485n167 := block16485n83 + (block16568n84 <<< 1728475)
theorem block16485n167eq : catRows 20825 (row 17 35 35 P) 167 16485 = block16485n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 16485 block16485n83 block16568n84 block16485n83eq block16568n84eq
def block16319n333 := block16319n166 + (block16485n167 <<< 3456950)
theorem block16319n333eq : catRows 20825 (row 17 35 35 P) 333 16319 = block16319n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 16319 block16319n166 block16485n167 block16319n166eq block16485n167eq
def block15986n666 := block15986n333 + (block16319n333 <<< 6934725)
theorem block15986n666eq : catRows 20825 (row 17 35 35 P) 666 15986 = block15986n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 15986 block15986n333 block16319n333 block15986n333eq block16319n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16652n83 := eval% (catRows 20825 (row 17 35 35 P) 83 16652)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16652n83eq : catRows 20825 (row 17 35 35 P) 83 16652 = block16652n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16735n83 := eval% (catRows 20825 (row 17 35 35 P) 83 16735)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16735n83eq : catRows 20825 (row 17 35 35 P) 83 16735 = block16735n83 := by decide +kernel
def block16652n166 := block16652n83 + (block16735n83 <<< 1728475)
theorem block16652n166eq : catRows 20825 (row 17 35 35 P) 166 16652 = block16652n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 16652 block16652n83 block16735n83 block16652n83eq block16735n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16818n83 := eval% (catRows 20825 (row 17 35 35 P) 83 16818)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16818n83eq : catRows 20825 (row 17 35 35 P) 83 16818 = block16818n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16901n84 := eval% (catRows 20825 (row 17 35 35 P) 84 16901)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16901n84eq : catRows 20825 (row 17 35 35 P) 84 16901 = block16901n84 := by decide +kernel
def block16818n167 := block16818n83 + (block16901n84 <<< 1728475)
theorem block16818n167eq : catRows 20825 (row 17 35 35 P) 167 16818 = block16818n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 16818 block16818n83 block16901n84 block16818n83eq block16901n84eq
def block16652n333 := block16652n166 + (block16818n167 <<< 3456950)
theorem block16652n333eq : catRows 20825 (row 17 35 35 P) 333 16652 = block16652n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 16652 block16652n166 block16818n167 block16652n166eq block16818n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16985n83 := eval% (catRows 20825 (row 17 35 35 P) 83 16985)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16985n83eq : catRows 20825 (row 17 35 35 P) 83 16985 = block16985n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17068n83 := eval% (catRows 20825 (row 17 35 35 P) 83 17068)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17068n83eq : catRows 20825 (row 17 35 35 P) 83 17068 = block17068n83 := by decide +kernel
def block16985n166 := block16985n83 + (block17068n83 <<< 1728475)
theorem block16985n166eq : catRows 20825 (row 17 35 35 P) 166 16985 = block16985n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 16985 block16985n83 block17068n83 block16985n83eq block17068n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17151n83 := eval% (catRows 20825 (row 17 35 35 P) 83 17151)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17151n83eq : catRows 20825 (row 17 35 35 P) 83 17151 = block17151n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17234n84 := eval% (catRows 20825 (row 17 35 35 P) 84 17234)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17234n84eq : catRows 20825 (row 17 35 35 P) 84 17234 = block17234n84 := by decide +kernel
def block17151n167 := block17151n83 + (block17234n84 <<< 1728475)
theorem block17151n167eq : catRows 20825 (row 17 35 35 P) 167 17151 = block17151n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 17151 block17151n83 block17234n84 block17151n83eq block17234n84eq
def block16985n333 := block16985n166 + (block17151n167 <<< 3456950)
theorem block16985n333eq : catRows 20825 (row 17 35 35 P) 333 16985 = block16985n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 16985 block16985n166 block17151n167 block16985n166eq block17151n167eq
def block16652n666 := block16652n333 + (block16985n333 <<< 6934725)
theorem block16652n666eq : catRows 20825 (row 17 35 35 P) 666 16652 = block16652n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 16652 block16652n333 block16985n333 block16652n333eq block16985n333eq
def block15986n1332 := block15986n666 + (block16652n666 <<< 13869450)
theorem block15986n1332eq : catRows 20825 (row 17 35 35 P) 1332 15986 = block15986n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 15986 block15986n666 block16652n666 block15986n666eq block16652n666eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17318n83 := eval% (catRows 20825 (row 17 35 35 P) 83 17318)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17318n83eq : catRows 20825 (row 17 35 35 P) 83 17318 = block17318n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17401n83 := eval% (catRows 20825 (row 17 35 35 P) 83 17401)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17401n83eq : catRows 20825 (row 17 35 35 P) 83 17401 = block17401n83 := by decide +kernel
def block17318n166 := block17318n83 + (block17401n83 <<< 1728475)
theorem block17318n166eq : catRows 20825 (row 17 35 35 P) 166 17318 = block17318n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 17318 block17318n83 block17401n83 block17318n83eq block17401n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17484n83 := eval% (catRows 20825 (row 17 35 35 P) 83 17484)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17484n83eq : catRows 20825 (row 17 35 35 P) 83 17484 = block17484n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17567n84 := eval% (catRows 20825 (row 17 35 35 P) 84 17567)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17567n84eq : catRows 20825 (row 17 35 35 P) 84 17567 = block17567n84 := by decide +kernel
def block17484n167 := block17484n83 + (block17567n84 <<< 1728475)
theorem block17484n167eq : catRows 20825 (row 17 35 35 P) 167 17484 = block17484n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 17484 block17484n83 block17567n84 block17484n83eq block17567n84eq
def block17318n333 := block17318n166 + (block17484n167 <<< 3456950)
theorem block17318n333eq : catRows 20825 (row 17 35 35 P) 333 17318 = block17318n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 17318 block17318n166 block17484n167 block17318n166eq block17484n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17651n83 := eval% (catRows 20825 (row 17 35 35 P) 83 17651)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17651n83eq : catRows 20825 (row 17 35 35 P) 83 17651 = block17651n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17734n83 := eval% (catRows 20825 (row 17 35 35 P) 83 17734)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17734n83eq : catRows 20825 (row 17 35 35 P) 83 17734 = block17734n83 := by decide +kernel
def block17651n166 := block17651n83 + (block17734n83 <<< 1728475)
theorem block17651n166eq : catRows 20825 (row 17 35 35 P) 166 17651 = block17651n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 17651 block17651n83 block17734n83 block17651n83eq block17734n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17817n83 := eval% (catRows 20825 (row 17 35 35 P) 83 17817)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17817n83eq : catRows 20825 (row 17 35 35 P) 83 17817 = block17817n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17900n84 := eval% (catRows 20825 (row 17 35 35 P) 84 17900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17900n84eq : catRows 20825 (row 17 35 35 P) 84 17900 = block17900n84 := by decide +kernel
def block17817n167 := block17817n83 + (block17900n84 <<< 1728475)
theorem block17817n167eq : catRows 20825 (row 17 35 35 P) 167 17817 = block17817n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 17817 block17817n83 block17900n84 block17817n83eq block17900n84eq
def block17651n333 := block17651n166 + (block17817n167 <<< 3456950)
theorem block17651n333eq : catRows 20825 (row 17 35 35 P) 333 17651 = block17651n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 17651 block17651n166 block17817n167 block17651n166eq block17817n167eq
def block17318n666 := block17318n333 + (block17651n333 <<< 6934725)
theorem block17318n666eq : catRows 20825 (row 17 35 35 P) 666 17318 = block17318n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 17318 block17318n333 block17651n333 block17318n333eq block17651n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17984n83 := eval% (catRows 20825 (row 17 35 35 P) 83 17984)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17984n83eq : catRows 20825 (row 17 35 35 P) 83 17984 = block17984n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18067n83 := eval% (catRows 20825 (row 17 35 35 P) 83 18067)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18067n83eq : catRows 20825 (row 17 35 35 P) 83 18067 = block18067n83 := by decide +kernel
def block17984n166 := block17984n83 + (block18067n83 <<< 1728475)
theorem block17984n166eq : catRows 20825 (row 17 35 35 P) 166 17984 = block17984n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 17984 block17984n83 block18067n83 block17984n83eq block18067n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18150n83 := eval% (catRows 20825 (row 17 35 35 P) 83 18150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18150n83eq : catRows 20825 (row 17 35 35 P) 83 18150 = block18150n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18233n84 := eval% (catRows 20825 (row 17 35 35 P) 84 18233)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18233n84eq : catRows 20825 (row 17 35 35 P) 84 18233 = block18233n84 := by decide +kernel
def block18150n167 := block18150n83 + (block18233n84 <<< 1728475)
theorem block18150n167eq : catRows 20825 (row 17 35 35 P) 167 18150 = block18150n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 18150 block18150n83 block18233n84 block18150n83eq block18233n84eq
def block17984n333 := block17984n166 + (block18150n167 <<< 3456950)
theorem block17984n333eq : catRows 20825 (row 17 35 35 P) 333 17984 = block17984n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 17984 block17984n166 block18150n167 block17984n166eq block18150n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18317n83 := eval% (catRows 20825 (row 17 35 35 P) 83 18317)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18317n83eq : catRows 20825 (row 17 35 35 P) 83 18317 = block18317n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18400n83 := eval% (catRows 20825 (row 17 35 35 P) 83 18400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18400n83eq : catRows 20825 (row 17 35 35 P) 83 18400 = block18400n83 := by decide +kernel
def block18317n166 := block18317n83 + (block18400n83 <<< 1728475)
theorem block18317n166eq : catRows 20825 (row 17 35 35 P) 166 18317 = block18317n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 18317 block18317n83 block18400n83 block18317n83eq block18400n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18483n83 := eval% (catRows 20825 (row 17 35 35 P) 83 18483)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18483n83eq : catRows 20825 (row 17 35 35 P) 83 18483 = block18483n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18566n84 := eval% (catRows 20825 (row 17 35 35 P) 84 18566)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18566n84eq : catRows 20825 (row 17 35 35 P) 84 18566 = block18566n84 := by decide +kernel
def block18483n167 := block18483n83 + (block18566n84 <<< 1728475)
theorem block18483n167eq : catRows 20825 (row 17 35 35 P) 167 18483 = block18483n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 18483 block18483n83 block18566n84 block18483n83eq block18566n84eq
def block18317n333 := block18317n166 + (block18483n167 <<< 3456950)
theorem block18317n333eq : catRows 20825 (row 17 35 35 P) 333 18317 = block18317n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 18317 block18317n166 block18483n167 block18317n166eq block18483n167eq
def block17984n666 := block17984n333 + (block18317n333 <<< 6934725)
theorem block17984n666eq : catRows 20825 (row 17 35 35 P) 666 17984 = block17984n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 17984 block17984n333 block18317n333 block17984n333eq block18317n333eq
def block17318n1332 := block17318n666 + (block17984n666 <<< 13869450)
theorem block17318n1332eq : catRows 20825 (row 17 35 35 P) 1332 17318 = block17318n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 17318 block17318n666 block17984n666 block17318n666eq block17984n666eq
def block15986n2664 := block15986n1332 + (block17318n1332 <<< 27738900)
theorem block15986n2664eq : catRows 20825 (row 17 35 35 P) 2664 15986 = block15986n2664 :=
  PivotSteps.join 20825 (row 17 35 35 P) 1332 1332 15986 block15986n1332 block17318n1332 block15986n1332eq block17318n1332eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18650n83 := eval% (catRows 20825 (row 17 35 35 P) 83 18650)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18650n83eq : catRows 20825 (row 17 35 35 P) 83 18650 = block18650n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18733n83 := eval% (catRows 20825 (row 17 35 35 P) 83 18733)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18733n83eq : catRows 20825 (row 17 35 35 P) 83 18733 = block18733n83 := by decide +kernel
def block18650n166 := block18650n83 + (block18733n83 <<< 1728475)
theorem block18650n166eq : catRows 20825 (row 17 35 35 P) 166 18650 = block18650n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 18650 block18650n83 block18733n83 block18650n83eq block18733n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18816n83 := eval% (catRows 20825 (row 17 35 35 P) 83 18816)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18816n83eq : catRows 20825 (row 17 35 35 P) 83 18816 = block18816n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18899n84 := eval% (catRows 20825 (row 17 35 35 P) 84 18899)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18899n84eq : catRows 20825 (row 17 35 35 P) 84 18899 = block18899n84 := by decide +kernel
def block18816n167 := block18816n83 + (block18899n84 <<< 1728475)
theorem block18816n167eq : catRows 20825 (row 17 35 35 P) 167 18816 = block18816n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 18816 block18816n83 block18899n84 block18816n83eq block18899n84eq
def block18650n333 := block18650n166 + (block18816n167 <<< 3456950)
theorem block18650n333eq : catRows 20825 (row 17 35 35 P) 333 18650 = block18650n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 18650 block18650n166 block18816n167 block18650n166eq block18816n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18983n83 := eval% (catRows 20825 (row 17 35 35 P) 83 18983)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18983n83eq : catRows 20825 (row 17 35 35 P) 83 18983 = block18983n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19066n83 := eval% (catRows 20825 (row 17 35 35 P) 83 19066)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19066n83eq : catRows 20825 (row 17 35 35 P) 83 19066 = block19066n83 := by decide +kernel
def block18983n166 := block18983n83 + (block19066n83 <<< 1728475)
theorem block18983n166eq : catRows 20825 (row 17 35 35 P) 166 18983 = block18983n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 18983 block18983n83 block19066n83 block18983n83eq block19066n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19149n83 := eval% (catRows 20825 (row 17 35 35 P) 83 19149)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19149n83eq : catRows 20825 (row 17 35 35 P) 83 19149 = block19149n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19232n84 := eval% (catRows 20825 (row 17 35 35 P) 84 19232)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19232n84eq : catRows 20825 (row 17 35 35 P) 84 19232 = block19232n84 := by decide +kernel
def block19149n167 := block19149n83 + (block19232n84 <<< 1728475)
theorem block19149n167eq : catRows 20825 (row 17 35 35 P) 167 19149 = block19149n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 19149 block19149n83 block19232n84 block19149n83eq block19232n84eq
def block18983n333 := block18983n166 + (block19149n167 <<< 3456950)
theorem block18983n333eq : catRows 20825 (row 17 35 35 P) 333 18983 = block18983n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 18983 block18983n166 block19149n167 block18983n166eq block19149n167eq
def block18650n666 := block18650n333 + (block18983n333 <<< 6934725)
theorem block18650n666eq : catRows 20825 (row 17 35 35 P) 666 18650 = block18650n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 18650 block18650n333 block18983n333 block18650n333eq block18983n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19316n83 := eval% (catRows 20825 (row 17 35 35 P) 83 19316)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19316n83eq : catRows 20825 (row 17 35 35 P) 83 19316 = block19316n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19399n83 := eval% (catRows 20825 (row 17 35 35 P) 83 19399)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19399n83eq : catRows 20825 (row 17 35 35 P) 83 19399 = block19399n83 := by decide +kernel
def block19316n166 := block19316n83 + (block19399n83 <<< 1728475)
theorem block19316n166eq : catRows 20825 (row 17 35 35 P) 166 19316 = block19316n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 19316 block19316n83 block19399n83 block19316n83eq block19399n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19482n83 := eval% (catRows 20825 (row 17 35 35 P) 83 19482)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19482n83eq : catRows 20825 (row 17 35 35 P) 83 19482 = block19482n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19565n84 := eval% (catRows 20825 (row 17 35 35 P) 84 19565)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19565n84eq : catRows 20825 (row 17 35 35 P) 84 19565 = block19565n84 := by decide +kernel
def block19482n167 := block19482n83 + (block19565n84 <<< 1728475)
theorem block19482n167eq : catRows 20825 (row 17 35 35 P) 167 19482 = block19482n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 19482 block19482n83 block19565n84 block19482n83eq block19565n84eq
def block19316n333 := block19316n166 + (block19482n167 <<< 3456950)
theorem block19316n333eq : catRows 20825 (row 17 35 35 P) 333 19316 = block19316n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 19316 block19316n166 block19482n167 block19316n166eq block19482n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19649n83 := eval% (catRows 20825 (row 17 35 35 P) 83 19649)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19649n83eq : catRows 20825 (row 17 35 35 P) 83 19649 = block19649n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19732n83 := eval% (catRows 20825 (row 17 35 35 P) 83 19732)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19732n83eq : catRows 20825 (row 17 35 35 P) 83 19732 = block19732n83 := by decide +kernel
def block19649n166 := block19649n83 + (block19732n83 <<< 1728475)
theorem block19649n166eq : catRows 20825 (row 17 35 35 P) 166 19649 = block19649n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 19649 block19649n83 block19732n83 block19649n83eq block19732n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19815n83 := eval% (catRows 20825 (row 17 35 35 P) 83 19815)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19815n83eq : catRows 20825 (row 17 35 35 P) 83 19815 = block19815n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19898n84 := eval% (catRows 20825 (row 17 35 35 P) 84 19898)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19898n84eq : catRows 20825 (row 17 35 35 P) 84 19898 = block19898n84 := by decide +kernel
def block19815n167 := block19815n83 + (block19898n84 <<< 1728475)
theorem block19815n167eq : catRows 20825 (row 17 35 35 P) 167 19815 = block19815n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 19815 block19815n83 block19898n84 block19815n83eq block19898n84eq
def block19649n333 := block19649n166 + (block19815n167 <<< 3456950)
theorem block19649n333eq : catRows 20825 (row 17 35 35 P) 333 19649 = block19649n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 19649 block19649n166 block19815n167 block19649n166eq block19815n167eq
def block19316n666 := block19316n333 + (block19649n333 <<< 6934725)
theorem block19316n666eq : catRows 20825 (row 17 35 35 P) 666 19316 = block19316n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 19316 block19316n333 block19649n333 block19316n333eq block19649n333eq
def block18650n1332 := block18650n666 + (block19316n666 <<< 13869450)
theorem block18650n1332eq : catRows 20825 (row 17 35 35 P) 1332 18650 = block18650n1332 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 666 18650 block18650n666 block19316n666 block18650n666eq block19316n666eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19982n83 := eval% (catRows 20825 (row 17 35 35 P) 83 19982)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19982n83eq : catRows 20825 (row 17 35 35 P) 83 19982 = block19982n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20065n83 := eval% (catRows 20825 (row 17 35 35 P) 83 20065)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20065n83eq : catRows 20825 (row 17 35 35 P) 83 20065 = block20065n83 := by decide +kernel
def block19982n166 := block19982n83 + (block20065n83 <<< 1728475)
theorem block19982n166eq : catRows 20825 (row 17 35 35 P) 166 19982 = block19982n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 19982 block19982n83 block20065n83 block19982n83eq block20065n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20148n83 := eval% (catRows 20825 (row 17 35 35 P) 83 20148)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20148n83eq : catRows 20825 (row 17 35 35 P) 83 20148 = block20148n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20231n84 := eval% (catRows 20825 (row 17 35 35 P) 84 20231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20231n84eq : catRows 20825 (row 17 35 35 P) 84 20231 = block20231n84 := by decide +kernel
def block20148n167 := block20148n83 + (block20231n84 <<< 1728475)
theorem block20148n167eq : catRows 20825 (row 17 35 35 P) 167 20148 = block20148n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 20148 block20148n83 block20231n84 block20148n83eq block20231n84eq
def block19982n333 := block19982n166 + (block20148n167 <<< 3456950)
theorem block19982n333eq : catRows 20825 (row 17 35 35 P) 333 19982 = block19982n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 19982 block19982n166 block20148n167 block19982n166eq block20148n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20315n83 := eval% (catRows 20825 (row 17 35 35 P) 83 20315)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20315n83eq : catRows 20825 (row 17 35 35 P) 83 20315 = block20315n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20398n83 := eval% (catRows 20825 (row 17 35 35 P) 83 20398)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20398n83eq : catRows 20825 (row 17 35 35 P) 83 20398 = block20398n83 := by decide +kernel
def block20315n166 := block20315n83 + (block20398n83 <<< 1728475)
theorem block20315n166eq : catRows 20825 (row 17 35 35 P) 166 20315 = block20315n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 20315 block20315n83 block20398n83 block20315n83eq block20398n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20481n83 := eval% (catRows 20825 (row 17 35 35 P) 83 20481)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20481n83eq : catRows 20825 (row 17 35 35 P) 83 20481 = block20481n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20564n84 := eval% (catRows 20825 (row 17 35 35 P) 84 20564)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20564n84eq : catRows 20825 (row 17 35 35 P) 84 20564 = block20564n84 := by decide +kernel
def block20481n167 := block20481n83 + (block20564n84 <<< 1728475)
theorem block20481n167eq : catRows 20825 (row 17 35 35 P) 167 20481 = block20481n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 20481 block20481n83 block20564n84 block20481n83eq block20564n84eq
def block20315n333 := block20315n166 + (block20481n167 <<< 3456950)
theorem block20315n333eq : catRows 20825 (row 17 35 35 P) 333 20315 = block20315n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 20315 block20315n166 block20481n167 block20315n166eq block20481n167eq
def block19982n666 := block19982n333 + (block20315n333 <<< 6934725)
theorem block19982n666eq : catRows 20825 (row 17 35 35 P) 666 19982 = block19982n666 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 333 19982 block19982n333 block20315n333 block19982n333eq block20315n333eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20648n83 := eval% (catRows 20825 (row 17 35 35 P) 83 20648)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20648n83eq : catRows 20825 (row 17 35 35 P) 83 20648 = block20648n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20731n83 := eval% (catRows 20825 (row 17 35 35 P) 83 20731)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20731n83eq : catRows 20825 (row 17 35 35 P) 83 20731 = block20731n83 := by decide +kernel
def block20648n166 := block20648n83 + (block20731n83 <<< 1728475)
theorem block20648n166eq : catRows 20825 (row 17 35 35 P) 166 20648 = block20648n166 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 83 20648 block20648n83 block20731n83 block20648n83eq block20731n83eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20814n83 := eval% (catRows 20825 (row 17 35 35 P) 83 20814)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20814n83eq : catRows 20825 (row 17 35 35 P) 83 20814 = block20814n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20897n84 := eval% (catRows 20825 (row 17 35 35 P) 84 20897)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20897n84eq : catRows 20825 (row 17 35 35 P) 84 20897 = block20897n84 := by decide +kernel
def block20814n167 := block20814n83 + (block20897n84 <<< 1728475)
theorem block20814n167eq : catRows 20825 (row 17 35 35 P) 167 20814 = block20814n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 20814 block20814n83 block20897n84 block20814n83eq block20897n84eq
def block20648n333 := block20648n166 + (block20814n167 <<< 3456950)
theorem block20648n333eq : catRows 20825 (row 17 35 35 P) 333 20648 = block20648n333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 166 167 20648 block20648n166 block20814n167 block20648n166eq block20814n167eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20981n83 := eval% (catRows 20825 (row 17 35 35 P) 83 20981)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20981n83eq : catRows 20825 (row 17 35 35 P) 83 20981 = block20981n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21064n84 := eval% (catRows 20825 (row 17 35 35 P) 84 21064)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21064n84eq : catRows 20825 (row 17 35 35 P) 84 21064 = block21064n84 := by decide +kernel
def block20981n167 := block20981n83 + (block21064n84 <<< 1728475)
theorem block20981n167eq : catRows 20825 (row 17 35 35 P) 167 20981 = block20981n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 20981 block20981n83 block21064n84 block20981n83eq block21064n84eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21148n83 := eval% (catRows 20825 (row 17 35 35 P) 83 21148)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21148n83eq : catRows 20825 (row 17 35 35 P) 83 21148 = block21148n83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21231n84 := eval% (catRows 20825 (row 17 35 35 P) 84 21231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21231n84eq : catRows 20825 (row 17 35 35 P) 84 21231 = block21231n84 := by decide +kernel
def block21148n167 := block21148n83 + (block21231n84 <<< 1728475)
theorem block21148n167eq : catRows 20825 (row 17 35 35 P) 167 21148 = block21148n167 :=
  PivotSteps.join 20825 (row 17 35 35 P) 83 84 21148 block21148n83 block21231n84 block21148n83eq block21231n84eq
def block20981n334 := block20981n167 + (block21148n167 <<< 3477775)
theorem block20981n334eq : catRows 20825 (row 17 35 35 P) 334 20981 = block20981n334 :=
  PivotSteps.join 20825 (row 17 35 35 P) 167 167 20981 block20981n167 block21148n167 block20981n167eq block21148n167eq
def block20648n667 := block20648n333 + (block20981n334 <<< 6934725)
theorem block20648n667eq : catRows 20825 (row 17 35 35 P) 667 20648 = block20648n667 :=
  PivotSteps.join 20825 (row 17 35 35 P) 333 334 20648 block20648n333 block20981n334 block20648n333eq block20981n334eq
def block19982n1333 := block19982n666 + (block20648n667 <<< 13869450)
theorem block19982n1333eq : catRows 20825 (row 17 35 35 P) 1333 19982 = block19982n1333 :=
  PivotSteps.join 20825 (row 17 35 35 P) 666 667 19982 block19982n666 block20648n667 block19982n666eq block20648n667eq
def block18650n2665 := block18650n1332 + (block19982n1333 <<< 27738900)
theorem block18650n2665eq : catRows 20825 (row 17 35 35 P) 2665 18650 = block18650n2665 :=
  PivotSteps.join 20825 (row 17 35 35 P) 1332 1333 18650 block18650n1332 block19982n1333 block18650n1332eq block19982n1333eq
def block15986n5329 := block15986n2664 + (block18650n2665 <<< 55477800)
theorem block15986n5329eq : catRows 20825 (row 17 35 35 P) 5329 15986 = block15986n5329 :=
  PivotSteps.join 20825 (row 17 35 35 P) 2664 2665 15986 block15986n2664 block18650n2665 block15986n2664eq block18650n2665eq
def block10657n10658 := block10657n5329 + (block15986n5329 <<< 110976425)
theorem block10657n10658eq : catRows 20825 (row 17 35 35 P) 10658 10657 = block10657n10658 :=
  PivotSteps.join 20825 (row 17 35 35 P) 5329 5329 10657 block10657n5329 block15986n5329 block10657n5329eq block15986n5329eq
def block0n21315 := block0n10657 + (block10657n10658 <<< 221932025)
theorem block0n21315eq : catRows 20825 (row 17 35 35 P) 21315 0 = block0n21315 :=
  PivotSteps.join 20825 (row 17 35 35 P) 10657 10658 0 block0n10657 block10657n10658 block0n10657eq block10657n10658eq
def initialWord := block0n21315
theorem initialEq : catRows 20825 (row 17 35 35 P) 21315 0 = initialWord := block0n21315eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 20825 mask 46 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 20825 mask 46 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 20825 mask 47 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 20825 mask 47 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 20825 mask 47 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 20825 mask 47 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 20825 mask 47 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 20825 mask 47 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 20825 mask 47 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 20825 mask 47 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 20825 mask 47 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 20825 mask 47 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 20825 mask 47 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 20825 mask 47 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 20825 mask 47 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 20825 mask 47 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 20825 mask 47 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 20825 mask 47 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 20825 mask 47 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 20825 mask 47 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 20825 mask 47 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 20825 mask 47 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 20825 mask 48 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 20825 mask 48 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 20825 mask 48 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 20825 mask 48 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 20825 mask 48 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 20825 mask 48 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 20825 mask 48 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 20825 mask 48 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 20825 mask 48 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 20825 mask 48 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 20825 mask 48 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 20825 mask 48 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 20825 mask 48 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 20825 mask 48 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 20825 mask 48 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 20825 mask 48 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 20825 mask 48 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 20825 mask 48 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 20825 mask 49 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 20825 mask 49 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 20825 mask 49 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 20825 mask 49 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 20825 mask 49 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 20825 mask 49 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 20825 mask 49 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 20825 mask 49 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 20825 mask 49 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 20825 mask 49 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 20825 mask 49 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 20825 mask 49 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 20825 mask 49 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 20825 mask 49 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 20825 mask 49 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 20825 mask 49 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 20825 mask 50 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 20825 mask 50 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 20825 mask 50 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 20825 mask 50 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 20825 mask 50 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 20825 mask 50 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 20825 mask 50 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 20825 mask 50 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 20825 mask 50 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 20825 mask 50 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 20825 mask 50 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 20825 mask 50 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 20825 mask 50 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 20825 mask 50 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 20825 mask 50 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 20825 mask 50 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 20825 mask 51 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 20825 mask 51 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 20825 mask 51 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 20825 mask 51 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 20825 mask 51 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 20825 mask 51 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 20825 mask 51 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 20825 mask 51 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 20825 mask 51 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 20825 mask 51 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 20825 mask 51 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 20825 mask 51 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 20825 mask 51 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 20825 mask 51 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 20825 mask 52 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 20825 mask 52 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 20825 mask 52 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 20825 mask 52 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 20825 mask 52 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 20825 mask 52 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 20825 mask 52 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 20825 mask 52 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 20825 mask 52 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 20825 mask 52 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 20825 mask 52 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 20825 mask 52 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 20825 mask 52 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 20825 mask 52 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 20825 mask 53 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 20825 mask 53 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 20825 mask 53 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 20825 mask 53 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 20825 mask 53 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 20825 mask 53 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 20825 mask 53 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 20825 mask 53 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 20825 mask 53 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 20825 mask 53 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 20825 mask 53 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 20825 mask 53 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 20825 mask 53 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 20825 mask 53 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 20825 mask 54 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 20825 mask 54 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 20825 mask 54 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 20825 mask 54 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 20825 mask 54 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 20825 mask 54 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 20825 mask 54 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 20825 mask 54 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 20825 mask 54 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 20825 mask 54 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 20825 mask 54 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 20825 mask 54 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 20825 mask 55 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 20825 mask 55 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 20825 mask 55 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 20825 mask 55 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 20825 mask 55 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 20825 mask 55 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 20825 mask 55 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 20825 mask 55 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 20825 mask 55 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 20825 mask 55 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 20825 mask 55 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 20825 mask 55 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 20825 mask 56 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 20825 mask 56 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 20825 mask 56 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 20825 mask 56 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 20825 mask 56 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 20825 mask 56 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 20825 mask 56 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 20825 mask 56 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 20825 mask 56 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 20825 mask 56 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 20825 mask 56 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 20825 mask 56 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 20825 mask 57 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 20825 mask 57 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 20825 mask 57 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 20825 mask 57 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 20825 mask 57 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 20825 mask 57 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 20825 mask 57 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 20825 mask 57 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 20825 mask 57 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 20825 mask 57 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 20825 mask 58 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 20825 mask 58 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 20825 mask 58 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 20825 mask 58 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 20825 mask 58 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 20825 mask 58 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 20825 mask 58 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 20825 mask 58 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 20825 mask 58 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 20825 mask 58 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 20825 mask 59 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 20825 mask 59 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 20825 mask 59 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 20825 mask 59 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 20825 mask 59 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 20825 mask 59 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 20825 mask 59 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 20825 mask 59 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 20825 mask 59 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 20825 mask 59 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 20825 mask 60 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 20825 mask 60 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 20825 mask 60 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 20825 mask 60 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 20825 mask 60 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 20825 mask 60 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 20825 mask 60 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 20825 mask 60 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 20825 mask 61 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 20825 mask 61 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 20825 mask 61 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 20825 mask 61 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 20825 mask 61 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 20825 mask 61 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 20825 mask 61 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 20825 mask 61 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 20825 mask 61 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 20825 mask 61 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 20825 mask 62 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 20825 mask 62 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 20825 mask 62 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 20825 mask 62 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 20825 mask 62 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 20825 mask 62 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 20825 mask 62 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 20825 mask 62 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 20825 mask 63 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 20825 mask 63 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 20825 mask 63 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 20825 mask 63 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 20825 mask 63 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 20825 mask 63 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 20825 mask 63 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 20825 mask 63 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 20825 mask 64 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 20825 mask 64 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 20825 mask 64 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 20825 mask 64 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 20825 mask 64 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 20825 mask 64 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 20825 mask 64 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 20825 mask 64 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 20825 mask 65 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 20825 mask 65 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 20825 mask 65 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 20825 mask 65 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 20825 mask 65 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 20825 mask 65 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 20825 mask 66 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 20825 mask 66 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 20825 mask 66 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 20825 mask 66 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 20825 mask 66 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 20825 mask 66 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 20825 mask 66 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 20825 mask 66 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 20825 mask 67 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 20825 mask 67 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 20825 mask 67 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 20825 mask 67 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 20825 mask 67 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 20825 mask 67 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 20825 mask 68 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 20825 mask 68 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 20825 mask 68 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 20825 mask 68 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 20825 mask 68 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 20825 mask 68 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 20825 mask 69 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 20825 mask 69 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 20825 mask 69 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 20825 mask 69 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 20825 mask 69 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 20825 mask 69 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 20825 mask 70 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 20825 mask 70 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 20825 mask 70 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 20825 mask 70 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 20825 mask 70 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 20825 mask 70 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 20825 mask 71 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 20825 mask 71 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 20825 mask 71 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 20825 mask 71 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 20825 mask 71 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 20825 mask 71 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 20825 mask 72 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 20825 mask 72 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 20825 mask 72 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 20825 mask 72 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 20825 mask 73 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 20825 mask 73 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 20825 mask 73 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 20825 mask 73 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 20825 mask 73 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 20825 mask 73 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 20825 mask 74 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 20825 mask 74 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 20825 mask 74 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 20825 mask 74 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 20825 mask 75 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 20825 mask 75 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 20825 mask 75 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 20825 mask 75 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 20825 mask 75 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 20825 mask 75 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 20825 mask 76 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 20825 mask 76 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 20825 mask 76 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 20825 mask 76 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 20825 mask 77 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 20825 mask 77 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 20825 mask 77 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 20825 mask 77 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 20825 mask 78 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 20825 mask 78 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 20825 mask 78 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 20825 mask 78 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 20825 mask 79 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 20825 mask 79 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 20825 mask 79 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 20825 mask 79 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 20825 mask 80 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 20825 mask 80 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 20825 mask 80 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 20825 mask 80 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 20825 mask 81 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 20825 mask 81 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 20825 mask 81 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 20825 mask 81 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 20825 mask 82 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 20825 mask 82 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 20825 mask 82 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 20825 mask 82 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 20825 mask 83 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 20825 mask 83 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 20825 mask 83 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 20825 mask 83 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 20825 mask 84 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 20825 mask 84 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 20825 mask 85 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 20825 mask 85 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 20825 mask 85 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 20825 mask 85 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 20825 mask 86 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 20825 mask 86 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 20825 mask 87 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 20825 mask 87 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 20825 mask 87 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 20825 mask 87 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 20825 mask 88 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 20825 mask 88 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 20825 mask 89 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 20825 mask 89 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 20825 mask 89 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 20825 mask 89 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 20825 mask 90 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 20825 mask 90 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 20825 mask 91 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 20825 mask 91 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 20825 mask 92 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 20825 mask 92 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 20825 mask 92 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 20825 mask 92 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 20825 mask 93 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 20825 mask 93 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 20825 mask 94 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 20825 mask 94 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 20825 mask 95 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 20825 mask 95 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 20825 mask 96 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 20825 mask 96 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 20825 mask 97 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 20825 mask 97 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 20825 mask 98 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 20825 mask 98 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 20825 mask 98 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 20825 mask 98 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 20825 mask 99 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 20825 mask 99 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 20825 mask 100 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 20825 mask 100 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 20825 mask 101 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 20825 mask 101 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 20825 mask 103 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 20825 mask 103 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 20825 mask 104 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 20825 mask 104 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 20825 mask 105 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 20825 mask 105 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 20825 mask 106 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 20825 mask 106 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 20825 mask 107 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 20825 mask 107 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 20825 mask 108 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 20825 mask 108 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 20825 mask 110 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 20825 mask 110 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 20825 mask 111 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 20825 mask 111 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 20825 mask 112 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 20825 mask 112 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 20825 mask 114 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 20825 mask 114 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 20825 mask 115 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 20825 mask 115 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 20825 mask 117 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 20825 mask 117 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 20825 mask 119 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 20825 mask 119 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 20825 mask 120 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 20825 mask 120 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 20825 mask 122 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 20825 mask 122 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 20825 mask 124 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 20825 mask 124 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 20825 mask 126 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 20825 mask 126 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 20825 mask 128 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 20825 mask 128 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 20825 mask 130 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 20825 mask 130 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 20825 mask 132 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 20825 mask 132 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 20825 mask 135 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 20825 mask 135 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 20825 mask 137 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 20825 mask 137 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 20825 mask 140 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 20825 mask 140 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 20825 mask 143 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 20825 mask 143 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 20825 mask 146 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 20825 mask 146 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 20825 mask 149 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 20825 mask 149 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 20825 mask 152 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 20825 mask 152 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 20825 mask 156 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 20825 mask 156 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 20825 mask 160 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 20825 mask 160 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 20825 mask 164 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 20825 mask 164 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 20825 mask 169 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 20825 mask 169 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 20825 mask 174 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 20825 mask 174 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 20825 mask 179 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 20825 mask 179 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 20825 mask 185 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 20825 mask 185 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 20825 mask 192 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 20825 mask 192 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 20825 mask 199 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 20825 mask 199 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 20825 mask 207 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 20825 mask 207 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 20825 mask 217 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 20825 mask 217 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 20825 mask 227 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 20825 mask 227 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 20825 mask 240 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 20825 mask 240 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 20825 mask 255 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 20825 mask 255 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 20825 mask 272 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 20825 mask 272 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 20825 mask 294 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 20825 mask 294 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 20825 mask 322 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 20825 mask 322 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 20825 mask 360 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 20825 mask 360 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 20825 mask 413 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 20825 mask 413 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 20825 mask 499 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 20825 mask 499 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 20825 mask 664 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 20825 mask 664 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 20825 mask 839 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 20825 mask 839 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 20825 mask 1 z231 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 17 35 35 245 P 21314 ops=true :=
  PivotSteps.verify_of_pass 17 35 35 245 P 21314 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 20825 mask 46 21268 z0 z1 step0 (PivotSteps.append 20825 mask 47 21221 z1 z2 step1 (PivotSteps.append 20825 mask 47 21174 z2 z3 step2 (PivotSteps.append 20825 mask 47 21127 z3 z4 step3 (PivotSteps.append 20825 mask 47 21080 z4 z5 step4 (PivotSteps.append 20825 mask 47 21033 z5 z6 step5 (PivotSteps.append 20825 mask 47 20986 z6 z7 step6 (PivotSteps.append 20825 mask 47 20939 z7 z8 step7 (PivotSteps.append 20825 mask 47 20892 z8 z9 step8 (PivotSteps.append 20825 mask 47 20845 z9 z10 step9 (PivotSteps.append 20825 mask 47 20798 z10 z11 step10 (PivotSteps.append 20825 mask 48 20750 z11 z12 step11 (PivotSteps.append 20825 mask 48 20702 z12 z13 step12 (PivotSteps.append 20825 mask 48 20654 z13 z14 step13 (PivotSteps.append 20825 mask 48 20606 z14 z15 step14 (PivotSteps.append 20825 mask 48 20558 z15 z16 step15 (PivotSteps.append 20825 mask 48 20510 z16 z17 step16 (PivotSteps.append 20825 mask 48 20462 z17 z18 step17 (PivotSteps.append 20825 mask 48 20414 z18 z19 step18 (PivotSteps.append 20825 mask 48 20366 z19 z20 step19 (PivotSteps.append 20825 mask 49 20317 z20 z21 step20 (PivotSteps.append 20825 mask 49 20268 z21 z22 step21 (PivotSteps.append 20825 mask 49 20219 z22 z23 step22 (PivotSteps.append 20825 mask 49 20170 z23 z24 step23 (PivotSteps.append 20825 mask 49 20121 z24 z25 step24 (PivotSteps.append 20825 mask 49 20072 z25 z26 step25 (PivotSteps.append 20825 mask 49 20023 z26 z27 step26 (PivotSteps.append 20825 mask 49 19974 z27 z28 step27 (PivotSteps.append 20825 mask 50 19924 z28 z29 step28 (PivotSteps.append 20825 mask 50 19874 z29 z30 step29 (PivotSteps.append 20825 mask 50 19824 z30 z31 step30 (PivotSteps.append 20825 mask 50 19774 z31 z32 step31 (PivotSteps.append 20825 mask 50 19724 z32 z33 step32 (PivotSteps.append 20825 mask 50 19674 z33 z34 step33 (PivotSteps.append 20825 mask 50 19624 z34 z35 step34 (PivotSteps.append 20825 mask 50 19574 z35 z36 step35 (PivotSteps.append 20825 mask 51 19523 z36 z37 step36 (PivotSteps.append 20825 mask 51 19472 z37 z38 step37 (PivotSteps.append 20825 mask 51 19421 z38 z39 step38 (PivotSteps.append 20825 mask 51 19370 z39 z40 step39 (PivotSteps.append 20825 mask 51 19319 z40 z41 step40 (PivotSteps.append 20825 mask 51 19268 z41 z42 step41 (PivotSteps.append 20825 mask 51 19217 z42 z43 step42 (PivotSteps.append 20825 mask 52 19165 z43 z44 step43 (PivotSteps.append 20825 mask 52 19113 z44 z45 step44 (PivotSteps.append 20825 mask 52 19061 z45 z46 step45 (PivotSteps.append 20825 mask 52 19009 z46 z47 step46 (PivotSteps.append 20825 mask 52 18957 z47 z48 step47 (PivotSteps.append 20825 mask 52 18905 z48 z49 step48 (PivotSteps.append 20825 mask 52 18853 z49 z50 step49 (PivotSteps.append 20825 mask 53 18800 z50 z51 step50 (PivotSteps.append 20825 mask 53 18747 z51 z52 step51 (PivotSteps.append 20825 mask 53 18694 z52 z53 step52 (PivotSteps.append 20825 mask 53 18641 z53 z54 step53 (PivotSteps.append 20825 mask 53 18588 z54 z55 step54 (PivotSteps.append 20825 mask 53 18535 z55 z56 step55 (PivotSteps.append 20825 mask 53 18482 z56 z57 step56 (PivotSteps.append 20825 mask 54 18428 z57 z58 step57 (PivotSteps.append 20825 mask 54 18374 z58 z59 step58 (PivotSteps.append 20825 mask 54 18320 z59 z60 step59 (PivotSteps.append 20825 mask 54 18266 z60 z61 step60 (PivotSteps.append 20825 mask 54 18212 z61 z62 step61 (PivotSteps.append 20825 mask 54 18158 z62 z63 step62 (PivotSteps.append 20825 mask 55 18103 z63 z64 step63 (PivotSteps.append 20825 mask 55 18048 z64 z65 step64 (PivotSteps.append 20825 mask 55 17993 z65 z66 step65 (PivotSteps.append 20825 mask 55 17938 z66 z67 step66 (PivotSteps.append 20825 mask 55 17883 z67 z68 step67 (PivotSteps.append 20825 mask 55 17828 z68 z69 step68 (PivotSteps.append 20825 mask 56 17772 z69 z70 step69 (PivotSteps.append 20825 mask 56 17716 z70 z71 step70 (PivotSteps.append 20825 mask 56 17660 z71 z72 step71 (PivotSteps.append 20825 mask 56 17604 z72 z73 step72 (PivotSteps.append 20825 mask 56 17548 z73 z74 step73 (PivotSteps.append 20825 mask 56 17492 z74 z75 step74 (PivotSteps.append 20825 mask 57 17435 z75 z76 step75 (PivotSteps.append 20825 mask 57 17378 z76 z77 step76 (PivotSteps.append 20825 mask 57 17321 z77 z78 step77 (PivotSteps.append 20825 mask 57 17264 z78 z79 step78 (PivotSteps.append 20825 mask 57 17207 z79 z80 step79 (PivotSteps.append 20825 mask 58 17149 z80 z81 step80 (PivotSteps.append 20825 mask 58 17091 z81 z82 step81 (PivotSteps.append 20825 mask 58 17033 z82 z83 step82 (PivotSteps.append 20825 mask 58 16975 z83 z84 step83 (PivotSteps.append 20825 mask 58 16917 z84 z85 step84 (PivotSteps.append 20825 mask 59 16858 z85 z86 step85 (PivotSteps.append 20825 mask 59 16799 z86 z87 step86 (PivotSteps.append 20825 mask 59 16740 z87 z88 step87 (PivotSteps.append 20825 mask 59 16681 z88 z89 step88 (PivotSteps.append 20825 mask 59 16622 z89 z90 step89 (PivotSteps.append 20825 mask 60 16562 z90 z91 step90 (PivotSteps.append 20825 mask 60 16502 z91 z92 step91 (PivotSteps.append 20825 mask 60 16442 z92 z93 step92 (PivotSteps.append 20825 mask 60 16382 z93 z94 step93 (PivotSteps.append 20825 mask 61 16321 z94 z95 step94 (PivotSteps.append 20825 mask 61 16260 z95 z96 step95 (PivotSteps.append 20825 mask 61 16199 z96 z97 step96 (PivotSteps.append 20825 mask 61 16138 z97 z98 step97 (PivotSteps.append 20825 mask 61 16077 z98 z99 step98 (PivotSteps.append 20825 mask 62 16015 z99 z100 step99 (PivotSteps.append 20825 mask 62 15953 z100 z101 step100 (PivotSteps.append 20825 mask 62 15891 z101 z102 step101 (PivotSteps.append 20825 mask 62 15829 z102 z103 step102 (PivotSteps.append 20825 mask 63 15766 z103 z104 step103 (PivotSteps.append 20825 mask 63 15703 z104 z105 step104 (PivotSteps.append 20825 mask 63 15640 z105 z106 step105 (PivotSteps.append 20825 mask 63 15577 z106 z107 step106 (PivotSteps.append 20825 mask 64 15513 z107 z108 step107 (PivotSteps.append 20825 mask 64 15449 z108 z109 step108 (PivotSteps.append 20825 mask 64 15385 z109 z110 step109 (PivotSteps.append 20825 mask 64 15321 z110 z111 step110 (PivotSteps.append 20825 mask 65 15256 z111 z112 step111 (PivotSteps.append 20825 mask 65 15191 z112 z113 step112 (PivotSteps.append 20825 mask 65 15126 z113 z114 step113 (PivotSteps.append 20825 mask 66 15060 z114 z115 step114 (PivotSteps.append 20825 mask 66 14994 z115 z116 step115 (PivotSteps.append 20825 mask 66 14928 z116 z117 step116 (PivotSteps.append 20825 mask 66 14862 z117 z118 step117 (PivotSteps.append 20825 mask 67 14795 z118 z119 step118 (PivotSteps.append 20825 mask 67 14728 z119 z120 step119 (PivotSteps.append 20825 mask 67 14661 z120 z121 step120 (PivotSteps.append 20825 mask 68 14593 z121 z122 step121 (PivotSteps.append 20825 mask 68 14525 z122 z123 step122 (PivotSteps.append 20825 mask 68 14457 z123 z124 step123 (PivotSteps.append 20825 mask 69 14388 z124 z125 step124 (PivotSteps.append 20825 mask 69 14319 z125 z126 step125 (PivotSteps.append 20825 mask 69 14250 z126 z127 step126 (PivotSteps.append 20825 mask 70 14180 z127 z128 step127 (PivotSteps.append 20825 mask 70 14110 z128 z129 step128 (PivotSteps.append 20825 mask 70 14040 z129 z130 step129 (PivotSteps.append 20825 mask 71 13969 z130 z131 step130 (PivotSteps.append 20825 mask 71 13898 z131 z132 step131 (PivotSteps.append 20825 mask 71 13827 z132 z133 step132 (PivotSteps.append 20825 mask 72 13755 z133 z134 step133 (PivotSteps.append 20825 mask 72 13683 z134 z135 step134 (PivotSteps.append 20825 mask 73 13610 z135 z136 step135 (PivotSteps.append 20825 mask 73 13537 z136 z137 step136 (PivotSteps.append 20825 mask 73 13464 z137 z138 step137 (PivotSteps.append 20825 mask 74 13390 z138 z139 step138 (PivotSteps.append 20825 mask 74 13316 z139 z140 step139 (PivotSteps.append 20825 mask 75 13241 z140 z141 step140 (PivotSteps.append 20825 mask 75 13166 z141 z142 step141 (PivotSteps.append 20825 mask 75 13091 z142 z143 step142 (PivotSteps.append 20825 mask 76 13015 z143 z144 step143 (PivotSteps.append 20825 mask 76 12939 z144 z145 step144 (PivotSteps.append 20825 mask 77 12862 z145 z146 step145 (PivotSteps.append 20825 mask 77 12785 z146 z147 step146 (PivotSteps.append 20825 mask 78 12707 z147 z148 step147 (PivotSteps.append 20825 mask 78 12629 z148 z149 step148 (PivotSteps.append 20825 mask 79 12550 z149 z150 step149 (PivotSteps.append 20825 mask 79 12471 z150 z151 step150 (PivotSteps.append 20825 mask 80 12391 z151 z152 step151 (PivotSteps.append 20825 mask 80 12311 z152 z153 step152 (PivotSteps.append 20825 mask 81 12230 z153 z154 step153 (PivotSteps.append 20825 mask 81 12149 z154 z155 step154 (PivotSteps.append 20825 mask 82 12067 z155 z156 step155 (PivotSteps.append 20825 mask 82 11985 z156 z157 step156 (PivotSteps.append 20825 mask 83 11902 z157 z158 step157 (PivotSteps.append 20825 mask 83 11819 z158 z159 step158 (PivotSteps.append 20825 mask 84 11735 z159 z160 step159 (PivotSteps.append 20825 mask 85 11650 z160 z161 step160 (PivotSteps.append 20825 mask 85 11565 z161 z162 step161 (PivotSteps.append 20825 mask 86 11479 z162 z163 step162 (PivotSteps.append 20825 mask 87 11392 z163 z164 step163 (PivotSteps.append 20825 mask 87 11305 z164 z165 step164 (PivotSteps.append 20825 mask 88 11217 z165 z166 step165 (PivotSteps.append 20825 mask 89 11128 z166 z167 step166 (PivotSteps.append 20825 mask 89 11039 z167 z168 step167 (PivotSteps.append 20825 mask 90 10949 z168 z169 step168 (PivotSteps.append 20825 mask 91 10858 z169 z170 step169 (PivotSteps.append 20825 mask 92 10766 z170 z171 step170 (PivotSteps.append 20825 mask 92 10674 z171 z172 step171 (PivotSteps.append 20825 mask 93 10581 z172 z173 step172 (PivotSteps.append 20825 mask 94 10487 z173 z174 step173 (PivotSteps.append 20825 mask 95 10392 z174 z175 step174 (PivotSteps.append 20825 mask 96 10296 z175 z176 step175 (PivotSteps.append 20825 mask 97 10199 z176 z177 step176 (PivotSteps.append 20825 mask 98 10101 z177 z178 step177 (PivotSteps.append 20825 mask 98 10003 z178 z179 step178 (PivotSteps.append 20825 mask 99 9904 z179 z180 step179 (PivotSteps.append 20825 mask 100 9804 z180 z181 step180 (PivotSteps.append 20825 mask 101 9703 z181 z182 step181 (PivotSteps.append 20825 mask 103 9600 z182 z183 step182 (PivotSteps.append 20825 mask 104 9496 z183 z184 step183 (PivotSteps.append 20825 mask 105 9391 z184 z185 step184 (PivotSteps.append 20825 mask 106 9285 z185 z186 step185 (PivotSteps.append 20825 mask 107 9178 z186 z187 step186 (PivotSteps.append 20825 mask 108 9070 z187 z188 step187 (PivotSteps.append 20825 mask 110 8960 z188 z189 step188 (PivotSteps.append 20825 mask 111 8849 z189 z190 step189 (PivotSteps.append 20825 mask 112 8737 z190 z191 step190 (PivotSteps.append 20825 mask 114 8623 z191 z192 step191 (PivotSteps.append 20825 mask 115 8508 z192 z193 step192 (PivotSteps.append 20825 mask 117 8391 z193 z194 step193 (PivotSteps.append 20825 mask 119 8272 z194 z195 step194 (PivotSteps.append 20825 mask 120 8152 z195 z196 step195 (PivotSteps.append 20825 mask 122 8030 z196 z197 step196 (PivotSteps.append 20825 mask 124 7906 z197 z198 step197 (PivotSteps.append 20825 mask 126 7780 z198 z199 step198 (PivotSteps.append 20825 mask 128 7652 z199 z200 step199 (PivotSteps.append 20825 mask 130 7522 z200 z201 step200 (PivotSteps.append 20825 mask 132 7390 z201 z202 step201 (PivotSteps.append 20825 mask 135 7255 z202 z203 step202 (PivotSteps.append 20825 mask 137 7118 z203 z204 step203 (PivotSteps.append 20825 mask 140 6978 z204 z205 step204 (PivotSteps.append 20825 mask 143 6835 z205 z206 step205 (PivotSteps.append 20825 mask 146 6689 z206 z207 step206 (PivotSteps.append 20825 mask 149 6540 z207 z208 step207 (PivotSteps.append 20825 mask 152 6388 z208 z209 step208 (PivotSteps.append 20825 mask 156 6232 z209 z210 step209 (PivotSteps.append 20825 mask 160 6072 z210 z211 step210 (PivotSteps.append 20825 mask 164 5908 z211 z212 step211 (PivotSteps.append 20825 mask 169 5739 z212 z213 step212 (PivotSteps.append 20825 mask 174 5565 z213 z214 step213 (PivotSteps.append 20825 mask 179 5386 z214 z215 step214 (PivotSteps.append 20825 mask 185 5201 z215 z216 step215 (PivotSteps.append 20825 mask 192 5009 z216 z217 step216 (PivotSteps.append 20825 mask 199 4810 z217 z218 step217 (PivotSteps.append 20825 mask 207 4603 z218 z219 step218 (PivotSteps.append 20825 mask 217 4386 z219 z220 step219 (PivotSteps.append 20825 mask 227 4159 z220 z221 step220 (PivotSteps.append 20825 mask 240 3919 z221 z222 step221 (PivotSteps.append 20825 mask 255 3664 z222 z223 step222 (PivotSteps.append 20825 mask 272 3392 z223 z224 step223 (PivotSteps.append 20825 mask 294 3098 z224 z225 step224 (PivotSteps.append 20825 mask 322 2776 z225 z226 step225 (PivotSteps.append 20825 mask 360 2416 z226 z227 step226 (PivotSteps.append 20825 mask 413 2003 z227 z228 step227 (PivotSteps.append 20825 mask 499 1504 z228 z229 step228 (PivotSteps.append 20825 mask 664 840 z229 z230 step229 (PivotSteps.append 20825 mask 839 1 z230 z231 step230 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex20825

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness20825 : BoundedSquare 17 35 :=
  LiftTwo.bounded 17 35 Ex20825.P 21314 Ex20825.ops (by decide) (by decide) Ex20825.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness20825
