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
namespace Friedland.Binary.Ex23120
def P : Array Point := #[(885441,7885141867,9888913283),(403959,300666186,6744243849),(794773,8899050640,1428874699),(933489,5588016768,15004511294),(441002,1872900586,14010215651),(42451,8852109888,7838402672),(271494,2006313351,7612744291),(1012364,2561883247,14534855348),(536111,15888471809,1647890593),(509533,1680518473,9293430590),(424605,5412231110,4018046445),(962839,12474297144,5321257027),(821873,14904464899,16017868614),(870164,16760269033,1434624958),(318047,2447137264,4045266936),(1014812,11586520702,6362265692),(499749,13758561299,4900149150),(375442,3295736040,16707257353),(611721,11977153203,11175361904),(934974,13564402782,8940488269),(952226,4990554746,3000878210),(229054,6569041772,16365064477),(529203,9093359925,5810110790),(146040,8252429161,8741030639),(295529,2858755244,6297620164),(146535,4351677005,1970884635),(792519,7221045515,4730822767),(99438,12455826287,3342121734),(648407,12347192140,86878932),(838235,8235647583,11159614626),(262675,7082115396,9159885143),(1035217,14554107613,1391188678),(953939,7119407373,11596753983),(558434,9248837411,7082367834),(1030526,2967061163,5132372609),(739427,10556832922,16249652151),(849575,4634586629,7634136826),(631141,3174050075,13361630047),(945990,6632801739,8848323374),(154101,579123109,7304955220),(325214,16158382744,11228465471),(103561,6364398876,8306103924),(765285,6915479987,2793756760),(77325,7187213133,12753842762),(942501,15420125230,11654895795),(891787,12420802941,14157871742),(717210,12256867637,3646992262),(346237,9158348949,17001495203),(495078,5627685254,14549827450),(587008,7509689670,14146778438),(105593,12150044892,16088020203),(370978,346703133,12702567072),(455263,2553688458,17108564449),(331557,7295357104,9111998186),(640562,687537413,16580429966),(671533,9548132423,4277105100),(957362,6219693882,13048902680),(214411,15935831800,5978707831),(1013561,11483777028,14480832893),(579364,8051077896,5113062180),(500182,4430454105,14416288836),(464198,12333806872,2714476931),(907344,6732242438,4108125654),(546679,11906446978,16758651104),(273146,3045157749,4466682992),(65305,5006535880,13981777811),(844133,4569356908,12999388541),(963081,3012989016,10823588943),(575353,10507056439,11034873729),(960490,8095779328,3761864296),(14724,12489936084,986361731),(97803,15478965009,16219268147),(754666,12885198925,16684599530),(880900,4462085264,15579683566),(418197,5694885720,10747781386),(744755,7893019640,6544291204),(864913,13099036045,6472974087),(823183,16418457056,4060829534),(700610,17068959728,4920702895),(655639,1783001627,12420367274),(1199,15240958008,14697620829),(641621,12726150310,13245816815),(517554,4202933669,4744927915),(868288,12186748062,270251515),(909748,13445488515,14668006723),(349318,4358229106,9260623657),(255760,12668210189,4099777543),(765753,6088052051,7693758949),(341002,14572022,10441436193),(737823,8651315322,1791085174),(912756,3241642982,15017889043),(66044,17095020572,16596001330),(200349,11492309836,9983647742),(961565,2628786114,1084848320),(595079,818019179,1513988968),(232474,11202819342,4816281834),(250207,13737523228,2971151652),(842369,5593834320,5778642722),(1014540,15842158667,764107586),(149417,782633882,16450884596),(842195,14927611848,13874864076),(569367,8258233109,1571109689),(469731,2695689418,15447232271),(95647,4388793015,615430778),(84354,8220056769,13881776),(1041469,16320122194,11420397446),(335602,13382170595,16029253782),(917596,1101610897,3869352972),(532615,11396983426,3212535983),(1046450,12100096337,5554522103),(978148,7064966388,2961235972),(513055,13379292737,12596228700),(114356,4958282634,13885041302),(316090,3656046887,609401914),(578046,181666838,1950121630),(305231,9473562878,6342352041),(740884,9705206094,15923507417),(130874,14236584925,1109041503),(574034,14460698731,13004887115),(348915,15322157487,5188836447),(854031,3648307527,5733837886),(967049,12225022769,8422031892),(566529,12718269647,14157701018),(213073,11199541666,16657645429),(1010658,10713734388,10965929914),(838261,15651476938,1404386195),(632486,10559883030,15431900785),(573813,6165170522,347072071),(616162,12332615187,10880130883),(301631,765742498,1321829888),(466605,10203033775,14502339031),(96084,1249987924,13515947906),(625253,594668077,13422786388),(836696,5460507316,5251960855),(403599,14334500888,2183271238),(332448,10167052910,13901336788),(603614,4697438007,5085002577),(253868,11937504764,5894679085),(304433,153182032,2848403068),(192801,1158018295,3697857790),(198592,13526638879,2582169641),(861371,6800871032,1691363162),(195801,5845049399,3015795140),(34575,12838958744,4861990068),(642540,4851770893,9875790512),(1028968,4788443645,10379859300),(688558,3137566956,3978842254),(272689,4010443246,6833621631),(499679,1322333524,9869955583),(72442,12270878683,1522841288),(94188,3129574110,5360370464),(711694,5594927880,7012732402),(794406,7883669056,15620987201),(136551,5580131042,2272928052),(919361,466654281,5911729367),(156815,15293648326,4331163610),(968236,6361586563,12721506548),(40519,14332651786,8165859547),(883384,16311746173,1895357850),(84147,7783892332,5890962439),(941803,4828938264,8385240459),(733294,9088185427,13275986517),(967923,6432720788,13681438800),(869648,4457421777,4761466329),(566861,10029100446,9071652712),(716701,15836018955,11190734259),(410304,13553474084,13545806435),(878566,9305287928,7312603106),(739544,6719422171,8281848909),(550056,16347154440,13681105887),(289024,12848393595,6106173512),(547137,373326186,750490563),(851055,3469356772,8416127124),(246942,9440511123,14346856794),(890751,949439990,2247765341),(225655,1652754538,5821258873),(938517,4716202720,11302279105),(712481,10979974840,4666479385),(618452,5539738180,3242850959),(865352,8246992983,1265848530),(995901,11975609082,12155503747),(439798,11658286583,10518754482),(607855,5228064162,1984321483),(288580,4654298201,5234423478),(472450,13830386788,13376491905),(516587,8586097622,12793859369),(692318,15398436946,9883402500),(672344,5010427727,2616324562),(1044653,5119364863,10411898686),(734240,493974502,7522001715),(961483,16415282071,8987446895),(1030185,12252934760,15022419483),(831862,13003524370,4127111775),(374728,6553328595,15220250923),(86375,11821632912,6035739478),(340080,866243011,15599602974),(642550,6429941742,92854558),(120953,1101571810,14044879804),(510074,2753062336,2871136970),(615593,17167158178,4296054821),(660758,3424949593,10301172445),(351557,2677547401,12414868443),(886129,449381103,7344242544),(199627,6263814850,1909476112),(254842,10143175554,7501379208),(16997,3551880369,5814621369),(767023,13334783731,16627098370),(284204,15445735223,15773470929),(122825,2095520585,9431880858),(739596,6716917052,366185642),(231170,11331685122,13187506667),(390134,14702699031,5422339486),(833181,6533627286,6586927843),(178764,15802552052,9097534543),(348690,8107961459,3691323557),(446831,7874966407,16710424585),(855547,8582130819,3272767486),(65214,11317517116,4587424357),(105495,3756803620,7992681084),(821160,10921281796,9804327528),(153468,3999960624,9167266344),(896871,4336648512,10836460113),(731561,15915403898,9493073206),(229401,16093409468,4747254823),(47432,14251815761,12694441015),(856813,1382227386,6629596202),(601743,2255319043,16069306864),(665014,8050844290,16767748727),(954221,15472992123,5491607891),(982013,13554510307,6194908850),(560148,10217749133,11030476501),(631422,9854297143,591901264),(713650,15918751693,9119496406),(77592,2020487408,4812587530),(27994,3435741176,10313146504),(130489,15103371902,2009799208),(665846,3932103863,10993454783),(197679,284991215,5578996185),(635792,560468098,7009865405),(870409,1290415601,7483316823),(603931,16144347095,5231312934),(125510,6221642785,10689564412),(410213,3701846868,6449181852),(95979,3438746028,10706149816),(388120,12320953408,4116393565),(874350,14863744033,6201854407),(1028147,10184749857,9203304998),(121684,14526578234,2128255674),(38160,10865441168,12401010388),(634918,8734322849,926484331),(22688,8979260013,5821404518),(204044,16295729367,14564088257),(1007715,15109687877,4264402206),(1017845,15462493362,12224442591),(193958,8917890145,4204371868),(752997,14716132825,15835096115),(129914,3241060793,8939428567),(502513,9834032603,12667186838),(220806,12460295907,12561143138),(762478,14679513811,1697007970),(839644,8472031346,1551678563),(64053,16516262285,9088804094),(982484,8470679687,12900966645),(712348,11198826203,14045950670),(23890,13888082100,11340316719),(570673,16599089699,9846326004),(446294,8677903171,3868588219),(650747,3802141494,13489116962),(106431,3181477283,6755340760)]
def ops : ℕ := 0x1ffff000200000020002000c002000280070012002c005000c001e003400800110024004c0070014fffe005800b8015003a006000d8019003e006800e00210046008000f0022004800940130028005200a8019002b005a009c0170030005e00c401a802c006800d80198038006e00e801c803d007600fc01e003e008001040218044008a01200248042fffe01280260046009e012c023805000a40134028804e00a6015402b805900b4015002d805800ac017402e005e00be0180031006100d4018c033006400ca01a4038806cfffe019c036806b00dc01a0037807000e401cc03a007600ea01e003b807a00f201ec03e007e00fe020003e80870104020404280830108021804400890114022c046008d011c023c04800940124024c04a8091012c026004b80990136026804e009d013c027ffff80a00148029405080a2014e028c05400a6015202a805580af015802b805980b1015a02c005d00b2016c02d005a80b7017002e405f00c2017602f3fff80bd017e030006080c40186031806280c90194031c06400cb019a033006700cf01a4034c06800d101a8035406e00d601b4036006b80d901bc036c06e80df01c0038807080e301cc039007280ec01d2039c07500e801da03ac07700f101e403bc07980f4fffe03c007b80f501f603e007b00fe01f203f407d00fc02000408080810601fe04100818108020a04280848107021a0430085810e021e0440088811302240457fff8114022c046008d0117023c046c08c811f023804740900123024404900940121024a0498093812a025604a4096012d025c04c40978130026804cc09b8136026404d409c013a027a04ec09e0139027c050009f81420282050c0a30144028a051c0a48150fffe05280a60148029a052c0a7014f02a405580aa015102a6055c0aa815902b005700ad015b02ba057c0af016202c005840b2816402ce05980b1816802d205abfff816b02da05bc0b6017302dc05c00b8817202e805d40bc817602f005ec0bd017e02ee05f00c0018102fe05f40c10183030806140c3818e030c06200c48190032206340c5018b031806480c78193032806540cb0198032e066c0cc819a033e06700cf01a2fffe06740d001a1034806980d281a3034e06a00d481aa035606c00d681ac036806bc0d701b3036206dc0da81b2036c070c0dc01b9037406f00dd81bd037c070bfff81c4038207140df81c7038c07000e481cd039007300e501cb039e07380e801d303aa07440e901d403ae076c0eb01d903be07600ee01da03bc07740f101e103c007980f281e703d2078c0f201e803d407ac0f601ee03e207b40f801ef03e407cc0fb01f4fffe07d40fb81f803fa07e40fd81ff03f407f0100020103fc081410182020408081c104020604140824106020e0424082c1078215041a084c1080216042e085010d7fff0430084410f021f0432086c10e0222043a08801108223044c08901128227045008ac114822c045408b81180232045a08cc1178231046808d411d0237046c08e011f0239047608f411e023f048009081208245048c091c121824404940924126024dfffe0938125824804a8093c128025204a2095412b025304b0096412d025b04b80974130825e04c6097c12b826404ce0980131026504cc09a0135826c04dc09bffff826d04d409cc139027004e809c413a826904ee09f813c827604f009e813e827b04f80a0813f828005060a04142828405100a18143828a05180a24148028b051a0a3c147029205260a54148829705300a5014b029b05320a6814e02a1053a0a7814f82a705460a881507fff05480a9815282ab05540ab015782a805600ac415682a9055c0ac815982b6056e0ad015a82b805740ae415e02bb057a0afc16082c0057c0b101617fff05860b1416482cb058c0b2016502cc058e0b4016682cf059c0b4416902d305a80b5416b02d705b20b6816d82d805b80b7417082df05c80b7817102e005c60ba817282e705cc0ba017482ed05d80bac17702f105e80bbc17802f205f40bcc17b02f505ee0be417dffff05f00bf817e02fd05fe0c04180030206080c14183030706060c24186030806140c34187830b061c0c401898314062c0c4418b831506240c63fff831a06360c6418f831c063c0c74190032106460c881930324064e0c94194832806540cb0196832b06620cc0197033406660cd419b8332066c0ce419c033f06760ce819e033e06800d0c19e834206820d181a2834406920d1c1a4034c069e0d281a7034bfffe0d341a9035006a80d4c1aa835106b00d5c1ab035906b40d781ad835c06ba0d7c1b1036106c60d801b2036506cc0da41b4036b06d40db01b9836d06ce0dc7fff836e06de0dd81ba837006e40de81ba037706f00de41bf037b09080df01bf838006fa12141c184860910121c246048909161234245048e091e124424804920928124c24a84990930125824d0497093c126c24f849c093a128025284a4094212982518385fffe129c25104a8095212ac25604ae095e12a825804ad096212cc25904b4096c12e025a84b9097412dc25f84bc0976130425e84be0986130826004c4098a131bfff84c70990132426504cd099e132c26604d009a4133826c04d109a6135826a04d709aa137426d84de09b8137c26c84da09c0138427104e509c6139027304e809ce13a427504ec09d613c427684f209de13b827a04f009ea13cc27c84fc09ee13d827d8381fffe13e027e84fe09f4140827f85000a06140428205070a0a142828305080a12142c286850c0a1c143c28a85120a22144028985160a30145c28a05190a3a146c28e051afffe147c290851e0a48148029105230a4a14a029305270a5214a8296852c0a5614bc29905300a6614b829885340a6c14dc29c05390a6a14f029f853a0a7c14f42a0053b0a8215182a105450a8615102a405470a9815282a6854b0a9215382a80382fffe153c2a885520aa8154c2aa85560aae15642ad05580aba15802ad855c0abe158c2b1055e0ac215942b205660ace15a42b5856d0ad415a02b7856c0ae615c3fff85780adc15c42ba05750af815e42bb857a0aec16082bd857f0b0015c82be857e0b02160c2c285870b0816242c305880b14162c2c6858c0b1c16402c785930b2a16442c905960b28165c2cc85980b34166c2cf059c0b40167c2d085a20b3a16942d183890b48169bfff85a80b4e16a42d585ad0b5c16c42d605af0b5416cc2d905b00b6816d82da85b80b6e16ec2de85b90b7e16f02df05c10b7417002e205c20b8a171bfff85c90b96170c2e385ca0b90173c2e685cc0ba017442e705d20ba617502ea85d60bae17682ed85df0bb817642ec05dd0bbc17802f105e10bc617982f205e70bd017a42f705e50bd417ac2f605ef0bda17c02fa05f10bea17c82f985f60bf017e42fb8384fffe17e82fe05ff0bfa17ec2ff06000c021810301860b0c0a180830306080c121828303860c0c1a183c308060e0c24184c30b06110c2a186030b86140c32186bfff861c0c36187430f06210c40187c31206220c4c18a031186250c5618a431606270c5418bc31686300c6a18c431706320c6618d031b86380c7218d831d863c0c7418f831e863f0c86190032106450c88190432486470c8c1920327064a0c9a192c32783860c981943fff86520ca2195032b86530caa197032b06580cb4196432e865b0cbc197c33206660cc2198033386620cc619a0332866d0cd419ac33606690cdc19c7fff866f0ce419dc33a86700ce619e833a06780cf219d833d867c0cfc19f434106800d061a2c34206810cfe1a1c342868a0d0c1a2434406900d181a34347868e0d221a5434906940d2e1a4c34b06980d341a6434d869c0d3c1a7435106a40d401a8c34f8387fffe1a8435286a60d521a9c35506ad0d581ab835586a80d621acc35786b50d6c1ad035b86b90d601ae835906b80d781aec35e86c00d7e1b0436186c50d7c1b0bfff86c80d881b2836686c60d8e1b2436786cc0d961b4036706d10da81b4836a86d60db01b6836b86d90db81b4c36e86db0dbc1b8036f86e10dc41b9037186e50dcc1ba037506eb0dce1bb837606f00de21ba437686f40de61bbc37b86f20dea1bd837c03880df5fffc37d86f90df81bf437f07000dfe1c0438107030e081c1c38287090e141c1838587080e1e1c38388070c0e1a1c4438a07130e3e1c6438a87160e301c5ffff87120e341c6c38e071d0e3c1c8039087220e4a1c9039187260e4e1ca4394072a0e581cb8395872d0e641cbc39807310e6c1ccc39c87340e6a1ce039d07370e761cf03a0073d0e821cfc3a1073e0e8a1d183a507430e961d103a487470e901d383a603910e9a1d3c3a88750fffe1d583a907550ea61d5c3ae07580ea81d643ad075d0eb61d783af87600ec21d883b287640ec61d983b407690ece1da83b6876b0ee01dbffff876c0edc1dc83b887740ee61dd43bb07780eee1de83bd877c0efc1e103bc877d0efe1e003c107830f0a1e183c3878b0f021e283c807880f121e303c6878e0f1e1e483cb87910f261e583ca079a0f2a1e703cc07990f3e1e6c3cf07a00f3a1e8c3d0838afffe1e883d207a50f4e1ea83d407a60f561ea43d607ad0f621eb83d787b00f641ed03db07b80f6a1ee43dd07bb0f6e1ef03df07bf0f801f083de87c30f881f17fff87c70f941f043e487c60f901f343e607cb0f9c1f403e887cf0fa61f483eb87d40faa1f643ed07d80fb61f703eb07de0fbe1f743f187e00fc21f883f207e60fca1fa03f387e90fd41fbc3f807eb0fda1fb83f607f10fe41fd03f987f50fee1fd83ff038c0ff21fe03fd7fff0ff620003fe07fd0ffe200c4030802100a2010400880710102028404880e10162054408080c12102034484890a1218242c4878910122e2437fff890e1224244c48889151228245848c09191236247448e091a123e24784900921124424904928927124624984940929125624a8496892c126024b84988934125e24cc4990937127224d849e0935127e24e049d0940127624f44a0893e1284251c409038efffe25144a20943128c25304a4094912a025284a70953129625344aa894f12a225484aa095612ae25644ad095812b625704af895d12c025784b2896112c4259ffff896412c625984b5096812d625b04b7096912de25c44b8096d12e425cc4ba097512ec25f04bb897812f225e84be897b12fc26084bf8983130026104c08985130e26184c58988131826344c50989131c263c4c80991132426544c9899613282668408838d1331fffc4cc899b133c26704d009a1132e26744d1099f1348268c4d309a8134e26944d489aa135626b84d689ac135e26c44d809b2136626d04dd89b5137026dbfff89b7137426f04df09bd137227044e389bf138627184e009c2138a27104e409cb139227284e609ce139a27584e789d013a627484e889d413b8275c4ec89d513b427604ed89dd13c8277c4ef09e113c0279c4f109e613d4278c4f289e813d227b0409838f13d627b7fff89ee13de27c44f989f013e427d04fe09f513ee27d84fc09fd13f227e84ff0a0013f628084ff8a03140e28105008a0b140a28305030a081412282bfff8a0f141a28485080a111426283850a0a16142a285c50c0a1b1432286850e8a201442287c50f0a1c144428905130a23145028945148a2b144e28b05150a2d145c28c05178a31146c28d051a8a32147028cc51c8a37147828ec51d0a3e147a28fc407838bfffe29045200a43148429105230a47148a29285248a4b149a29205260a4e149e29485298a5414ac29405288a5814ae295452d0a5b14b2297452e0a5f14c029845310a5efffe298c5320a6814cc29b85328a6714d229a85360a6b14e229b45390a7014e629bc53a0a7614ea29dc53c0a7b14f229f453d0a7c14fc2a005410a7f15022a105428a8315162a1c5430a8815142a305470a89151e2a345480a9115242a4c40a0390152dfffc54a8a9715302a6454a0a9a153a2a7c54d8a9c15402a905508aa3153c2a985540aa2154e2a945548aaa155c2aac5560aad155e2ac05590ab415622ad45598ab7fffe2ae055b0abd15722ae855f0abc15762afc5608ac415802b145650ac3158c2b085660ac8159e2b1c5648acb159a2b405688ad215ac2b3856a0ad715a62b6056c8ad515b42b6c56e0add15bc2b7c5700ae115c42b9c5728ae315cc2b9040b8393fffe2ba05750aed15d22bbc5780aeb15dc2bd05790af815e22bb057c8af615ee2bec5798af515f42bf057f8afd16022c0857f0b0316082c145830b0016102c1c5857fff16162c385860b09161a2c3c5880b1516222c4c58a0b1716342c605890b1b162c2c7458f0b2016322c7c58e0b2116482c885918b25164e2c985960b28165e2cb45950b3116522cac5970b3016642ccc59a0b3516702cd859d8b3716722ce840c83951679fffc59e8b40167c2d0c59f8b4116842d145a30b44168e2d305a40b4a169c2d245a58b4f169a2d445a90b5016b02d4c5aa0b5516b22d685ab0b5716b62d77fff8b6216b82d785af8b6016ce2d845b18b6416ca2d985b40b6a16d62da45b60b6f16da2db85b80b7116e42dd05bb0b7716ea2de05bd8b7e16f22df45bd0b7317002df05bf8b82170a2e045c20b83170c2e205c48b87171a2e385c50b8b17182e3c40d03961721fffc5ca0b9117242e605c98b95172c2e645cd8b9c173a2e5c5cd0b9e17402e7c5d08ba417522e945d10ba317502ea85d30bb1175c2eac5d68ba717582ebc5da8bb01767fffc5d90bb717742ee45da0bb617702efc5df0bc117782ef45e00bc217862eec5e20bc6178a2f285e38bc917902f2c5e68bce17a02f305e78bd117a62f485ea8bd417ac2f5c5ec0bde17b42f805ed8bdd17be2f645ee0be117c42f8c40b039217c9fffc5f28be717d62f985f48be817d42fb85f68bef17d82fc85f80bf117e62fd45fb8bf417f22fd85fd0bf817f62ff05ff0bfd17fe30046018c00180830086038c09180c3017fff8c08181630286060c0d182430386088c0f182030546098c1b182c305060c8c17183a306860c0c1c1840307c6108c1e184430a46128c24184630986140c27185430b06158c2f185a30b86180c32186230cc61a0c35186c30e440d83971871fffc61d0c3d187630f06200c3e187e31086208c43188831146230c47189031246260c4d1894312c6270c5018a631446290c4f18b0316862a0c5718aa317062b0c5d18b2317862dffff18be31806308c6518c631886348c6418cc31a86358c6718dc31b06378c6d18d031c86380c7118e831d463b8c7318f031e863c8c7618f831ec6408c7d18fe31f86400c86190a320c6410c841918321c6440c891914323440e0398fffe32386490c8b1920323c64a0c951922324c64b0c971932326864c0c9b193a327c6500c9e1b2036306c70d8f1b1a36446ca0d921b2a364c6cb0d9c1b30366c6cc8d9afffe365c6d10d9d1b3c36806d08da31b3e36906d38da51b5236ac6d30daa1b5036b06d70db01b6836bc6d68db21b6236cc6da8db61b7036e46dd0db71b7e36f06dd8dc01b7c37046e10dbd1b88370c6e28dc91b8c37286e38dd01b90328440e83991b9a372c6e67fff1b9c37446e78dd21ba637606eb0dd41baa37646ed0ddb1bb837886ee8de01bae37846ef0ddf1bc8378c6f28de61bd0379c6f50dec1be037a7fff8deb1bda37c86fa0df61be237cc6fa8def1bdc37e46fb8df81bf437f06fd8e021bfa37f86ff8e031c0838007030e011c0a38207038e091c1638287060e0d1c1e38447070e131c2c38407090e141c32386070a8e1b1c2e388070e0e1e1c34328840f039afffe387470f8e221c42388c7120e251c4c389c7168e291c5838a07178e2e1c6038ac7188e321c6838d87198e2a1c6e38e071a8e3a1c7238ec7200e3d1c7838f871f8e43fffe39147208e421c8839247230e471c90392c7250e4c1c9e39407270e541c9a394872a8e561ca6396472b8e5a1ca2396c7300e5f1cba39607310e5c1cc639787308e661cd6399c7320e651cd239a07350e6c1cdc39bc7368e711ce43294410839d1ce7fffc73a8e741ce039e473d8e7d1cfc39dc73b0e7a1cf039f073f8e811d003a107410e851d063a187448e881d0e3a287458e8c1d1a3a447490e8e1d203a587478e931d31fffc74a0e951d2e3a6474e8e9b1d3c3a6874e0e9f1d423a8c7500ea41d443a947530eaa1d503abc7548eab1d4e3ab87560ead1d623ac87580eb31d6c3ad075b8eb51d703ae875c8ebb1d7e3af475f0ebc1d803b047660ec21d8c328c40f839bfffe3b0c7620ec51d8e3b2c7648ec81d943b347670ecf1da03b4476a0ed21dae3b4c76a8eda1db03b5876d8ed91dc03b7076e8ede1dc23b7c7718ee41dcc3b8bfff8ee51ddc3ba07750eec1dce3ba47768ef11de43bbc7798eeb1de83bc077a8ef91df03bdc77b0efb1df43bf877e0efd1e003bfc7808f091e083c087818f051e0c3c207860f0a1e0e3c407858f0d1e2a3c387898f121e1e3c4478a0f181e2e327040c03941e323c5878d8f1afffe3c7878f8f1d1e403c887908f241e383c947938f231e503ca87930f291e563cb07968f2e1e643cc07998f311e6a3cbc79a0f361e6e3ce3fff8f391e743cec79e0f3f1e7a3d0879f0f401e863d107a28f471e823d307a30f4b1e923d287a40f4d1e9c3d407a90f551ea63d587ac0f4f1eb23d447ae0f571ea83d6c7ad0f5d1ebe3d787b00f611ec43d9c7b18f641ecc3d947b40f691ed4329c411839ffffe3dac7b60f6d1ee23dbc7b80f6e1ee63dc87ba8f771eec3dd07bc0f791ef43df07bd8f7d1efc3e007c08f841f043e187c18f7f1f0e3e147c48f881f143e33fff8f8b1f1c3e347c80f921f283e3c7c88f931f2c3e5c7ca8f981f343e7c7ce0fa01f323e6c7cf0f9d1f443e8c7d20fa11f4a3e987d40fa71f563ea87d48fac1f5c3ebc7d68fb61f603ec47d98fb71f723ed07d90fb81f6a3ee87dd8fbc1f823298411039e1f7bfffc7df0fc01f7e3f087e30fc31f8a3f1c7e20fca1fa23f207e58fcf1f9a3f247e70fcc1fac3f4c7ed8fd41fa43f407ea8fda1fae3f607ec8fdc1fba3f7bfff8fdf1fc03f8c7f08fe21fc83f947f38fe61fd43fa07f60feb1fdc3fa47f68ff01fe23fc87fb8fef1fe83fec7f98ff81fea3fd87fc8ffd1ff43ff87ff90012008400c8029000200e3ff0801100a200c4024806100e201040448081013201a3290410039c2017fffc8079012202a405880a10182036405c80c901d2040407080d1021203c408c80f9024204440948131027205240a0815902d205c40b08179031205440c3fff9032206640d881a9034207040e481d103c206e40f481f103b208040fc8209042208a41108219049208e4118824104a20964134827904c209c4140829105120a8414c82a905620b0415c82d905920b44170830105f20ba4178830906220c832a041203a0fffe418c832906620ce41a4834106b20d841b4835106e20de41c483a907020e441d8839907420ee41e483d107c20fa41e083d908020fe41f88409083210a4208843ffff2112423c8421088210c4230845108b211a424884a10912120425884d1093212a425c847109b213a426484c109e2138427c85010a22142428c85290a8214842a885310a7215242bc85690ae215642b085990b2216042d085890b6216a32a841303a2fffe42dc85c90b8217c42e886090bc217e430886290c0218842f486310c32196432486390c82194433086790cd21a0434886710d421a2434c86c90d621aa435c86c10dafffe438086e10db21ba437c86f10e221c2439887290e321d0439087590e721d243a887610ed21e043bc87710f221e243d087a90f321fc43dc87d10f621f043ec87c90fc21fe43f4880110322044404883910622084420882910a221232b041403a42219fffc885910d221c44488879111222a44408899114222c445c88d11182232447488d911c2242447c8921120223c44888919126224a449c8941129225844b889591302425fffc908112a2426485490a1211242e486090b12192436486890e921c2444487c910921e244848809129223244c48a4913922b245048a89169232245c48c4917922c246848c091b1237247048cc91a9239247648f891d123c225a32a441283a1fffe48fc91e9240248249089219244248a4918923924824924928925924c24a24934927124f24a44954928125324ae495092b125824b2496892e125d24bc497ffff926124c4499892d926324c04990932926724d049a4935126c24d649b8936927324e049d0937927124f449d493b127724f649fc939127d24f249e093e127e25024a00942128525044a18943928325104a24945128b251c4a349461291226a32c441683a92527fffc948128f25244a5894a1295252e4a6094f929a253a4a8c94c929b25384a7895012a125444a9895392a425544a9495592ac25504aa495712b025624ab7fff92b225664abc95a92b925704af095b92b625684af895d12bb257a4b0c95f92c125884b0096392c2258a4b2096312c9259a4b3096592ca259e4b4896892ce25a04b4c96a12d525ac4b5c96c12d925b44b7096d92dd25c04b8496f12e6225e32ac41383a3fffe4b9496f92e425c44ba097192e725d24bac97512ec25de4bc097912ed25e84bb897c92f325e24bd897c12f525ee4bf497d12fb25f84c0c98092ff25fc4c13fff930026044c14983930926104c18988930a26164c48987130c261a4c40987931326284c6098a9317262c4c6498d931a26384c7c98f131d26424c809911324264a4c9c993132826524cb0995932a26464cb8998132d26644cd4999932f226232b441483a5fffe4cc499b133a26684cdc99c133b26724cf099f133f267a4d009a1934126884d149a11346268e4d209a4934c269e4d289a7135126964d349a9935426a04d489aaffff26ac4d609ad935726b84d789b2135f26b24d889ad135d26c04d849b3136326d24d949b4136c26da4dac9b9936726dc4dbc9b5137026ee4de09b8937426ea4dd89bc937226fa4dec9be137a26fc4e109c0138126fe4e089c19386226632bc41583a7fffe4e209c2938a270e4e349c4938e27164e309c9138f27224e4c9c81394272e4e549cb139827324e709d0939f27344e6c9ce939e27404e889d493a4274e4e8c9d313acfffe4ea89d293a827564eb89d793ad27624ec09d913b4276a4ed89d993ba276e4eec9dc13b927784f009df13bf277a4f109e293c227824f1c9e313c827864f2c9e613ca279c4f349e493cf27a24f509e913d027a64f549eb13d8226432b841503a6fffe4f649eb93dc27b44f6c9ee93e127be4f789f013e227ca4fa09f313e727d44f8c9f493e427ec4fb09f593ee27da4fc09f993f427de4fc49fa93f227f44fe3fff93f727f24fec9fe13fd27fc50009ff940128065008a021405280c501ca04140a28125030a05940f281a5044a08140e28265048a0a941428325058a0b941a283a5060a0d941c283e5084a101422283c508ca12942728545090a141426226c32c841703aa2853fffca16142b285c50c8a17942d286050cca189435286850dca1b1438287e50e4a20943a287850eca1f1440287a510ca2294442884511ca2414462894512ca261449fffe5134a27144f28a85144a2b145028a65164a2a945728a45168a2d945828c0517ca2e145d28bc518ca32146228c25194a33946828e45198a35946928d451b0a36947128e651c0a37147528de51dca3c147c28e851e4a3d1476227032d041803ac28f7fffca3e947f28fc5204a41148029065214a43148d2908521ca44148929145230a4714912916523ca4a149229265254a4b1490292e5260a4e14992936527ffff949a293a5280a5094a229465294a4f14a62948529ca5494ab295052a8a5814ad295852b8a5894af296452cca5b14b4296a52e8a5b94b9297052eca5f94bd29785300a5f14c1298a5318a6114c42986531ca6514c829925334a6594ce227832e041a03b029ac5333fff94cf29a05344a6a14d229a65354a6c14d929ae5368a6d94dd29bc5370a6f94e029c65388a7414e629c85384a7394eb29ca53b0a7494ed29d453b8a787fff29e253d4a7914f329de53e4a7a14f629f453eca7b94f829fc53f4a7f950029f8540ca8315022a025414a8695042a0e5428a84150b2a185424a8795102a1c5444a8a15122a26545ca8a95162a305464a8d151b2a3c5470a921522226832c041603a8fffe5474a8f95202a465494a9095262a4e54a4a9615282a5a54a8a97152f2a6054aca9895322a6654d8a9a15352a7054dca9c953e2a7454ecaa0153d2a785504aa17fff2a885514aa195462a945524aa715472a905550aa6154b2a9a553caa815512aaa5548aa9955c2aae5558aac15592aba557caad155b2abc558cab095642ac05598ab415622aca55acab4956a2ada559cab615702adc55c8ab79573226e32cc41783ab2ae855c7fff95762aee55e0abc95752af455f4abe157b2afc55fcac015812b065610ac315872b125608ac515852b105640ac5958c2b1a563cac8958e2b265650acaffff2b245658acd959e2b30565cacd15992b385674ad0959f2b445680ad215a72b4a5698ad195a82b5456ccad495b12b5656b0ad695ae2b5e56c0ada15b22b6c56dcadc96952b6a56e0b4a16972b8056ecb4c16992d345a58b4f95ba227632dc41983affffe5a70b4d969d2d425a78b5016a22d465a90b5316a52d505a9cb5516a92d565ab4b5616b12d5e5ac0b5916ae2d685adcb5996b92d6a5ad8b5e96ba2d705afffff96bb2d785b04b5f16c22d805b0cb6216c52d9e5b18b6516c82d925b1cb6596cc2d9a5b40b6896ce2da65b60b6916d52da85b58b6d96d72db45b70b6c96de2dba5b7cb7096e22dc05b8cb7216e52dd25bb8b7316e82dce5ba8b7615bc227232d441883ad2dd7fffcb7796ed2de25bccb7816f22dee5bd0b7a96f62df25be8b7e16f82df65bf4b7f96fe2e005c18b8117082e025c0cb8497052e085c28b83970e2e165c34b87ffff2e185c40b8897122e2c5c50b8997172e2a5c64b8d17182e3a5c7cb8f171b2e385c88b9017242e425ca0b9317232e4a5ca4b93972a2e565cb4b97172c2e5e5cc8b9817312e6c5cccb9c17372e685cd4b9e17392e745cf8b9d95c2227c32e841b03b22e7bfffcba097422e865d00b9f97452e885d18ba397482e985d24ba6974a2e965d40bab174e2ea25d50bab97532ea45d54bad174f2eb05d70bac975e2ec05d77fff975b2ebe5d84bb197642eca5d88bb417662ece5db8bb4976a2ed65db4bb6176f2ee05dc4bb917742ee65de8bba97782eee5dd8bbe177d2ef65de4bc0977e2f005dfcbc117842f065e14bc3978a2f165e30bc417862f125e44bc715bd227432d841903aefffe5e34bc817922f265e3cbca17992f305e54bcb17972f365e68bce17a02f3c5e74bd1179f2f485e84bd197a52f4c5e9cbd417ab2f525ea8bd717ac2f5a5ec3fff97b12f5e5ec8bdb97b32f685ed8bda97b92f705ef0bdd17c02f7a5eecbe097bf2f845ef8be317c82f885f14be197c72f945f38be597c92f9a5f30be997cf2fa05f44be917d62faa5f50beb97d82fbc5f64bef97dc2fb45f6cbee95bf227e32ec41b83b32fc05f8cbf117e12fc9fffcbf297e62fd05fb0bf397ea2fda5facbf497f02fdc5fc4bf797f22fe85fd8bf997f72fea5fe4bfd17ff2ff85fe0c0017fb2ffc6004bfeffff300a6008c01980630106010c05180730126034c06180f30166038c08181230286044c0c1815302c604cc0e1819302e6068c0d981e303e6084c101822303a608cc131824304a609cc141829305460b0c159831305c60c8c1995be227a32e441a83b1fffe60b4c181834306a60bcc1c1839306c60dcc1d183f307660f0c229841307c60f4c20184330966108c25184430986118c23984e30926140c24184d309e6144c29985230a9fffcc2a985630b26168c2c185730bc6190c33185b30ba617cc30186230b86184c32986330ce61a0c35186c30d661b4c39187030d261d4c37186f30e261d0c3c187330ee61d8c3d987930f861e8c40987d310861fcc4015c3228432f841d03b6fffe61f8c411883310a6218c43988d31106224c46188a311c622cc47989031246250c4c9891312e6254c4998a03130626cc4d18a1312c6278c4e189f313a6293fff98a331446298c5398aa314a62a0c5498ab315862b4c5718af316262c8c5998b0316862f8c5a98b6316e62e4c6098ba317062ecc5e18bf317a6300c6118ce31866324c6298c63188631cc6418ca31a0632cc6618cd319e634cc6a95c62288330041e03b8fffe6348c6a18d131ae6358c6c98dc31b06368c6d98de31ba637cc7098e031c4638cc7218e631ca63a4c7398e831d463acc7798ec31dc63c4c7918f331e063d3fff98f631da63e4c7c18f531ee63ecc7d18fc31fc63f4c8018ff32026414c81190332106424c821906320e6428c85990e321a6430c88990f32246440c8a9914322e644cc8c992132346460c8b191b3238648cc8f991d32406494c9115c7228632fc41d83b7323dfffcc92192b324e6498c94192a325264b4c96192e326064bcc989932326c64ccc9c1935326e64f0c9a1939327464ecca0993d327c64fcca01943328c6508ca39945fffe6510ca4194b329c6528ca6195132a46524ca69950329e6554ca9995432ae6558cac995832b86568cad995d32bc6584caf996532c0658ccb2196832c46598cb6196932d465accb6996732de65b8cb8997232e065d0cbb15c8228a330441e83b932e7fffccbc197732ea65e4cbd997e32f865fccc2997a32fa6600cc1198133066610cc31989331a6628cc3998c33106638cc799903316664ccc9199633226657fff9994332e6664ccc199a3336667ccce999c33406678cd219a13344668ccd299a7335466accd419a9334c66b0cd699ae335e66c0cd999b1336c66c8cdc99b4336a66dccdc19ba337a66f0ce019be33846718cdf99c433826720cdd95cc2290331042003bc338a671cce57fff33926734ce619d033966738ce899d2339e674cceb19d833aa6750cec99da33b8675cced99dd33c06778cef99e133c66790cf299e933d067accf6ffff33c46798cf519e733e067b0cf899ee33de67d4cfa19f233e667d8cfc19f733f467e4cfd99fc33fa6800cff1a01340667fcd021a02340a6820d031a093414681cd059a0c341a683cd089a1034246838d0a1a15342c684cd0b95c1228e330c41f83bb3435fffcd0c1a1d3432686cd121a1e343e6870d119a2034426888d131a25345068a8d149a2c344e68acd181a31345e68c8d169a33345c68d0d1b1a37347668d4d1d1a38347268f0d1f7fff34826908d1e9a3f34886914d201a43348e6918d251a4b349a693cd8c1b1a36326c6cd8e1b20363a6c84d8f1b1f36446c90d919b2536546c9cd941b2636586ca4d959b2e365a6cbcd981b38366a6cc4d2615ca228c330841f03bafffe6cc8d999b3a36686cecd9b9b36367a6cf0d9c9b40367c6cfcda09b4236866d18da21b4736926d14da41b4c36946d2cda69b4e36a06d44da91b4f36aa6d4cdaa1b57fffe6d58dac1b5b36b26d68dae1b5e36be6d74db09b6a36c46d80db29b6436c66d9cdb59b6936d86db8db99b6636d06dbcdb69b7036e46dd0db89b7536ec6decdbb9b7c36f26e00dbc1b7a36fc6e0cdc29b8136fe6df4d2815cb2294331842103befffe6e10dc39b8637046e20dcb1b89371a6e2cdc51b9037186e44dc79b8e372a6e48dcc1b9d37346e4cdcc9b9737286e70dcf9ba037366e78dd09ba437446e8cdd51ba5fffe6e98dd39ba937506eacdd61bae375e6eb4dd81bb437626ec8ddc1bb7376a6eecdd99bb637726ef0de09bba377a6ef8ddf9bc037866f08de41bc937886f18de29bc737966f34de51bcf379c6f44dea1bcc37a06f48d2715cd2292331442083bd37abfffcdec9bd337ae6f68deb1bdb37b06f70def1bdd37c06f8cdf31be237be6f90df39be537d26facdf09bed37d46fd8df41bef37d86fc4df71bf337e46fc3fff9bf437f06fe4dfd9bfc37ea6fdcdfd1bfd37fe7000dff1c0138047014e031c033808701ce049c0838187028e071c0b38207048e069c0f3822704ce0a9c1738287070e0b1c18383a7068e0c9c1b38447078e101c1f38427090d2915c9229a332442283c13846709bfff9c253852709ce141c2c385670a8e171c2d385e70c0e189c34386670c8e1b9c35387470d8e1c9c38387870ece1f1c3d38827108e219c40388c70fce229c44fffe711ce251c4c38907124e269c503896713ce2a1c5138a67154e271c5238ac715ce2c1c5938b47174e2d9c6138b8717ce329c6338d07178e301c6238c87198e351c6738d271ace361c6d38e471b8e379c7038e871d4d2895ce2296331c42183bffffe71c4e3b1c7338ee71e0e3c9c7a38fa71f0e401c7b38fc71fce411c8139087214e419c8739107218e451c8939167230e471c92391a7240e489c8f39267250e4b1c97392bfffce4c9c9839347274e4d9c9c393e7284e511ca0393c728ce521ca7394a72a0e531caa395272ace571caf395872b4e589cb0396872c8e5a9cb3397472d8e5b9cbb397272e0e5e9cc0397e72f0e611cbe39887304d2e95d122aa334442683c92b9e730ce639cc5398c7320e64ffff3994732ce671cd139987334e681ccf39a4734ce6a9cd739a87364e6b1cd839b67374e6d1cdc39c67378e711ce039c2737ce727fff39cc5764e749ce739ca73b0e769cef39d473b8e789ce839e073ace791cf339ea73d0e7c9cf639ee73e0e811cfa39fa73f0e7f1cfb3a0273fce801d033a107418e829d043a0e7428e859d0c3a1e7434e849d103a1c7444d2995d02298332042203c0fffe7450e891d153a26745ce8b1d183a327468e8e9d203a38746ce909d1e3a46747ce911d243a4e74a0e931d253a5274ace961d2a3a5c74b4e991d303a6c74d0e979d313a6674ebfff9d353a7074ece9f1d373a7274f0e9f9d403a8274f4ea21d423a867514ea41d4a3a927518ea59d473a9a7530ea79d4e3aa47544eaa1d533aaa7540eab1d573ab47564ead9d583ab87574eaf1d603ac275a0d2a95d2229c332842303c23ac5fffceb21d5f3ac6759ceb29d663ad275a8eb59d6d3adc75b0eb79d733ae075d0eb89d753ae475d8ebe9d783aee75e8ebd9d793af87608ebf1d813afe7603fff9d843b0c7614ec39d883b067624ec51d8b3b207634ec61d8f3b227638eca1d923b32765ceca9d933b347658ecd9d9e3b307674ece1d9f3b407684ed19da43b4a7698ed11da73b5076a8ed49dab3b5876b4ed71daf3b6676c0d2a15d3229e332c42383c3fffe76c4eda1db23b6a76e0edc9db63b7a76dcedf1dba3b7676f0edf9dc03b867704ee31dc23b887720ee39dc53b967724ee51dcd3b987738ee81dd13b9e774cee97fff3bac7754eec1ddb3ba87764eee1dde3bba7768eeb9de23bc67794ef09ddf3bc877a4ef31de03bd677b0ef91de83bce77b8ef51def3be277c0ef69df43be677d4efb1df73bf077e4efd1dfb3bfc77f0efe9e003bfe7804d2c15d422a0333042403c43c047813fff9e053c067834f039e0a3c107818f049e0b3c187840f079e123c1c7844f0b9e183c267854f0b1e143c347864f0d9e1c3c3c7874f101e1f3c447887fff9e233c4c7890f129e273c5078a4f151e2f3c5878b8f169e2b3c6278d4f181e363c6878ccf191e383c7878dcf1c9e3a3c7678fcf1e9e3e3c827908f201e433c887918f241e453c927928f259e4d3c987938f281e4f3ca27948d2c95d522a2333442483c5fffe794cf2a1e573cb07954f2b1e5b3cb27968f2f9e5e3cba7988f2e1e633cc87980f309e653cd0799cf331e693cd479b0f359e6e3cda79bcf3a1e703ce279cbfff9e733cea79e8f401e763cee79e0f3e1e823cf279f8f3e9e7f3cf67a10f431e813d067a14f441e873d127a2cf451e8d3d1e7a38f461e903d247a4cf4a9e943d227a64f4b9e983d347a6cf4e1e9f3d2c7a78f501e9d3d447a84d2b15d622a4333842503c6fffe7a8cf521ea53d4e7a98f549eac3d507ab4f579eaa3d567ac0f599eb23d687ad4f5b1ebc3d627ae0f571eb73d727aecf5d1ebe3d7a7afcf601ec23d827b13fff9ec33d8a7b20f649ecb3d9c7b18f651ecf3da47b4cf689ec73da07b5cf6a9ed63da87b64f6c1eda3db67b70f6e9ede3f3a7b84fce1fa03f4e7e78fcf9fa13f467e90fd11fa63f4a7ea0fd49faa3f587eb4fd81fab3f5e7b7cd2d95d722a6333c42583c73f5dfffcfd89fb23f667ed0fdb9fb63f6a7ee4fdc1fba3f7e7eecfe09fbc3f7a7f00fe19fbe3f887f08fe39fc63f8a7f24fe41fca3f967f38fe61fcd3fa27f3cfe99fd23fa87f54feb7fff3fae7f60fed9fd03fb27f68fee1fdd3fc07f78ff09fdf3fc47f8cff21fe53fd27f98ff41fe73fd47fb8ff59fec3fda7fbcff81ff13fe47fd0ff99ff53ff07fdcffb1ff93ff47ff8ffd9ffd3ffe7b80d2e15d822a8334042603c8fffe8001000a0023ff88011001a0064014802d003a00540188021006a00e40248025009a00f4020804500a2015402c806500c20174038806d00d201e40448075010ffff403e809d01220204050808d0152025404c80a5016202b405a80b9017a030406280d10192033406c80dd01aa03c407080e501d203d407e80f901da04040828109021a044408a8119024a04c40908129025a047409a7b9cd2b95df22b6335c42983cf40a08147fffa04e40a68151027a05240aa815d02ca05840ac817102d205e40b6817502fa06040d08185032206240c68195034a06640d4819d035a06c40dc81c1036ffff40e281bd039a07640e881d503ba07940f081c903ea07b40f48209040a07e40f881fd04220864100820d042a08741108225045208c411a8239047a0904122822d04920944126825d04b20984134825504da09d41387b8cd2d15db22ae334c42783cbfffe827d050a099413c828105120a34148829505420a6415282cd055a0a7416282b1057a0aa415a82c105a20ae416482d505ba0ba416c82e105ca0be417682f7fffa0bc418082fd060a0c34184831506320c4418e832906420cd4192832d067a0d041a2834906620ce41a6835506b20de41ae835106d20db41b2837506e20df41b08385071a0e241c08391073a0e641ca83ad07720e841d47b88d2f15da22ac334842703cafffe83c5074a0ec41da83bd07820f641e483d1079a0f741ea83e107ca0fe41f683e907e20fd420083fd081a104420284210812105420c841d084a10b421884350877fff421e842908821174228844d088a1124232845908aa1184238846908ea11e4236848108fa1214244848d094212742488495093212b425884a5095212d425c84c50982133425e84c909b2134426a84dd09c213a42787b94d3095dd22b2335442883cdfffe84ed09ea140427c84e509fa142428685050a22146428e85210a4a1454294852d0a6214d429e85390a8a15042a885490ab215342aa85690aba15c42b2857ffffa15842bc856d0aea16042ce85850b1216442cc858d0b4216542d285ad0b5217142d885b50b8216e42e685d50b7a17242f685d90ba217742f485e10bca17e430285f10bea18042fe86090c1a187430886190c4a18543107bb0d2f95e422c0337042c03d44317fffd0c62191431486350c7218f432086490c9a198432a86590cca194432e86790cd219b434086710cea19f434286890d1a1a7434886a50d2a1aa434c86ad0d47fff435886b50d7a1b3435c86c10d8a1b5436486d10dc21b6437486dd0de21b9437a86ed0df21c0437e87190e0a1c2438687110e521c5438e87250e5a1c8439887410e6a1ce43a887550e7a1d243ac87450e9a1d843ae7b90d3015dc22b0335042803cc43b287690edffff43bc87710eea1e143c087890f1a1df43c887a10f2a1e743cc87b10f521e943d687c90f7a1f043e687b50f721f143e887d50fb21f743f487e50fc7fff43fa88010ffa1fc440687ed0ff2202440288211022205440c8825105220c440e882d108a20d441e883910822134424885110e2215442e886110ca21f4434885910da221443c887511122244440888d113222544527ba0d3195e022b8336042a03d0fffe889d114222a445888ad116a22e446888bd118a230446c88c911ba238447288cd11aa23a447688fd11f223d448088f1120a243448c8909122a2494488891ffffa24a44988921126a24b44a08939127a25144a4895d12b225344b4895112aa25c44b2896d12c225e44ba898512fa26244c08995131a26644ce89a1134a26444d689a9137226c44da89c9137a27344e289d913aa27844ee7b98d3115de22b4335842903cefffe89e5138227444f689e9140227e44f889fd13ea28245028a19141a28545108a25142228745188a39145228d45228a41147a29245168a61149a294452c8a5ffffa29545388a6914ca29b453a8a7914fa2a245428a9515022a4454e8a8d15322aa45528aa115622ab455c8ac5156a2b245608abd159a2b4456c8ad515ba2b845728ae915f22bf45768af515e22c045848b05162a2c3458c7bacd3215e322be336c42b83d345888b1d164ffff45988b2116522cf459a8b3916822d145a48b4d16a22d545b28b5916ba2d845b68b7116ea2df45bc8b8117222da45c28b9917122e545c68ba1173ffff45d28ba9175a2ed45d88bc517722f545de8bc117ba2f445e48bcd17ca2f645f08be917e22fd45f68c0517fa30a46008bf91812303460a8c21183a304460c8c25185a30c461a8c3d187231446248c4518d231046267ba4d3295e122ba336442a83d146328c5bfffa31546368c6118ba31c463e8c75192a31e46448c81191a32846428c911932329464e8cad198232a465a8cb1197232f46668cc5199233846688cd519cffff466c8cdd19d233c46768cf519fa33e46828d0d1a0234246888d1d1a2a34646908d251a5a34a469c8d3d1a6a35546a68d591aa234c46ae8d611a9235a46b28d6d1ae235f46ba8d811af236146c48d9d1b1a36446ca7ba8d3315e222bc336842b03d246cdfffd1b4236946d48db11b5a36d46dc9089210242148489095213a4264850908d214a42b485490b1217242d485e90c1218a435486490cd21b2437487090d3fffa43a487290f121ea43b487c90fd221a440488a9111220a4464890912d221244748929131225244d489c913d228245348a2914922b245748aa915122da45848b2916922f245c48ba9189230a45f48c0918d235246646e07bb8d3395e622c4337842d03d6fffe91a1234a46448ce91ad232a46f48da91b1237247048e291c923a247648e691d523ca47a48ee91ed23c24854900920523f247d4908920923fa48348f89219243ffff4910922d244a48c4914923d24aa494491c923524824934924924524ba4964930926d24e249e493a9265250a49a4948927d251a4a0494c928925424ac494a92b9257a4a7496092a525524ab496492b525a24b346ec7bc8d3415ea22cc338842f03da496ffffd25d24b1497092d925aa4b9497e92f525da4c0497c92f126224c24982930d263a4c5498c933526424ca4996932526724cc499e934526924d049a8934d26ba4d549b1fffd26d24d649b2936d26f24dd49c0937126fa4e249ce9385271a4e449ca93a527324e849d493bd27624eb49da93b927824f349e493c527a24f549ee93e527c24f649f493ed27e24fd4a0093fd280a50646de7bd0d3515ec22d0339043003dc4a0893fbfffa5054a04940d28525084a16942528625104a1a941d287a50e4a28944528925174a26945528b251d4a32946128da51a4a389479293251f4a469481290a5244a4e94a7fffa5224a4a94c5294252a4a5894ad296a52e4a5e94c129925334a6894dd29b25354a7494e129ca53c4a76950929ea53e4a7e950d2a025494a82951d2a225464a90952d2a2a54a4a9895352a8a54e46e47bccd3795eb22ce338c42f83dbfffe953d2a825524aa695552aa255a4aae95592ac255b4ab295852afa55d4ac495712b2255e4aca958d2b325604ace95a12b4a56a4ad695b12b6a56f4adc95c7fffa5734ae095d12baa5724aec95dd2bca57a4af095ed2be257e4afe95f52c025814b0c96092c1a5844b1096152c625894b0e96292c5a58d4b1e96392c825914b2696492caa5964b2e96512cc25994b3896692cf259d46f27bd4d3715ed22d2339443083dd4b37fffd2d025a54b3e96852d1a5a24b4c96912d3a5a94b5096a92d6a5ac4b5c96c52d5a5af4b6a96d12d925b34b6096d92dc25b94b7497012dda5bc4b6e96f52dfa5befffe97052e225c24b8697192e2a5c94b90971d2e525cb4b9a97312e8a5d04b9c974d2e7a5d24bb0975d2ea25d54bb897592eca5de4bb697752f0a5da4bbe97812f125e34bc897a12f325e94bd4979d2f2a5eb46f07bd8d3815ee22d4339843103de4bd897b52f725f0fffe97bd2f9a5f14be497d92fba5fa4bea97e52fa25f84bf697f92fea5fc4c0697fd30026024c029811302a60e4c0c982130526094c0e982d307a60c4c1a98413097fff4c289845309a6164c2e985530d26184c3c986d30ca61f4c3a9881310a6224c389891311a6284c4c9895314a6274c5e98a9316262b4c5a98c1319262e4c6298d5319a6344c7a98d931ba63a46e27bb4d3495e522c2337442c83d54c79fffd31ca6384c8298ed321263f4c8898f9321a6404c8a9925323a6484c94992d32626464c9a993932aa64f4ca0994532926534ca8995932c26574cb2996ffffa65d4cb4997132f26604cbe998533126644cc69999332a6674cd499a5334266f4cd899ad336a6704ce299b9339a6724ce899dd33aa67b4cf099d933d267c4d0099e533ea6824d0299fd343a6834d089a19344268546ee7c14d3915fd22f233d443883edfffe99f9344a68d4d149a39347a68c4d229a4d345a6984d249a4134aa6964d289a5d34e269b4d329a6934ea6a04d3c9a85351a6a54d3e9a9935126a44d4e9aa3fffa6a94d569aa9356a6ac4d5e9ab935926b14d609acd35aa6b64d729add35d26b84d689af135f26bb4d7e9b09360a6bd4d809b0d362a6c84d989b1136326ce4d929b1d36526cd4d969b45367a6d04da69b4936aa6d446f67bdcd3995ef22d6339c43183df46f5fffd36b26d74db49b6d36f26dd4db89b6136fa6e04dc89b85372a6d94dc69b99374a6e84dc49b9d37626ea4dda9bad37826ef4ddc9bc537926f54dec9bdd1c4ffff4df69bf537a26f34df09be537d26fe4df89bfd38027034e029c1538427024e0e9c3d38327094e169c29387270c4e1a9c4138aa7124e229c11389a7144e2c9c5d38c27194e429c6938da71c4e3c9c7d390271d46fa7be4d3a95f122da33a443283e14e49fffd39127254e4c9c9d391a72a4e509ca5396272b4e5c9cbd396a7304e629cc939a27334e6a9cdd39b27384e729ced39fa73a4e7a9cf93a027434e789d1bfffa7414e849d113a2a7484e949d253a6a7474e989d2d3a9a7504e9c9d453aa27524eb29d593aaa7574eb09d693ae275b4ec09d753afa75e4ec29d893b2a7634ecc9d913b3a7684ed49dad3b4a76c4eda9dc13b7277146f87be0d3895f022d833a043203e0fffe9dc93b7a7754ee69dd13bb27784eee9de53bda77c4efa9df93bfa77a4f009e053c1a7844f129e093c327854f109e293c5a7874f1a9e3d3c8278c4f229e3bfffa7954f249e4d3cb27944f309e5d3cda79a4f329e753ce279e4f3e9e813d0a7a24f469e913d3a7a54f589e993d4a7a84f549eb53d5a7ae4f609ed13d7a7b14f669edd3dc27b94f649ed53dda7bc4f7c9efd3dd27c246fc7be8d3a15f222dc33a843303e2fffe9ed93dea7c34f829f113e027c54f8c9f253e427c74f949f313e5a7ce4f9a9f3d3e827d24fac9f453eba7da4fb69f4d3ec27dc4fb29f753efa7e04fce9f87fffa7e24fbc9f8d3f327e84fd29f913f2a7ea4fdc9fad3f627ed4fde9fc53f827f34fe89fc93faa7fc4ff69fe93fea80d514aa291454a8ab514ca29d45528a8515ea2b1456a8b0515ca2c9458a8b45166a2d945c27ff47027bf4d3c95f522e233b443483e5fffea2e545aa8ba516ea2ed45e28bd517ca30545fa8c35184a311462a8c0518ca31d46428ca519ea32546628cb519aa33946928d051aea345469a8d651b0a353fffa8d951bca36946da8d551bea37146ea8e051c6a38547228e751c4a39547428e951cca3a947628eb51e0a3d1477a8ed51e2a3cd47728f251eaa3d947ba8f851f2a3e947da8fe51f8a3fd480a8fd5200a409482a80246fe7becd3b95f322de33ac43383e35209fffd483a9035212a419484290a521ea42d486a90c521ca4414892913522aa451488a9185236a45948e29175234a47548ca921523ea47949029245244a499492ffff524ea48d49429295258a4a9495a92d525ca4c1498a92f526aa4c949b2933526ea4e549a29385276a4e949fa93c527aa5094a029415286a4f94a2a946528ea5114a529495298a5214a72950529aa52d4a7a80047047bf8d3b15f622e433b843503e6fffea5454a9295452a6a5554ab295852aea5694ada95c52b2a5754afa95e52c6a5914b1296552c0a5854b3a96652d0a5a94b4a96d52dca5b14b9a97152dea5c14b97fff52d6a5d54bb297452eea5e54bc297a52f8a5f94bda97d5300a5fd4c129845302a60d4c429855312a6194c3a98b5314a6314c6a98e531ea6414c8a9925328a6654c9a995532ca65d4cd29985336a6754cf2801470a7c04d3d15f922ea33c443683e9fffea67d4ce29a25340a6854d2a9a3534ca6a14d229a75352a6ad4d629aa535ca6b54d7a9b05364a6c54d9a9b55368a6dd4dc29b9536ca6e94de29bb537ca6fffffa9c05382a6f54e129c35388a7194e2a9c75396a7254e429d1539aa74d4e529cc53a4a7394ea29d0539ea7554ec29da53aea7594eca9de53baa7854ee29db53c4a78d4f029df53caa7994f5a9e453d4a79d4f627fe47007bf0d3c15f422e033b043403e453d1fffd4f4a9ee53daa7bd4f9a9f153e4a7c14faa9f753eca7d14fc29fa53f2a7f14ff29fb53fea8014feaa01540aa8095022a03540ea8195042a095418a829505ffff541aa8455072a0f5420a84950a2a13542aa85950baa185432a87150d2a20543ea86d50f2a215448a8755112a23544aa899513aa2a5456a8a55162a2d5460a8b951aaa285462a8c9517aa365466a8d151c280347067bfcd3d95f722e633bc43583e7546ffffd51caa3b547aa8f951e2a3f5480a8e9404aa435482a909522aa44548ca925523aa4f5490a92d5252a4e549aa9315282a5154a4a951529aa5654b2a95d52affff54b0a971402aa5a54b6a97552f2a5f54c0a9a1530aa6354c4a991534aa6554cca99d536aa6a54d6a9b15382a6e54dea9c5539aa7254eca9d153d2a7754f6a9e153e2a7954eaaa0153f2a7d54feaa05541280c47107c10d3e95fc22f033d043803ec5506aa195427fff551eaa1d5442a855518aa25546aa915514aa395482a8b5524aa4d54a2a95552eaa6154b2a995534aa6d54e2a9f5544aa8154eaaa85546aa7bfffaaa45542aa95554aaa75554aab5555aaac554caab95592ab15560aabd559aab55568aadd55b2abc5570aae955daab9557aaaf955faac25580ab05561aac4558aab19563aac85592ab29565aacd559cab45567a80647087c00d3e15f822e833c043603e855a9fffd5682ad255acab3156aaad855a6ab6556d2adb55aeab75570aade55b8ab7d5712ae455c0ab95571aae955d0ab9d5732aea55daabad5762aef55dcabc3fffaaf155e6abd157aaaf255ecabf157baaf855f4abe557dab0255faabf9581ab04561eabfd5832b015600ac15583ab085612ac31585ab0e5620ac295892b0d5622ac4d58a2b15562eac5958c2b195638ac7558da804470c7c08d3f15fa22ec33c843703eafffeac8558fab1a5640ac895922b1e564aac8d5932b28564eacad5962b2a565cacb5594ab2f5660accd5992b315668acd959aab3c566eace159d2b39567aacfd59dffff5680acf95a32b425682ad0d5a2ab475694ad115a42b4b5698ad255a6ab4e569ead415ab2b5156a6ad515a92b5556aead615acab5b56baad695ae2b5e56bead855b12b6056caad915b1ab6656ceada55b42807470e7c0cd3f95fb22ee33cc43783eb56ddfffd5b52b6b56d8adbd5b6ab7256e0add55b8ab7756e6add95bc2b7456f2adf15bd2b7d56f6ae015bfab7e5704ae0d5c0ab84570aae1d5c32b8b5712ae33fffab8a5710ae355c7ab8e5724ae515c82b97572aae655c9ab985736ae755cb2b915734ae895ce2b9e573eae855d1aba05748ae955d52ba9574caead5d3aba85758aeb55d72bb0576caebd5d8abb25768aecd5daa80847147c18d4015fe22f433d843903ee5771fffd5dcabba577caeed5dfabbc576eaf0d5e12bc05788af055deabc6578aaf215e4abc75798af415e5abce5794af355e92bcf57aaaf515ebabd657b2af455ed2bd857b8af815ef7fff57b6af7d5f0abdd57c4af8d5f2abe457d0af995f3abea57d2afad5f62bed57dcafc15f92bef57e8afcd5faabf657e2afdd5fcabf857f4aff95fe2c0157f6affd5feac005806b00960427f646e67bbcd3595e722c6337c42d83d7580eb013fffac055812b0196052c0d5818b0456092c0b581eb041609ac0e582ab05960bac1b5832b05160c2c1d5838b07d6122c1a583cb0896102c235842b095614ffff584cb0a16152c275856b0b56172c2c5860b0bd61b2c315868b0cd61c2c39586ab0c961bac3d5874b0f161dac3f587cb1016222c42588cb1056262c43588ab1256242c4d5894b12d623ac4e58a2b14962a280b471a7c24d40960122fa33e443a83f1fffeb171627ac5358acb14162bac5558bab1816312c5a58b6b17d630ac5e58c6b191632ac6658d0b1a9633ac6b58d2b1b1637ac6d58dcb1c56382c7458eab1c963bffff58e6b1d963d2c7958f0b20563f2c825906b1fd63dac845a50b2156462d295a56b2016432d2a5a58b4b5697ad2e5a60b4c5699ad355a68b4dd69b2d325a76b4e169cad3d5a7eb4e969e2d435a7cb501645280f47167c1cd4115ff22f633dc43983ef5a83fffd6a22d465a94b51d6a5ad4c5a8ab5096a42d515a9ab53d6a82d565aa6b5396a92d545ab0b5556abad5b5ab2b5696ae2d615abcb57d6b1ad605abab5956b17fff5accb59d6b22d6c5ad0b5bd6b82d6a5adab5c56b4ad725ae6b5d16b72d775aeab5f56bb2d815af0b5f16bd2d795afcb5ed6bfad805b06b6096c22d855b0eb6196c4ad885b14b63d6c5ad8c5b1cb641643a81047187c20d42160022f833e043a03f05b23fffd6c92d935b28b6556cbad965b32b66d6cd2d985b38b6756d02d9e5b3eb6896d1ada15b48b6956d3ada85b52b6996d5adac5b54b6c16d6adb45b62b6c96d72db3fffeb6e56daadb75b6cb6e16dd2dbc5b76b7056df2dbd5b7eb7096e1adc05b88b71d6e4adc65b8ab7296e7adcc5b9ab7396e5adc85ba4b7416ea2dd55ba6b7596ecadd75bb0b7716ed2ddb5bc4b77d644a80a471c7c28d41960222fc33e843b03f25bbab7796f07fff5bc6b7916f0ade55bccb7a56f3ade85bd8b7b96f5aded5bdeb7a96f82df45be2b7c96faadf75bf0b7e96fb2df95bf8b7f96feadfb5c00b7fffffae045c02b80d7012e075c12b8157042e065c20b83d7052e0e5c18b849705ae0d5c22b84d70a2e165c2eb86570d2e185c38b87d70dae215c40b8757132e225c46b8797142e245c56b89d712ae2c5c54b8a5644280e471e7c2cd43160322fe33ec43b83f3fffeb8b57172e305c5eb8c571c2e345c64b8cd71aae365c78b8e971cae3b5c7cb8fd71eae435c84b901720ae445c8ab91d7242e465c92b929726ae4b5c98b939727ae505ca3fffd7292e565ca6b95172aae585caeb96972e2e5b5cc0b97572fae615cbcb98d7312e655cceb9a57322e685cd8b9997352e6b5cdab9bd738ae6e5ce4b9c1739ae745cecb9dd73aae795cf8b9e1645a81247347c58d42960e2314341844103fe5cfbfffd6492e7a5cfcb9fd740ae825d00ba157422e865d06ba1d7462e885d14ba2d744ae905d1eba357472e915d24ba4d74b2e945d2aba5d74c2e9a5d32ba6d74fae9efffeb2357502e9c5d42ba8d7532ea55d44baad7522ea95d4ebaa17562eaa5d5ababd7582eb15d5cbacd7592eb45d6ebad975caeb55d74baed7602ebd5d82baf9761aeb85d84bb1575e2ec45d8cbb1d647281347307c50d43960c2310341044003fc5d90bb2bfffaecb5d98bb25766aed15d9cbb3d7692ed05daabb99769aed45daebb6576b2ed85db4bb6d76e2edd5dc4bb8176faee35dbcbb95773aee85dc8bba57752eebfffebbb1776aeef5ddcbbc1778aef25de6bbdd77a2ef65deabbe977c2efd5dfcbbe577daefc5e00bc0977faf015e0cbc1d7842f055e16bc11784af0a5e1cbc31786af115e1ebc4978a2f135e20bc59648281447207c30d441604230033f043c03f4fffebc5d78aaf185e36bc6578e2f1a5e3abc7978faf285e40bc857912f245e46bca97932f295e4ebcad7962f2f5e60bcc5796af2e5e64bcd179aaf365e66bce179bffff5e72bce979e2f3e5e76bcf57a02f415e84bcfd7a1af445e8cbd157a72f485e92bd317a5af515e9ebd297a6af545ea0bd497ac2f555eaebd4d7ab2f595eb4bd6d7ae2f5d5ebebd817b0af645ec4bd8d64a281147367c5cd48160f2316341c44183fffffebda17af2f665ecabdb17b3af6b5edcbdbd7b52f715ee0bdb57b9af725eeabde17bcaf745eeebde97bb2f7e5ef8bdf57bdaf805efebe0d7c0af845f04be197c3ffff5f10be257c52f855f18be357c92f8f5f20be397c8af975f26be617caaf945f2cbe697cfaf995f40be6d7d0afa35f3cbe757ce2fa25f4abe997d22fa75f50bea57d62faa5f56bebd7d82fae5f64bec5648a81f47387c60d4916102318342044204005f67fffd7da2fb65f6abedd7dcafba5f76bef17deafbe5f70befd7e12fc35f80bf057e22fc55f8ebf217e4afc65f94bf317e5afcd5f9cbf417e92fd15fa6bf53fffafd65faabf617ecafe35fb4bf757ebafdb5fb8bf7d7ef2fe15fc0bf897f2afe45fcebfa17f32fec5fd2bfb97f5afed5fdebfa97f82ff35fe4bfd17faaff65ff0bfe57fbaffc5ff4bff57fdafff6004bff964aa81747267c3cd459607230633fc43d83f76000c013fffb0056002c00d80330076014c025806b00b601ec021808b00e6018c04980ab0106028c05980c301c6034c06580bb0256036c08580eb01e603ec0818117fff6050c08d8123029604cc0ad815302c605cc09d818302f6062c0c981cb034605ac0dd81c30336076c0d981d303c607ac0fd81f30416080c11182130466086c11d822b0496094c139824304c6096c135649a822473c7c68d499612231c3428443040260a0c14d827ffff60a2c14982ab05860b4c15182cb05b60bac17982e306060bec191830b06260cec18d832b06660d0c1a5835b06f60d4c1b1836b06e60e0c1c583a7fff60e4c1cd83ab07660f0c1ed83eb07760f4c1f9840307c60fec215840b0826106c21d845b084610cc22184630896120c229848b08d611cc23d84930936128c25d84ab0966134c27184cb09d613cc261647a81c47447c78d4d16162324343844504066142c28ffffb0a7613ec28185230a9614ac2a185130aa614cc2b5855b0ae6158c2bd85830b16164c2d5859b0b46172c2d985c30bb616ec2f185d30c3617ec307fffb0c66180c2f986130c76188c325862b0ca6190c32d86630cf61a0c339866b0d161a4c34d86a30d561aec35986c30db61b2c38187130e461b4c6b9871b0e561ccc39d8d6b1af6360c6c58da31ac6366c3ad64ba81d47327c54d48960d2312341444083fd636ac6e3fffb1b76364c6f58db31b96374c6ed8de31be6380c6fd8e231c36382c7158e331c2638ec7218e5b1cc6392c7398e531cd63a2c73d8e831d263a8c74d8eb31d863affffd8eab1da63b2c77d8ee31db63bac7798f031e163c4c7958f231e363cec7998f4b1ea63d6c7a18f7b1ec63dcc7c18f6b1f263e2c7cd8fa31f563ecc7e98fbb1f863f2c7f98fdb1fc63fac38564b282047427c74d4a161523223434444840563fec803fffb204640ec809900b2056410c80d906b2096416c831903320f6414c84190a3212641cc845909b215642ec85990c321a6438c86d90cb221643ac87990fb222644ac88d913b220fffec899914b2246450c8b5915322c645cc8ad918b230645ec8e191932356466c8e591b3234646ec8e991db23c647ac8f9920323f6482c909921b244648ac919924324964aac37562ca7d546a27b34d2495c5228232f441c83b5648ffffd925324b6498c935929324e64a0c93d928b25464a6c96592b325864b8c97d92bb25a64b6c979930325d64c4c985931b26464cac999934326764d2c9abfffb26b64dac9b9937b26c64e2c9c9939b27464eac9d993c327064eec9e993cb28064f6c9f193eb27e6502ca11941b27f650aca09943b288650cca29945b28c651aca3d94832926522ca59949b28e652ac3a564c2821473a7c64d4a9611231a342444284016513fffd94bb2946530ca6594db29c6534ca7594f329f6544ca8d95032a46542ca95953b2a9654ccaa1955b2aa655ccac995632af6560cab5959b2b46562cad595b7fff656ecae595c32ba6576caf595e32c0657ccb0995fb2c16586cb1596232c6658ecb29965b2c965a0cb3596432ce6598cb45967b2d265a8cb4d96bb2d665b2cb6196eb2d565b4cb7196db2e165c0c3a164da81e473e7c6cd4b9613231e342c4438403fffecb8996f32e365becb99972b2e465d0cba5973b2ea65d6cbb197832ee65decbb5978b2f565e4cbcd97bb2f865eccbe997a32fb65f2cbf5980330165fccbf3fffb3026606cc11982b2ff660ecc19984330a6616cc3d9873309661acc41988b30c6624cc61989b314662ccc5d98ab319663ecc6998db3246638cc79990b31d6644cca5991b320664ecca199333256656c3b9651a82547467c7cd4b16172326343c44584076658a08ffffb32e6654cccd9993330665eccb599ab3346662ccdd99d33366672ccf199db33e6670cd0999fb346667acd019a0b343668acd1d9a433446692cd3ffffb34a669acd2d9a727f766a0cd4d9a6335166a8cd499ab335566aecd619ad335966b6cd719b0b35d66becd819af336366c4cd919b2b36666d6cdb59b4336a66cecda59b7b37266d8cdb99b9b37066e2c3a9650a82447407c70d4c161423203430444040466f5fffd9bab37666eecde59bc337466f6cdf99be337d66fece019c133836702ce119c43385670ece199c533916712ce2d9c7338c6728ce419c7b38d6724ce5d9ccffff672cce4d9cd33956730ce719d1339b673ece799ceb3a06742ce8d9d233a7674acea99d633a9674ccea19d5b3ad675ccec19d7b3b16764cecd9dc33b66768cef19dbb3b56772cee99deb3bb677ec3bd651282647487c80d4c9618232834404460408fffecef99e033c26786cf059e2b3c6678ecf119e4b3c86794cf2d9e6b3cc67a6cf399e8b3d0679ecf599e933d467aacf619ebb3d967b6cf699ee33df67bccf759f0b3e467c4cf83fffb3e767cacf8d9f333e867d4cfa59f6b3eb67d8cfc99fab3f167dccfbd9f833f367eccfd19fbb3f967f8cfe19fd33fd67f6cff99ffb4006802d009a01b404680ad01da04340a6818c3b164ea819472a7c44d469609230a340443e83f9fffed025a05b40e5940d035a07b4066820d049a0a3416682ad045a0bb41c6830d069a09b4196836d075a0f341f6840d085a113423684cd0a1a1534276848d095a15aca46853fffda17b42c685cd0c5a19342d6860d0cda1eb434686ad0dda1b34386874d0eda1f3439687ed105a1e34406886d111a23b4456884d131a23344b689ad121a253449689cd145a29345368aec3b5652a828474a7c84d4e9619232a34444468409fffed151a27b45068acd161a2ab45968b4d181a2eb45c68b6d179a2fb46568c4d191a33346868c2d19da34b46a68d6d18da36346e68dad1bda39347068e2d1cffffb47468ead1d9a3bb47a68f0d1e5a3e347b68fad1f9a43347f6900d205a4134846906d215a43b4896910d239a45b48c6914d235a48b492691ed24da4a34966920d25da4c349b692ad269a4f34996938c3c5653a82e47547c98d4d961e23343458449040e693ad27da507fff6942d289a51b4a4694ad2a1a5334a76954d2a5a5634ab695ad2b9a5834b16966d2d1a57b4b56970d2e9a5bb4b2696cd2eda5eb4bc6972d301a60b4bf697cd30bfffb4c46986d319a63b4c56992d321a65b4cf69a2d339a6634cd6994d349a6834d369a8d359a6ab4d969b0d369a6bb4dc69bad379a6fb4e069c6d395a7234e169c4d399a7434e969cec3c164d281647247c38d451606230433f843d03f6fffed3c1a7534ed69e2d3ada7734ec69ded3d9a7a34f369f0d3c9a7ab4fb69eed3e9a7cb4ff69f8d3f5a7f35026a00d405a82b5036a08d419a83b5086a14d42ffffb5096a18d435a8735106a1ed44da8ab5126a2cd445a8bb5146a30d471a8d351d6a36d479a8cb5216a3ed481a9135236a48d499a92b5296a4ed4a1a95352c6a5ad4bda95b5326a60d4cda9735346a6ac3c9653282b474e7c8cd4e161b232e344c447840b5950c3dda98b5396a6ffffda9c353a6a6cd4eda9e353d6a7ed4f9aa035426a82d50daa235456a8cd521aa3b5496a96d529aa6b5536a98d539aa7b5516aa0d559654ffff6aa8c3f1aa9355b6aaad55daac35596abad569aaf355c6ac2d57dab1b5656ac4d599ab235676ad4d5b1ab7b56d6ad2d5a1ab5b56e6ae2d5c1ab935746ae6d5d9abab5776af2d5f9abc357a6b00c3d56562829474c7c88d4f161a232c3448447040afffed5f187b357b6afed609abeb5876b0cd621ac5358b6b1ad639ac635956b1ed625ac835946c62d8c9ac8b6336c60d8d1b1b35936c6ad8ddb1c363e6c7ed8f7fffb64061e6d8e9b1cb63c6c76d909b20b6436c88d919b22b6476c92d921b25b64c6c9ed941b27364a6c9ad945b2936536ca8d95db2b36596cb4d961b2db6556cbad971b2fb6636cbcd989b3036666b24c3d1655a82c47507c90d50161c23303450448040c353ed991b32ffff6cced985b34b66a6cdad9a1b35b66f6cdcd9b1b38b6746ce0d9c9b39b6756cecd9e1b3bb67a6cf2d9f1b3db67d6cfeda01b41367e6d06da07fff9aa26d0ada35b42368a6d0cda1db4436896d18da3db45b6926d1cda41b4b36946d22da4db4c36976d32da55b4eb69a6d36da7db4f369c6d42da89b5036a76d48da8db52b6a66d54daa1b54b6ac6b2cc3e1657a82747527c94d50961d23323454448840dfffedab5b5736ab6d60dabdb5b36b56d64dacdb58b6b76d70dad1b6036b96d82dae9b5e36bb6d7adafdb5f36c56d88db0db6136ca6d90db19b63b6cc6d96db27fffb6ce6da0db35b67b6d46da4db45b6c36d36daadb65b6b36d76db8db69b7036de6db6db7db71b6dd6dc2db91b7136e66dcadb9db75b6e86dd4dba5b7636ef6de2dbb5b79b6ee6de0dbd5b7bb6f26b32c40d655282a47567c9cd51961f2336345c449840ffffec3e5b7b36f46df0dbf9b7cb6fa6df6dbf1b7eb6ff6e02dc01b81b7046e04dc15b8337086e16dc55b83b70a6e1adc39b84b70f6e18dc51b8837126e2cdc47fffb1026e30dc4db8bb71c6e32dc79b91371b6e3adc85b8d371f6e40dc8db9237256e4cdca1b94b7276e56dcb1b95372e6e5edcb5b98b7376e66dcc1b9937356e68dcd9b9c37396e74dcf1b9eb73b6b30c411658282f47587ca0d5216202338346044a0410fffedd05b9fb7426e7cdd0dba037456e88dd19ba3b7486e94dd25ba5b74c6e9add3dba737516ea0dd49ba9b7556ea8dd59bac375a6eb2dd6dbabb75c6ebadd7bfffb75f6ec0dd85bb1b7646ec4dd99bb437656ed6dd9dbb4b76c6ed4ddb9bb6b76f6ee2ddc1bb937746eeadde1bb9b7766ef4ddddbbcb77b6ef8ddf9bbeb7806efede05bc2b7826f08de2dbc1b7866b36c419656a82d475a7ca4d529621233a346444a84116f0ffffdbc637886f12de29bc6b78e6f1ede41bc8b7966f24de4dbca37986f2ade5dbcdb7996f34de75bce379f6f3cde81bd0b7a46f4ade89bd337a36f4edea7fffb7ab6f54dea1bd637ad6f5cdebdbd837b16f64decdbda37b56f6cdeddbdd37b96f70def5bdf37bf6f78df05bddb7c36f84df15be037c76f88df29be637c66f90df39be5b7d46f92df35be837cf6b2ec41d6572831475c7ca8d531622233c346844b04126fa5fffdbe8b7d36faadf65bebb7da6fb8df61beb37db6fbadf81bef37e26fbedf85bf237e36fccdf95bf3b7e86fd4dfa5bf5b7ed6fdedfc1bf8b7ec6fdcdfc9bfc37f4fffedfcdbfb37f56feedfedbfcb7fa6ff8dff9c01b7fd7000e01dc0137ff7002e019c04b80d7008e021c02b80b7014e03dc0c380c7020e039c08b8127026e051c0cb8157034e085c0b381b6b34c42d658a830475e7cacd539623233e346c44b841361fbfffdc0f381f703ae05dc103822704ae08dc0e3824704ce0a9c13b8287056e0b5c1638297060e0b9c18b832705ee0d1c19b8367070e0e5c1ab8377078e0effffb1087074e0f9c20383f707ae105c213843708ae111c2438467092e129c23b84c70a4e12dc28384d709ee139c29b85570ace145c2a385870aee169c2cb85e70b6e171c30b86070bee175c3138636b3ac3e965aa83647647cb8d5516262344347844d0416fffec415c33386870c8e1b9c32b86970cee1adc35386d70e8e1bdc36387070eee1c9c38b87370ece1e9c3db87570f0e1e5c3e387f7108e1f5c40387e7104e20ffffb10d7102e219c42b8877110e22dc44b88a7118e23dc4738907124e24dc4a3891712ce255c4cb88d712ee261c4d389f7138e26dc4eb89e7142e281c51b8a47144e295c5438a67152e29dc5538ab6b38c42965a283247607cb0d5416242340347044c04147158e2b5c577fff7164e2bdc5838b17168e2ddc59b8b8716ae2d9c5cb8bb7174e2f1c5f38bd7180e305c5fb8c27186e311c6338c8718ee325c65b8c57198e337fffb8ce719ee341c68b8d37194e351c6c38d271b2e355c6b38d771b6e375c6fb8da71b8e385c7038e471c6e3a1c7138de71cae399c73b8ea71dae3a5c7638eb71dee3b9c7838f171e4e3d1c7ab8fa6b3ec431659283347667cbcd5596272346347c44d8417fffee3d9c79b10e71f0d681c7bb8f971fce3edc7e3900720ae3fdc8239017204e419c85b8fd720ee425c81b908721ae429c86390e7220e43dc88b9127228e44ffffb915722ed689887b91a7236e465c8e3916723ee461c90b91d723ce481c913923724ce495c9239287254e4a5c93b92b7258e4b5c98b92e725ee4c9c983933726ee4d5c9cb9347276e4e1c9d393d6b46c425659a83447627cb4d5496252342347444c84157281fffdc9b393e727ee509ca239417286e519ca5b93c728ae51dca439497294e535ca6394f72a0e545ca7395272a8e54dcacb95672aee555cac395a72b6e57bfffb96072c2e571cb1b96572cee5a1cb1395d72cce591cb6396972d6e5bdcb5396e72eae5c9cb6b97072e6e5c5cba397872ece5e9cbbb97e72f2e5edcbeb97f7300e60dcc1397c7308e605cc2b9876b3cc44565ba83547767cdcd59962f2356349c451841f730cc379cc4ffff7316e635cc8b98c7314e63dcc739887326e641cc93994732ae659ccbb9997334e661ccdb99c7344e679cd0399f7346e685cd3b9a47350e675cd53110734ae6adcd639a9fffee6c1cd6b9ae734ce6bdcd8b9b27368e6ddcdb39b37378e6d5cdcb9b87374e6f9cddb9c1738ce6f5ce1b9c87380e72dce3b9bf7392e731ce139ce739ae729ce9b9d06ac0c37162c27d446a07b30d2415c4228032f041c03b4739ee745ad4b9d4fffee749cec39d573b4e759cebb9db73b8e779cecb9dd73d4e785cf139e373d0e77dcf239e973c0e795cf5b9ec73dae7b9cf7b9f073e4e7cdcfa39f1fffed6a9cfd39f873eae7ddcfcb9f673f8e7edcff39ff7402e7f5d003a057404e831d01ba0a7416e839d083a11741ae83dd0aba137424e851d0cba16742ee861d0dbab5743ce875d0d3a1c6b58c44d65c283747747cd8d59162e23543498451041efffeead1d0fbab67440eae5d5bbabd7570eae9d5fbabe7578eaedd61bac07582eb15d623ac67584eb25d63bac87596eb29d683acc759eeb35d6a3ad3759ceb49d6affff75aceb65d6d3add75b0eb6dd6f3ad775c2eb8dd703ae275c8eb7dd6e3ae575d6eba5d733ae775d0ebb5d783aea75dcebb1d77baf275e2ebd1d7bbaf875eaebe9d7cbaf675faebedd7e3a216b50c44965d283e47787ce0d5a1630235834a04520420fffeebfdd113b007602ec0dd813b077608ec15d833afe7610ec25d85bb0a7618ec3dd873b0d7620ec49d89bb14762eec45d8d3b167630ec65d8e3b1d7636ec7bfffbb227640e88dd8fbb217648ec8dd94bb25764ceca1d93bb2a7656ecb1d96bb2e765eecc1d98bb337664ecd5d9a3b38766cecfdd9d3b397676ecf5d9e3b3e7684ed01da33b417686ed15da3ba2c6b5ac45165ca83847687cc0d5616282348348044e04187690ed13fffbb49769eed31da53b4b769aed41da73b5176a4ed4ddaa3b5676b0ed6ddaabb5f76bced71dad3b5776baed81db2bb6176c4ed8ddb23b6676ceeda5db47fff76d6eda9db6bb6e76e0edbddb63b7376e2edd5dbbbb7976ecedc9dbc3b7a76e8edf9dbe3b7f7700ee09dbebb81770aee11dc1bb877710ee19dc4bb8e7714ee31dc5bb91771eee41dc6ba2d6b5cc455661a841477a7ce4d5a9631235a34a44528421745ffffddc93b957726ee51dcb3b99772eee61dcd3b9b773eee71dcf3ba07742ee89dd1bba4774cee95dd3bba87756eeb1dd73ba97754eebddd83bb1775aeecbfffba2e7768eed5dd9bbb67770eeddddd3bb97776eef1de03bbd7784ef05ddf3bc57786ef19de3bbc87794ef31de23bcd7792ef39de93bd1779eef59de9bbd077a8ef55de5bbd877aeef69decba306b5ec45965b283f47807cf0d5c1634236034b0454042477b8ef6ffffb5ab77baef79df03bdf77c4ef8ddf33be577c8efa5df43be777d4efaddf93bee77e0efb1dfb3bef77e6efc5df6bbf477eaeff5dfbbbf877f2efebfffb5b077f8efeddff3bff7800f009e033c01780af021e023c077818f035e04bc0b7814f039e07bc107824f045e09bc15782ef051e0c3c167832f06de0d3c1f7838f075e0f3c227840f085e11ba336b62c45d65da842477c7ce8d5b1632235c34a84530422784cf0a3fffbc247852f09de163c2a785ef0ade173c30785af0c5e19bc327868f0e1e1abc36787af0dde1f3c397876f0fde1d3c3c7882f101e213c49788af10de233c447895fffde263c4b789cf135e27bc4878a0f145e29bc5278a8f155e2b3c5878b2f175e2d3c5b78b8f179e2bbc5f78c8f199e303c6178caf189e31bc6a78d0f1b9e33bc6b78d8f1bde38ba366b68c46165ea839476a7cc4d569629234a348444e8419fffee8c5e383c6d78e4f1cde3bbc7578e8f1e1e3cbc7678f4f1f5e3f3c7f78f8f201e3dbc817908f235e413c83790af21de443c867912f229e473c8f7918f243fffba387924f245e4abc94792ef24de4e3c987948f265e4ebc967934f281e4dbca1793cf295e543ca27946f27de53bca67958f2a5e553cae7962f2ade593cb37968f2bde5abcb07974f2d9e5bba326b64c46565e2843477e7cecd5b9633235e34ac4538423fffef2e5e5c3cbd797cf2f1e5dbcbf7984f301e623cc67986f31de62bcc97982f329e643ccd7998f339e683cd27996f351e69bcd579acf345e6bbcd879b6f36bfffbcde79b2f375e6e3cdf79c0f389e70bce479c6f3a5e733ce579cef3a1e763cea79d6f3b5e783cef79e6f3b9e7abcf679e8f3c9e7bbcf879f2f405e7dbcfa79f8f3f5e7f3cff7a00f411e813a376b66c495662a84047847cf8d5d1636236434b845504267a06f415e833d087a12f41de853d0c7a1ef42ffffbd0d7a1cf451e8b3d117a24f441e8bbd157a32f46de8c3d1a7a44f479e8e3d1d7a40f47de923d267a46f495e90ffff7a50f4a9e95bd277a52f4b5e973d2c7a5ef4cde98bd347a60f4d9e9c3d377a64f4e5e9e3d3b7a74f4fdea03d3d7a7cf509ea0bd457a86f519ea23d477a9af525ea8bd4a7a90f52dea63a396b6ec469661284547827cf4d5c9635236234b445484256b6af539ea83d55fffef565eaa3d4f7aa4f559eac3d537ab4f56deae3d5d7abef585eb13d607ac6f591eaf3d667acaf59deb53d687adaf5bdeb5bd697ad8f5b9adc7fff7ae0f5c9eb8bd747af0f5cdebdbd7f7af4f5d5ebb3d7c7b00f5ddebf3d827b02f5f5ec33d847b06f61dec4bd8a7b0af631ec43d8d7b16f641ec73d8f7b22f649ec9bd957b28f659ecbba3a6b6cc491663a844478a7d04d5e9639236a34c44568429fffef661eccbd9c7b34f679ed03d9f7b3af689ed0bda87b4af68ded4bda77b4cf691ed53dab7b58f6b9ed6bdaf7b60f6c9ed9bdb77b62f6d9eda3db57b70f6e5edd3dbbfffef709edf3dbc7b7ef70dee03dc57b82f711ee33dc77b90f729ee4bdcb7b98f735ee83dce7ba6f73dee8bdd27ba8f755eebbdda7bb0f759eee3dd97bc4f76def23ddd7bbcf795ef0ba356b74c49d664a84647867cfcd5d9637236634bc45584277bccf7a9ef3ffff7bd2f7a1ef63deb7bdcf7cdef6bdef7be0f7c5efa3df67beaf7c9efc3df77bf2f7e9efe3dff7bfaf7edf003e027c08f831f043e037c0ef815f04ffff7c14f835f033e0e7c28f841f05be117c1ef849f09be157c2ef859f0d3e187c32f871f0ebe1b7c3cf885f12be207c3ef889f123e287c54f899f14be2b7c58f8b5f183e317c5cf8bdf193a3b6b76c499665a847479c7d28d631642237c34e845b0432fffeb311d1a3e337c68f8d9f1dbe357c6ef8e1f1cbe3c7c74f8f5f1fbe407c82f8f9f213e447c9cf931f25be507c9ef929f28be4d7ca4f951f29be597cb4f957fffacc6747af961f2b3e5b7caef91df9dbe5d7cb8f97df2f3e647cc2f989f9c3e607e78fce5f9f3f3a7e7efcf5fa13f417e86fd01fa23f467e8efd25fa8bf457e90fd2dfa53f4c7e9afd39f333a3c6b72c4ad664284847887d00d5e1638236834c04560428fffee799fa7bf527ea0fd55fab3f537ea8fd65fac3f5b7ebcfd5dfb03f5c7eb4fd85faebf647ebefd8dfb13f6c7ed2fdadfb2bf677edafd99fb7bf717ed0fdb9fb53f707ee4fdcffffbf7873cefdd9fba3f777efafdd5fbcbf7e7ef4fdf1fbfbf7b7f08fe09fc2bf837f00fe19fc43f8a7f02fe25fc63f917f0efe2dfc83f8e7f1afe3dfc93f937f28fe55f37ba246b42c46d64ca81547227c34d449605230233f443c83f56b7ec475fcb3f99fffed6f1fcc3f977f38fe69fcdbf9d7f3cfe7dfd03fa37f42fe89fd23fa97f4cfeadfd3bfa57f50fea9fd7bfac7f5afeb9fd9bfb07f62fed7fffb1286b84fec9fdb35bd7f68feddfdc3fba7f76fee5fde3fbd7f80fef9fe23fbf7f82ff15fe1bfc27f94ff19fe4bfc77f98ff21fe7bfd77f9cff2dfe9bfd27f9aff45fe83fd57facff61f36ba3e6b80c479666a84b478e7d0cd5f963b236e34cc457842b747ffffdf363e717fb6ff69fea3fd97fc4ff79feebfdc7fbeff81ff0bfe37fcaff9dff23fea7fccffa1ff6bff17fd6ffa5ff83fee7fe4ffb1ffa3fef7fe6ffddffaffff7480f9c1ffb3ffa7ff0f90dffcbffb7ff8fff5fff3fff8001000a000c0038009001a004c0058011001e005400e80210032005c00d8023003e00940138029005e00b401a8031006df373a426b7cc4b96652849478c7d08d5f163a236c34c8457042a802b0067fffbe73803b007201340258043007a010401f8045008e013c02880550092014c02b805d00b6016402f806100c6019c034806500e201ac039807500dbfffbe72806f010e01e403b807f00f6022c040807d010602140468089011e025c04880930132025404d809d013e029405080a3014e02a405680ab015e02c405980b5017202ec05e80bf016df3aba416b88c4a5667284e47947d18d61163e237434d8459042e80c1fffe030c06380cd0192031406880cb019e034c06b80d501b6036406f80dd01c2038c07280e701d203ac07680ef01ea03c407e80f301ee03e407f810101f7fffc0858103022604140838109021a045c08d811502220484087811d0232048c08f81250252049c097812d026204cc0958135027204dc09d813f028604f40a281410292051c0a5814f02a9f3b3a436b96c4b1669a84f47967d1cd61963f237634dc459842f814d02a2055ffff815902b6054c0ae816302be05a40b2816f02c2059c0b8816b02e605b40bc8177030e05f40ba817b02fe06140c681810306063c0c4818b032206640ca81930343fffc0cb819d034a068c0d3819b037206ac0d4819f035e06b40d881bf036e070c0d981bb038a06d40e781c1037a07340e881d30392071c0eb81d503b2072c0ed81dd03c1f3d3a266b48c47d64e281847287c40d4616082308340043e03f8744ae911ae57fff7cf6f89e07940f17ce903ce077c0f481eb03da07bc0f981f103ea07f40fc81f7040207ec101820b041a07fc1028207041e082410982110431d22b5cdfffef9f5d13be777cf1042a085c10d822104460874112821f044e08b41158229046608bc11b8231048208e4124823f046a08ec11e8245048e092c126824f04b6094c121825104b1f3cba466b98c4b5666284c47907d10d60163c237034d0458042cffff04ae095412e826304be09a4133826104d609b4137827304ee09ec138827504f2099413e827f050e0a0c1448281050a0a3c146828b05220a4c14a829b052ffffc14e8299053e0a8c15082a505560a9c15482ad056a0abc15d82b905660adc15882bd05860afc16382c505920b0416782cb059a0b5416982d105b60b5c16c82dd05be0b8c17082e705d5f3e3a4e6b9cc4a9668284d47927d14d60963d237234d4458842dfffef9fa0b9417682e905de0bc417c82f305fe0bd417d830105ee0bf41818307060a0c24185830d061e0c4418a831906260c5c18e832506360cb418f83230663fffbe7f832106520c9c19c832b065e0ccc19b833b067a0cfc1a08343068a0d1c1a7834906aa0d2c1ad8353069a0d5c1b0835106c60d641af836506ba0d9c1b4836b06e20db41bc837506fdf41ba526ba2c4c966a285047987d20d621640237834e045a0430ffff06f5f4041b98376d7420dbc1c38381071a0e141be838f07060e2c1ca8391072e0e241c98399073a0e841cd839f07460eb41d283ab075e0ea41d383b10765ae93e87ffff07720ed41db83bd07760f041df83c5078e0f2c1e483d107860f341e783dd07a60f541eb83db07b20f7c1f083e307ca0f9c1f483eb07da0fbc1f883f307ea0ff41fc83fb07fdf40ba556ba6c4bd667a84a479a7d24d629641237a34e445a84316b8ae91e1017fff84010806101c1fb84090816103420784110826105c20a841d0832108420d841f084610ac2128427085a10a42178439086610d421b84310883fffba50843ed70e10f421d8443088a112c2268451088e113c224845308aa115c22d845908ba118c232846108be119c235846908da11bc238847308f211d423b847f08fa120423d84830909f413a516b9ec4c1668a85247a07d30d641644238034f045c0434ffff090e1223de0848f091612442498495091a125c24c849b093a128c24f84a50942129c25584a9095e12b425984b5097e12dc25884b9097612f426184cb09a21303e8484c5098e136c26f84c909a61354266ffff09ae136427284dd09c6139c27484ed09d613c427a84ef09e6138427c84fb0a0213f427b84ff0a06141c282850f0a12142c2868515099def1b95f69b6c1595e9a74f4596791cce1953f217630dc3d9832f7d1dfffd669428885170a36147429285270a56146428f852d0a5214bc29085230a6214cc29b85390a7614d429e853f0a8e15042a285490a96150c2a9854d0a9df47ffff59ab0aa215742aa85570ab2159c2ad85610ac6157c2b485650ada15ac2b785710aee15cc2bc857d0af616242c185750afe16342c085850b0e16742c8858b0b1e164c2d085950b31f483a546baac4c566b285447a27d34d649645238234f445c8435859f0b53fffc2d585ad0b6216e42d185b30b6a16942d785bb0b6e169c2df85c30b9216f42e285c70b9e17042ee85cd0baa172c2e985e10ba217942eb85d90bb7fffc2f185df0bce17a42f585ed0bde17dc2fc86010be617c42fd85fd0bfe180c30286070bea1824305860f0c1a184430986270c36185431286190c521de4317877b0efa1e143c0877f0c61f42ba4f6ba8c4cd66ba853479e7d2cd639643237e34ec45b8433fffee94e1e1c3c486370f061e343c587a10f221e3c3cc87930f2a1e5c3ce87a70f461e6c3d487a50f5a1e7c3d587bd0f5e1ecc3d887c10f8e1edc3df87c50f91d2bffff862b0f861ed43e587d50f9a1f443e987d70f9e1f743f187db0fb21f7c3f087e50fda1f9c3f487eb0fe21fbc3f987f70fea1fe43fd88051012200440188071016203440788110c65f493a5d6bb0c4d166ca85147ba7d64d6a9651239a35244628441ffff0c69f48c40a863f1026205c40c88231036207c40e88291042209c4168825106220d44158833105e20f4428883b108a20e441b884b107e211c4268849109ffffbe9388530c76217430b885910ae216c433885510be2194436886110c621ac434887110de21ec439887510ee21f443c888110fe222c444888f1106223444a88911126225c44c889b0c71f4a3a566bacc4d5673286147bc7d68d6b1652239c35284630442862cd75e227432188a5fffe227c45088a71156228c45688af115222c445988b5116e22e445d88bd118222fc46188c5118e233446988d111b6235446788d711bbfffb5d9864511d6190446c88e711c6238446f88e911da239447788fb11e223d447988f711fe242447e890311f22414480890b120e244448b8913122a246448e891b123e248449189270c79f4bba596bb4c4e1672a85547be7d6cd6b9653239e352c46384437d2bfffe24943238655125224ac327892d125e24c449b8933126a24ec49c893d127e25144a18949128225344a5895512ba253c4a3895912ae256c4af896112c6192c324fffefa62196c4b3896912d625b44b7897312ca25ec4b8897712ea25e44bf8981130625f44c38985131626444c4898d131e264c4ce89a5133e26644cd89a1134626a44d389ab0c99f4cba586bb6c4d966c285647a47d38d651646238434f845d0436ffff1365aee44d789b5135a144bdfe89b1137226ec4de89bf138226dc4e189cb138a27244e389d3139e27344e889d513be275c4ee89e313ca27844f389eb13e3fffc4f9865113d9ad2c4f489f913ee27d3e9a89ef13f627f45018a0113fe283c5048a07140a282c5068a151436284c5088a17145628645108a251446289c5148a2d146e28c45178a330cd1f443a5a6bbac4e9672286047b87d60d6a1650239835204620440fffec3f987fb11c6276c48189bb13c627ac4e589f313f6290c5018a3b14d628cc5298a5b1526292c5318a7314f62a6c5418abb15162a8c5a58ab315862d4c557fffb16862b2c505890b0fb61bec2f584db07960aec0d5809aff15f9ebeb57c5af695e8ebc95781aee15d7eba7573dae595c6eb8556f9add15b5eb6356b5ad498a35147628e451f8a470cd5f4e3a5e6bdec5ad684286248007df0d7c167423e035b04740464ffff1479f4f45218a41149e29245228a4b149a294c52b8a5114b6295452f8a6514b229745368a6714d629bc5398a7514e229a453b8a7914fa29ec5408a7f1505f4fc5428a89fffe2a1c5488a8b151a2a3c5498a9515522a5c54e8a99153e2a6c5568aa315422abc5558ab915622aec55a8ac315662af455b8ac1157e2b145648acf158e2b2c5668ad30cd9f4b3a496b82c50965f283a476c7cc8d57162a234c348844f041a8ad1fffe19c456b8ad515be2b6c5708ae315ba2b645728ae715e62bc457c8aef15da2bd457d8afd16022bdc5838b0515fe2c245818b1116162c545868b0f1627fffc3378b1716322c7458f8b1b16462c845948b2b164e2c945988b3316722cdc59a8b3b16862d0459e8b49168a2cfc5a38b4d16962d3c5a88b5716aa2d745ac8b5316be2d845ad8b650ce9f50ba5f6be4c5b9673a86647c47d78d6d165623a43538465044662bb0ce7fffc33c8b630cee2d9c5b48b6b16da2dd45bb8b6f16f62dfc5bc8b8116fa2e145c18b8b17222e345c38b9317322e245cb8b8f17362e545d18b9d173ffffc33e62b50cf62e845d38ba90b2e2eac5d28baf175a2eec5df8bb3177a2f145e08bb117862f2c5dc8bcf17a22f1c5e68bc917aa2f4c5eb8bd917c22f6c5ee8bdf17c62f945f58bed0d05f4eba5b6bdcc629675288247fc7de8d7b167223dc35a847304628687fffe2fa433f8be717de2fc45fa8bf317fa2fdc5ff8c03180e30146008c09181a302c6078c1b182e30446098c15183e307460c8c27184230946158c311853fffc3428689185a310c6198c39186e30d46118c41188e31146278c4918a2314c6258c4d18aa315c62e8c5918b6318462f8c6318d231946338c6b18da31bc6388c7518f231cc63b8c7f0d01f503a936c1ec62d683a88347fe7decd7b967323de35ac473846374b9fffe321c63d8c7d191232146468c8f1916324464b8c95193a324c64f8c99193632946508ca31952329c6558caf196232d465c8cb3197632fc65e8ccb1999d307fff8cad196e330c6688ccf198233246698cd519ae336466d8cdd19c2339466f8ce719c633b46758cf119ee33bc6748cf319ea33e467d8d0519fa344c6818cff1a02343468b8d070d15f533a666bd8c5b5674a86347c27d74d6c965523a235344648445ffff0669d0246178d1b1a1e344461d8d1d1a5634546918d211a4a34646938d1f1a6234a46968d331a7234bc69a8d371a7e34ec6a08d3d1a8635146a48d511a96356ffff8d471ab23573a068d531aae357c6b08d551ac635946b48d731ade18746bb8d671ad635b46b88d791aea361c6bf8d7b1b0a36046c18d8d1b3236546d18d971b42367c6cd8da50d19f58ba726bbcc5b1674286447c07d70d6c165423a035304640444ffff1b4e3673e468da91b5a36bc6d58db11b6636dc6da8db91b7636fc6de8dc31b82371c6e58dc91b8a37646ee8dcf1bb637446ef8de11bc637ac6f38de91be5f247fff8ded1bde37946fa8df91be237dc8439081211e42348419089210a42548458dfb2122425c84990a12132426c84e909f2156428c85290b1214e42a486390af215a42cc8678dfd0d31f52ba756becc5c9677286547cc7d88d6f165a23ac3548467044affff216df53c85d8e03216a431486590c9219a434486a90d721a6436486e90db21be438c87390e121d243ac87290ef21da43d487890f321fe43dc87c90fb2233fffbeb28e01221a443c88591132222446c8849117223e445488e9121224644948949127225a44e48959133225e44d489b9131227a44ec89f914f228645348aa915122a6455c8ac8dff0d1df5a3a646c24c639683288648047df8d7d167623e435b84750466ffff0d22381c704915b1c0a45748af916122c6459c8b2916b22e645c48b4917722da45bc8be917522f645e48bf9183230246448c99195234646748cc919f2337fffc3588e0d230e382c8cb91a51c1e46848d791a7235a46c48d591b3235246dc8dd91c1236a46fc8dc91bd2386471c8ea91c523b6472c8e49185228243f485c91e323ba475c8f08e1d0d69f51ba926c1cc641686288848087e00d7e167823e835c047604687cd6f9a9f34be68fffefa29f32be867cc6fa89f553e9b7d52fab1f583eb97d6efad5f59beb67d74faf5f5dbeb87d78fb05f5f3ebf7da4fb09f69bec37d88fb5bfffbed47daafb21f523e897ccef915f11be017bbef6f5ecdbd797aaef4d5e89bcf1799ef2b5e45bc69788ef095e01bbe1777eee75dbdbb59766eec55d79bad191f523be47948ec8e1f0d59f6cba706bdac631684a88448027df4d7c967523e235b4474846574e2e9d3fffbeab7d811c2a374c7107d8d23d638948f391ed23d247cc8f791f123ee47e48fd91ff240e47f4901920b24024814904920d243a483c90d921f2431d4a7fff74c4fb1df6c3e8b8e232442389c7148e3124464894913922b245a48cc9149239246248dc9179235249648ec91f9241248648f4922924724924934927925324a249749308e2b0d71f6dba736be2c5bd675a86747c67d7cd6d965723a6353c4658447fffeea55f6d43298e2f1c5a38cc92f926324d249ac932926724e249b493b926f24e649f493c9275250249ec93f9283251e4a14944928725224a2c94692972527fffba768e36fb5e1a4c71a8e3b25424a9c95492ad252a4a8c95292ab25624abc95992b525724aec95e92b7257e4b0c96692c525824b1c96492cf25a64b5c96c92cb25a24b6c9728e3d0d65f6e3a996c22c635686a889480a7e04d7e967923ea35c44768469fffeb369f6f46be7dc11b12363c6c57dbb25aa4b9c97492f325d64bb497e92f125de4bdc97f92f925ea4bec980930526064c24989930b260e4c44986930f26556853edffffefb25f56c71c8e3f263638447219315262e4c7498c9329265a4cbc98f933126724ccc99a933726764cfc99e9341268e4d149a1934d269e4d249a5935326ae4d649a88e410d5df70ba616bbec57166e285847a87d40d6616482388350045e0438fffee712166be498e4726aa39149af936326ba4d6c9b9936d26de4dc49ba936126f24ddc9be938326fe4e049c3938b26f64e349c29391271e4e5c9cc9393272a1adffff7dc51c96393c9cd939ce7164e249cf93a127464e9c9d293b1277a4ee49da93b3277e4edc9e093c9278a4f3c9dd93c3278e4f2c9e893cd27b24f549e993d727ba66249ed8e510d79f723a776be6c5cd677a86b47ce7d8cd6f965b23ae354c467844bffff0d7e385c7308e131b9a393472a8e5b1cca399c7248e631cd239b47378e6b1ce639c473b8e7b1cea39e473e8e7f1d023a1c7458e831d123a347428e911d2a1b17fff8e8f1d323a4c74d8e9d1d2e394c70d8dd71b26353c6858cc7190630fc5fd8bb716e62cbc5758aa714c6287c4ed899712a6243c465888710861ffc3dd93df27c64f9c9f08ea30d81f71ba806be0c5e167a286a47d87da0d72166023b8356046a04507dcbfffdaf0474f8ea527ca3a9c9f493f727ea4fec9fc940727fa4ffca0094052806503ca05940d28125054a0894192826507ca0d942133166634cc8999334263aa3ef5fffed71a3ab47589417284e508ca0e9429285a50aca1c9441287650fca1e94252886511ca22944b2892513ca289455331e6854d0b9a5734325134ccd945728a6688ca2d8eab0d75f743a636bc4c57d66da85747a67d3cd659647238634fc45d8437ffff0d923acc3658eb528ba3ae4a2c945f28ca5184a31946728d251b4a35947d28e251fca379483290a51cca469481290e5224a47948b2922525ca4994952937fffc36186c71d763abc75b9499293a528ca4f94a5294252a4a5694af296252cca5394c1298652aca6394b7296a532ca6694c5299e535ca6494d129b2536ca6994dd29aa6844a708ebf0d99f8b3a976c26c63d685a88748067dfcd7d967723e635bc475846786970df3fffc76094e529be539ca7694e929c653bca7594f129e653d4a7c950529ee53eca8395092a1a543ca8a950b2a22544ca8e9a1b34aa6964d4f9a5d35321b57fff8ec70d2a5464a8d95172a42548ca9295312a5e549ca8f95292a5654b4a9a95332a6e54e4a9e9a9b2a7e54ecaa4954b353a6a84d2d9a5f344e5534ccf95572a9e6abcaac8ec30de1f7bba786be8c5c1676286847c87d80d6e165823a8354046604488ecb1d7bfffc7678ec52aa2554caaa955d2ab6558cab0955f2ada559cab295692ade55acab895752aee55ccabc957b2afe55f4ac095832b1e5634aca95912b33fffc7668ec91da63b44acb95932b365674acf95a92b4256acad195a52b5a56bcad395b12b6a56ccadb95b92b7a56ecadf95c12ba65714aec95d5332a571cccb999d333271d4aeb8ed50e75f7a3a9b6c20c64d687a88b480e7e0cd7f967b23ee35cc477846bfffea1c2577432b7d9b2bc6576ccd399a12ba2668ccd599a5335266b4cd899bb335e66e4cd999b7337a6704ce799bf33a6670cce899d9339a8a5d16c99d533ad442ffff95defb321a6caf095e52bd2676ccef99dd33c26794cf199e733d267d4cf599ef33da67c4cf999f733fa67fcd0199fb3402687cd029a21340e6874d129a2f34526a8caf38ed70de5f7b3a7b6bf6c5dd679a86f47d67d9cd71965f23b6355c469844f7d8bfffe1a747b895c32be23ba4af59a2b2bde68ccd1a9a37347668c4d169a39348268fcd219a45348e6994d309a4b34c669a4d249a6b34ce8a44d549a7334da1bd7fff95f6fb2a3bac76f95f92bea57b4d3a9a7134ee69ecd379a8334f269f4d439a7f35126a34d479aa735166a14d529aad356e6aad14a9ab335626ad514c9ab9453a6aecaf98eed0df5f7d3a7f6beec5e967b287247dc7da8d73166223bc356846b0452fffed60e580477763231de257f4b0296192bfe580cb0d9abf357a6b0cb0a9ac935826b34d639acb359e6b44d6f9ad335c66b74d709ae535ce6bbcd749aed35d7fffc77962b72c2e3bd3581961d2bf65894b0f96212c466bccd789afd2c4e6be4d7a9af735fe6c1cd809b03360a6c3cd859afb36226c4cd8a9b0d36466c5cd909b2545b66ca4b148ef70dfdf8bba966c28c649687288a480c7e08d7f167a23ec35c8477046a7df9fffe58ccb169b2b364e6cd4d969b2f36626cccb179b39367a6cecd9b9b3f36a26d0cda29b4936826d1cda59b4f36aa6d94db49b5336b26d6cdb39b7536dbfffbef896312c5658d4dab9b6b36de6ddcdbd9b7136e66de4dbe9b8736fe6e14dc09b8337166e24dcc9c77372a6e34dc79b9b36be6c6cd6b9a93349e682cce39baf45aa6e7cb1b8ef90e69f8c3a9e6c2ac659689288e48147e18d81167e23f435d8479046efffee995d24477e7d9d1df63c1472b96392c7e5984b2c9b93372e6ea4dd59bb137466e74ddc9bad37666ed4de09bb7377a6eecddf9bc5378e6f2cde69bc9379df8cffff74cee92a3c0c780965b2cbe3cc4796963b2cba6f0cde89bd937b66f4cdeb9bdd37c66f9cdef9bef37c26fd4df99bed37e26fe4dfb9bfb38026ff4e029c0745c26ffcb338f410e01f7eba796beac5c5676a86947ca7d84d6e965923aa3544466844996653813fffcb348f2f3822700ce069c15383e702ce099c0f38367084e129c23382e709ce0e9c2b387670c4e1a9c33386e70e518ea29b463270f516e9c3f463ffffcb358f332cda7104e219c45389a712ce239c4f38927144e2c9c5538b6715ce319c7b391271f4e3c9c8138fe720ce429c8745be8c851d19c8f46368b5d1499c8b46467234b318f350e6df8d3a986c2cc66168a289048187e20d82168023f835e047a0470ffff1e6e1964b38966f2cf259d3ea89c9139267264e4b9c9d393e7254e519c9b398a72b4e529ca7395272ace579cb3397272ed1aea36146be8d8d1b4a3a74749f8dcb5386cf2d3bfffc79d9cc72d465a84e5e9cc3397e7304e649ccd399e7344e6c9cd53996734ce6e9cd74542736ce6f9ce347428ea51d5a36546528b955ccabe3475a73bcb528f390cb9f57ba286b4ec48d64fa81b472e7c4cd47960b230e340c43f83fbffff0dee3cf4b5496771eea5a7cb5596ad39ce73b4e749ceb39e27384e7b9cf339fa73fce819d053a027424e859d0d46da741d192a3e747628fa51f2a3ed485e1ce7fff8f3f2d5e5ac477f96b32d6e744ce879d1d2d6a7444e8a9d173a367464e8f9d253a46749ce909d2b3a5a74bd1f89d3347de8fad1d9a36f46568b9d1519d35485674dcb5f8f450e05f7cba7e6bf4c5d9679286e47d47d98d71165e23b43558469044effff1e861b5c7bd96bb2d7a5b04e989d3b3a867514ea39d493a967534ea09d513a9e755cea99d553ab2757ceb0a42948727575216a367486690c529ea43549625b0c7beffff0d3e756c78396b92dc2758ceb29d673ad675a4eb79d753ae675dcebc9d853af67634ec59d7f3b0e92cd25b9d8f48768fed1dba373465e8bad153ab9b4a727624b638f730da1f73ba686bc2c57966f285a47ac7d48d67164a238c350845f043afffee81e5b94b7196cb1e165bacb799d953b22765cec99d993b3a7684ecd9da53b46767ced39dab3b5290fced6a47f47ea76bd23ca47748ea91cd238a46f48da3d34b6674d52dce5bc7fff96e92dde76dcee99db33b6a76e4edd9dc33b7a772ceeb9dcd3b92773cee89ddd4a7e92d525c9dd948828ff51dca37546628bb5154abdd48fa7754b768f090c45f46ba096b0ac40563ea7f946ea7bc4d3695e922ca338442e83d9fffed85dd14c76c942f2c0e582cb24963d2c8a590cb20964d2cfa59ccb3d967f2dee5a04b4196fb2e565a1cb7c96fd2e4a5c9cb9997292e5a5eccb9c97af2e5ffffb5fc8f772e61d15cb9a973d2eda5cdcb7f96c52d12591cb0495c92b0a5504a7e94b928ea50c49f593a926ca4c8496e929924aa48448e69189228a440485eac2149ea776cb9d8f870e8df903a9a6c30c651688288c48107e10d80167c23f035d0478046cffff0e1e3de472c97692ee2778cbbd9ddf3bc277a4ef69deb3bce7794ef79df13bf28fdd25da485498692f527da4c14a769a3527bab9d4a96b09d5cfabe757461cf7fff976b2ede397c7899dfb2ef277ccf009df73bfa7834f039e133bfe8ccd1559e154776783d177a3774a86943d264a48748868ffd611abdf5852af855d0ac2b4d2e7884bc08f830e0df7dba7a6bf0c5d1678286c47d07d90d70165c23b03550468044cfffefc025dd437e97732efa7844f0b9e193c3a788cf0d9e2f3c3e7894f149e2d3c4e78acf18a4cb49fe920cf1fa5074a0a78dd27ca50b49fa95052a2a57f4a91f8f7fff9e410d4278d4bc6977f2f1e78f4f199e3b3c8a790cf289e473c96795cf2ea54f3cb28bc51bca4014a8e940d25fa47b486e8fcd1d7a36b464e8b8d14fac654afa794cbd88f810e09f7f3a7c6bfcc5ed67ba87347de7dacd73966323be356c46b8453ffff2e925d0cb9f9e551eaa5d04ba39e5b3cbe7994f309e6b3cc6799cf369e693ce28dc4f3aa5534a02931cf39a5854aa2960d2c0a5874b1696352e2a5c34b83fffcb678fb72f0e5e44ba597b53cde79e4f3b9e7f3d0a7a1d1749e7b3d027a0d179a68f3d128df51fca5894aae9435267a48b488e900d1dfa37b466e8bdd157ac6f4b927a2cbc28f470e85f8eba9c6c36c65d689a88f48167e1cd81967f23f635dc479846f97773d1ffffcbc19e993d2a7a5cf4d9e9d3d427a7cf51a5c73d4e966d2cb9edb4b1e97352e5a5cf4d229a652eca6954d369a4d34eaca958d6b2bd633acef59dbfffcbdb97bb3d4a7ab4f589ea93d5e7aacf5ca2f53db27accf74a3c146729015158a69f480e8e0d2eba59d4ab29455268a48d4892b1a5655ac73584aafad5d3ad7d4d4a7d84bd68fb90e7df8fbaa26c38c66968b2892481c7e28d83168223fc35e847b0472fffeea7e5a2c7dd96852c9e5a44edf9eb53d765a34f5f9ebd3d927b94f6fa2b33dc27b8cf6e9eeb3dda8adcf77a2a53e3a7b9d156ac2f57cab4dd656ac6d5963fffba838fc12c965ee4bdf97bd2f127194f639ef13de67bdcf7a9ecb3df27bfcf819f0145f67bf51c3a4813e427c7d15dad794816b3c565aac71585aafa55d2acb34da27c94ba68fbf0e81f8e3aa46c34c67168c289448207e30d841684240035f047c0474ffff0d45b1047869eb6fb9a3c54788960d2f825a54be69d713d867c8cf95a2ff3e4e7ca4f629f33466a8cecf97a32d467eb2dd679acf559f6b4cd6bbad755a73fffb5ff7ddd0e1a3d247de97c32e023e2cf8697c52f167cb4f9a9f393e768cf4f989fa545f27cdd1c0a4893eca8ad5204ad875a6ab3e565dac775866afbd5d5adff4d4e7d8cbe58fb50e89f90ba9d6c32c655688a88d48127e14d80967d23f235d4478846dffff1f863fe49f696d92ca25a3cb6496d52dea5b4cb81970b2e0a5c1cb86974f2e1e5d5cba297152ea65e4cbac975b2f2a5f1cbe897cf2f925f4cba897d72faa3d47fff8fc72fc660e4bf997dd2f325d7cb8496d72d36595cb0995cf2b16551ca8194bf28f650dc9f993af26d64c9c971929f24b6485c8e9918f2296441c861ae014d5681ccc3c8fc50e11f7fba816bfac5e567aa87147da7da4d72966123ba356446a84518ffd3e7bfffcfb49f673f4e7d14fd59f433fd2944d2eda6d54ba29b4d351a6d94dce9b8536ba6db4fc69f9d3f0acff4fcab4fd6e2acf75a76b6fd6bfadbb5a623dfffff9f413e8e7d3cfaa9f51488a8ef4fb6a4cd481e94452c9a6494bba9aa536ea6ef52f2981536fa7154aaab81d374ad7b5a7ab3f565cac755862afb55d4adb94fe27fb4bfc8ffb0e15f80ba7d6bf2c5d5678a86d47d27d94d70965d23b23554468844d96dffffdd414b8996932f365e5cbce971b2f3e5e94bec97f52ff66004bf897f72ffe602cc1a97fd30066014c0698073012603cc1d9837307a60fcc3f98433101d507fff981330fa612cc0b97db2f425d54b8896dd2d325954b0895cd2b125514a8094bd28f250d49f893ad26d24c94970929d24b248548e8918d22924414860ae054eb27facc208fff0e21f81ba846c00c5f167c287447e07db0d74166423c0357046c0454ffff0e91f9147c29f6f3ed6400cbef9f793ee67dc4fd4a3cb40e28f1d1e2a37f4d5a9bc52cca6eb4b2a9cad1daa6e34e4a9c8d390a71f4e3a9c6d38ca7174f3bfffc78c7dd31f121b74c239f7d4fd27fbd0169ff1504a9cb53f5a0754eba9c9d372a6a14c9a98252eaa5914a9a9425262a495487a90351e4a38546828bf515cad834f4281e4c8e90010e95f91baa16c3ac66568aa891481a7e24d82968123fa35e447a84718667fffe71bc3309c6b38d2719cfbb9f0b38c2717cc229f5b3ea67dd4fbd9c533f027dfd0179f933f0a7ebcfd99fb73f6a80dd01c9fbb3f5a81dd05ca0b7416a823438a86d9320bfffd03ea0bb410280ccffa9fb13f127d24f829ec13cfa78e4efa9db13ada74a4e729ca138ba7064dea9b91369a6c24d629a81347a67e4cdaad814fda83fcc248f4b0cbdf573a2a6b4cc48964f281a472c7c48d47160a230c340843f03faffff0dbe3d3c7af9efafc223f24bf09811302a6134f849e033e0e7c3d15ea4d345967c5d26ca4d5491e935cf88ad415b7ab71d6e0adc35c92b80d705adfd5c11f937fff86db1f963d4cc4197e5309e3e4cfc3987b3f727fcd03da6074c969ca507ca79f4eb6840d413a7ef427ab8456e4ad855a86b40565eac79586aafc55d6ae4150d282fcc80900d0e2df813a8a6c0cc60967f287a47ec7dc8d77166a23cc358846f045affff1f226214c5f98874c9e7f14369a30f460299452e9a5df4ca6995532ca65b4cae9975332a6634cc2997d6c4ae435ca2b72d722ae8f5c8eba2d744ae875d0a1d34c81ffff311a614c7c6a343472e8f0d126a491483e912d3faa51749b69cbd376a6af4ab6924d2f0a59f5c96b83d6e6ad915a9ab425662ac81587aafe55daae914cce83ecc5e8fcd0dc1f75ba696bc6c58566ea85947aa7d44d669649238a350445e84397dd5fffe1b8c7c78f5b3f7e5e8cfec9fd73f7a5f9cfe89fc13f927f2d1a2a35347b67f0d726a44d48a2913d6a2ae935c1ab93d76aae8d5d32ba5d766aecb5d921d3ffff7dd91e1e3f3cc0f9ecd318680c4fa69f8d3f9e7fdd041a0c347129045129a3cd48a680ed24cae9f5cb6b85d6e9ad8f5a96b41d661ac7f5876afdd5d9aecf4fee841cc8490070e25f83ba866c04c5f967d287647e47db8d75166623c4357846d0456ffff40fe850d09fa60b4c1a851d0a5a6114bc69855307a6134c2e988530fa6194c4a988d70cae5d4c3a986d768ae535d2abe8d76daf9f5da6be6d7ccaf975f2bfffd0229ff9410a850507ea4554a3295752d0a6b14bca9d853f9a6f34cda9ccd3d2a82d52f698a576baea15caab87d6eaad975aa6b43d665ac875886affd5ddafa550d6893cc638f950ea1f923aa36c3ec66d68ba893481e7e2cd83968323fe35ec47b84738f57fffe5ea43729ed31dba615cc2a9ecf30a26064fe6a4633e7e7d5d2b0ae634abe7f1d753aee34ac6959576eaee55db2bbad78caf175e2abc4d788af0f5e1a1d64770ffff2e2e3d64c2ca001320e5d7501a988b417a8955044a7a74ec6989d414af9d52fa8405778aead5cd2b8956f0ad9d5ab2b455668ac8d5892b0155e0af2950e28514c628fd50dcdf76ba6b6bc8c58d66fa85b47ae7d4cd67964b238e350c45f843b981bfffe3dac7aea7314dea9d7cb68a7654e6a9d9d334a7695e369dd53bdaf1f4ed69ddd7b6af6b4ee29dbd78eaf635ec2bd7d7aeaf5b5eb2bd5d7aaaf535ea3fffc805985b4b4a3c5cc0ea5734a3a97a53b9a66b4c5a9ad53fca6f94e6ea1bd415afa14f46bcb5774aea55cc2b8756ecad955aa2b435664ac855882aff55dcaf7152fe895cc648f630eb5f93baa56c42c67568ca89548227e34d849685240235f447c8475fffefbbdaf3476d9f4b1f2e5d9cbb09f132eca7e0cfcaa4dd5e4e7e45253addb5e5e7e5d7d4af734a36947d790afb15f4ebd957f2afe35f5ebf7d7eeafb75fb1f947fff6bcf1fa261acc499fff31963e65043a03d41828965082a7a9505ea1cd39eafb95eeabcc5776aea95ccab8856eead995aaab445666ac89588ab0055deafeb53068524c8590050e39f833a876c06c5fd67da87747e67dbcd75966723c6357c46d8457901720126187fff9f8f2f566094c879fd3408280fd290a62b5ef27f757f0afdb5fce810d81cafe94c5e98fd818b02f605ac0ad814b027604ac08d810b01f603bfffc7b08fd32e326174c4c9f9931a28025048a0cd42aa84453d5a7fb530ea1dd7f6afab5ecebc8d76fae9b5caeb84d6e7ad8b5a8eb40d65fac7b586eafcd5d7b0335066896cc8890110ea5f953aa66c44c67968d289648247e38d851686240435f847d0476fffefc2a407c807a4eb3f167f6cc899ffb3ffa803d33aa4974ce299bd39ca76d50029ff5401a77d4ffea1fd43ea83150f2a2ed43aa8b750f6a2cd436a8af515a8947fff8fd6fb2e3d9cc60a09b530a8355026a1195106a0dd402a7af4ef29ced37ba6b34cee98c52f3a5a34ace948d26fa49b48ae904d1e7a38b468e8c0d15fb03751628574c8690150e35f82ba856c02c5f567ca87547e27db4d74966523c2357446c8455ffff0e3e5fa47ef8fa540068015008a013402a608d297a6335fde9bed7fcaffb5f6a801d7f9b2134d06c105906b20b6412c81d902b2036402c7fd8feb1fb63f21d57fff8f1b1f3e617cc699fd5421a822d064a25f42a2a2d53daa83d5322c0d57f8afad5ed2bc95770ae9d5cb2b8556e8ad8d5a92b415660ac7d5872afd55d8b21151028034c8a90210e31f823a8b6c0ec60d67fa87b47ee7dccd77966b23ce358c46f845b8f1f3042a01cc13a809510aa227fffa88f5186a2f53c0a8b95e6aa2fd800b03d629aa3057fab147628ac50d8a0b13f627ac4ed89cb137626ac4cd898b12f625bfffcc8b98d54b5297b478ea6b94e829bf590ba7b151169e15406a8395302c0ed7fbafb35edebcad773aea35cbeb86d6ebad935a9eb42d663ac83587eafed5dbb149518a898cc328fdb0eadf92baa86c48c68168e289848287e40d8616882408360047e047897232e43fffcb8e986f30c66224c34986730da6244c4b98cf319a6254c9298d731ba658cc6c995f32ba646ccac995732aa654cca8994f329a652cca49947328bfffcc8c98db313a61ccc1497eb2f4e5d8cb8f96db2d2e594cb0795cb2b0e550ca7f94bb28ee50cc9f793ab26ce4c8c96f929b24ae484c8e7918b228e440c85fb215518e8974cb08fd90ebdf94baa76c46c67d68da89748267e3cd859687240635fc47d84778fe1fffe623bf09a0c5418e811d067a0cb41b2626d363a6bb5f7a99cd7feb03f6102c1fd83eb04560f2c1dd83ab07360e2c1bd836b06b60d2c19d832b06360c1f95ffff8fe3313e656d00ca04b412a8345907a2614226c52d3d9a83b531ec11d801afbf5ef6bcdd779aeaf5cd6b89d6f1ad9f5ab6b45d669ac8f5896b01d5e1b07b5196855cc8f90130e41f863a886c08c60167e287847e87dc0d76166823c8358046e045862c531c28127fff9fdf403a813d052a0534142805d04ea0d34132825d06da00b43ca823d0aca1df43ba854d0eca14f41be874d0e8a1cf439a872d0e4a1c7438a899ffff62c131be856d085a0d74126814500f9fe13f367d64f8a9ed13d1a7924f029dc13afa74e4e7a9cb138da70a4df29ba136ba6c64d6a9a91349a6824ce2b21b5316875cc9190190e55f85ba8d6c12c615680a87d47f27dd4d78966d23d23594470845d982bfffe198c7b2a5b74042815d02aa05940ba96ad443a5a751a29dfd446a8c9519aa43d486a90b5212a41d482a9035202a3fd47ea8fb51f2a3dd47aa8f351e289a4ff1ffff1f361994c51a0e1531a843d02da8cf5126a105405a7b94f069cfd37fa6b74cf698dd2f5a5af4ad6949d271a49f48b6905d1e9a38f46968c1d161b1515222876cc748fdd0dd9f793a6e6bcac599671285e47b47d58d69164e23943518461043effff31427e7d012a06340d6828d030a01b41ca838d074a0ed41ba83ad08ea11b4342845d08aa19b4332865d0caa1934212863d0c6a18b4312861d0c2a183430289bffffa1e1314e858d090a0e7414e817d0149fe53f3a7d74f8c9ed53d227934f049dc53b0274f4e7c9cb538e270b4df49ba536c26c74d6c9a9534a26834ce4b15551a68674c90901b0e4df883a8c6c10c611680287c47f07dd0d78166c23d03590470045c98e3fffe9eebf0ea7c74f6e9eb53dfa7c54f7a9f053e4b085619a9f0d864b083618ac30d860b0bf617ac2ed85cb0b7616ac2cd858b0af615ac2ad854b0a7614bfffbf1198e54bde9d0d381a7cb4f0ea44d90ca8d75122c565407a8436116c125802afc15efabce577aaeb15cdab8a56f2ada15abab46566aac91589ab0255e2b0cf532e8994cb28f230ec9f963aaa6c3cc68968f289a482c7e48d87168a240c360847f047affff40ca809d033a023429a82ad092a191423e827d058a1a343d688bd0d2a22b4452889d112a2234442887d10ea21b4432885d10aa2134422883d106a20b441289affffa1e3433e8585091a0ef415a81bd0159fe73f427d7cf8d9ed73d26793cf059dc73b0674fce7d9cb738e670bcdf59ba736c66c7cd6d9a9734a6683cce5b21d523288b4c96901d0e45f86ba896c0ac60567ea87947ea7dc4d76966923ca358446e84598ee6fc3ffffc7d5a15f30ea62cd2fda0f142da8595846b113611297cd868b10b6212c41d882b1036202c3fd87eb0fb61f2c3dd87ab0f361e2c3bd876b0eb61d1f977fff8ee31f3a659cc73a167435689b5910a83f43cec53d48db0c7612ac145806afc95f0abd0577eaeb95ceab8c56f6ada95acab48566eac9958aab0455e6b10d532688c4c9390250e49f893a8e6c14c619681287e47f47dd8d79166e23d43598471045effff0ec282bc7d0a70b305a63b58b0a0694266849d912b26764ca9afd911b25f64bac96d92cb25764aac94d928b24f649ac92d924b247648ac90d920b23f647bfffc3948fe9325285a4c75a835434e8755915a91d446ac57d88ab0d76126c13d805afc75f06bcfd77daeb75ce6b8bd6f5ada75ac6b47d66dac9758a6b03d5e5b26f531289c4cbb902b0eb9f97baab6c4ec68d68fa89b482e7e4cd87968b240e360c47f847bffff508aa11cc95a84f5092a13586cb11b50a2a14d916b1576222a12d974b2e765cacb8d970b2df65bacb6d96cb2d765aacb4d968b2cf659acb2d964b2c7658bfffcc99a7474f16a04d3e7a857522ac98d90fa8d55136c54d887b0cb610ec10d7ffafbb5eeebccd777aeab5cceb88d6efad9b5aaeb44d667ac8b588eb00d5dfb2eb532a89cccb58fe50ecdf983aac6c50c691690289c48307e50d88168c24103610480047cffff31e262950b5a74f42e285dd0b7a91f42f6a25d44aaa6f54daa9ad534aa6754caa98d530aa5f54baa96d52caa5754aaa94d528aa4f549aa92d524aa47548a89d5119ffff315261dd096a0f7533686a548ba8d95132a155408a7cd4f129d15380a6bd4cf298d52f8a5ad4ad29495270a49d48b290551e8a38d46928c15160b2ed54e287a4c778fef0dd1f783a6c6bd0c591670285c47b07d50d68164c23903510460043c8769fffe65a4cb7a79332da89dd13fa8db51baa48d490a9a35342a67d4ceab775332adcd5b8ab6f56daadad5b4ab6756caad8d5b0ab5f56baad6d5acab5756abfffcc9ba1ed0d4aa9ccc1798af534e86d5492a8e1513aa16540aa7d14f1a9d25382a6c14cfa98e52faa5b14ada94a5272a4a148ba90651eaa391469a8c25162b11d56ea8a04cbc90230ed5f98baad6c52c695690a89d48327e54d88968d24123614480847d6c4dfffe84acc55a7d732f684a58f4b1e7437685cd8f0b1df63bac76d8ecb1d763aac74d8e8b1cf639ac72d8e4b1c7638ac70d8e0b1bf637ac6ed8dcb1b7636bfffcc986bd5315a85e5098b2f543eac9a5914aa794472c57588cb0d56122c135804afc55f02bcf577caeb55ce2b8b56f4ada55ac2b47566cac9558a2b0355e4b1e556f689e4cb88ff10ed9f993aae6c54c699691289e48347e58d89168e24143618481047ea1f11fd7fffd0f7a81b43ee87e54d6a8df534aa9dd57caaf755eaabcd578aaef55daabad574aae755caab8d570aadf55baab6d56caad755aaab4d568aacf559aadf511dffff1f4ea9ed097a0f3535286dd493a8e3513ea16d40ba7d34f1e9d2d383a6c34cfe98ed2fba5b34ade94ad273a4a348be906d1eba393469e8c2d163b2f1560687fcc7b8fe70dd5f78ba6d6bd2c595670a85d47b27d54d68964d23923514460843d8f6f31f682cffffa85f415285f595ab2b364c261c5956b2ab6552ca9d952b2a36542ca7d94eb29b6532ca5d94ab2936522ca3d946b28b6512ca1d942b2836503fffc7b498f9435e64bd53ab2ef43e6c9ad913b1e3446ec56d88bb0d3611ec12d803afc35efebced77baeb35cdeb8ad6f3ada35abeb46d66bac93589eb02d5e3b2af56f289eccb990270ec5f96baa96c4ac68568ea899482a7e44d869689240a360447e8479ffff31e685fc816aa7f42ea86b59c0b37f66facded9bcb37766eacdcd9b8b36f66dacdad9b4b36766cacd8d9b0b35f66bacd6d9acb35766aacd4d9a8b34f669bfffc79399354366880d57db2f36562c9b591bb1f34486c5ad893b0e3613ec16d80bafd35f1ebd2d783aec35cfeb8ed6fbadb35adeb4ad673aca358beb06d5ebb38b56fe89f4cba90310eedf9bbab36c5ec6ad693a8a3483e7e6cd8b9693241e362c48384838fedfffecafd0d8a8e732fa8a0d938b2f765f2ccdd99ab3336662ccbd996b32b6652cc9d992b3236642cc7d98eb31b6632cc5d98ab3136622cc3d986b30b6613fffc81498fd43f6ce0d4d5b2fb656ec9cd917b1eb447ec58d88fb0db612ec14d807afcb5f0ebd0d77faebb5ceeb8cd6f7adab5aceb48d66fac9b58aeb04d5e7b33b57028a2ccc18ff30ee5f9abab16c5ac6a5692a8a1483a7e64d8a9691241a3624482848190330e5bfffd11ea9b33276a6bd580ab4355faacfd59eab3b5672acdd59aab335662acbd596ab2b5652ac9d592ab235642ac7d58eab1b5632ac5d58aab135622ae1ffffaaff1f46a9f430f98b1536286e5494a8e55142a17540ca7d54f229d35384a6c54d0298f52fca5b54ae294b5274a4a548c290751eca39546a28c35164b3035692891cc9f902f0e5df89ba8f6c16c61d681a87f47f67ddcd79966f23d6359c471845fffff2fda62d5036a92b52daa5ad4b4a96752caa58d4b0a95f52baa56d4aca95752aaa54d4a8a94f529aa52d4a4a947528aa50d4a0a93f527aa4ed49ca937526aae255a2ab0bfffeaa0cc1997ef536e84dd497a8eb514ea18d40fa7db4f2e9d4d387a6cb4d0e990d2ffa5bb4aee94cd277a4ab48ce908d1efa39b46ae8c4d167b33d52e686fcc5b8faf0d4df67ba4b6b8ec50d65fa83b476e7cccd57962b234e348c44f841bab835726c9effffab415716cce59e2b3c36782cefd9deb3bb6772cedd9dab3b36762cebd9d6b3ab6752ce9d9d2b3a36742ce7d9ceb39b6732ce5d9cab3936723fffd5a3ab0552dece1d9a1b2ff6576c9dd919b1ef5146c59d891b0df6136c15d809afcf5f16bd1d781aebf5cf6b8dd6f9adaf5ad6b49d671ac9f58b6b05d5e9b3c7571e8a1ccbf90350eddf99baaf6c56c69d691a89f48367e5cd89968f2416361c481847fffff3f46c6bd100b1ab31eac69d8d2b1a36342c67d8ceb19b6332c65d8cab1936322c63d8c6b18b6312c61d8c2b1836302c5fd8beb17b62f2c5dd8bab17362e28a14c9cffff6792ce1599fb2fd6572c9d5918b1ed4482c595890b0dd6132c155808afcd5f12bd15780aebd5cf2b8d56f8adad5ad2b495670ac9d58b2b0555e8b1a9560e87f4c7f8ff70dddf79ba6f6bd6c59d671a85f47b67d5cd69964f2396351c461843fa13bfffea7ed0dea9f753eaa7cd4f8a9ef53daa7ad4f4a9e753caa78d4f0a9df53baa76d4eca9d753aaa74d4e8a9cf539aa72d4e4a9c7538aa70d4e0a9bf537aae155a6ab09fffeaa0509aa0f5536aa5c5496a8e9514aa18540ea7d94f2a9d45386a6c94d0a99052fea5b94aea94c5276a4a948ca90851eea39946aa8c45166b3cf53f28704c5c8fa90d51f683a4c6b90c511660283c47707cd0d58162c23503490450041c907ffffe41ec790907720ea41cc838906f20da41ac834906720ca418c830905f20ba416c82c905720aa414c828904f209a412c8249047208a410c820903f207bfffc81b8ff51f5a3db47928ee51d42397470c8dd51b2235346848cc5190230f45fc8bb516e22cb45748aa514c228744ec899512a22434464888510821ff43dcb341571a8a34cc2907d0ee9f9b3ab26c5cc6a969328a2483c7e68d8b1692241c36284830482ffff1f62ab1d562aac35582aafd55eaabb5572aadd55aaab35562aabd556aaab5552aa9d552aaa35542aa7d54eaa9b5532aa5d54aaa935522aa3d546aa8b5512ae5d5a5ab0ffffeaa1c795a9ff5376a5dd499a8ef5156a19d411a7df4f369d5d389a6cf4d16991d301a5bf4af694dd279a4af48d6909d1f1a39f46b68c5d169b3cb5596870cc5d8fb30d55f68ba4d6b92c515660a83d47727cd4d58962d23523494450841dffff440ad04d122b40f681ad02da04b407680ad00da00b3ff67facfed9fcb3f767eacfcd9f8b3ef67dacfad9f4b3e767cacf8d9f0b3df67bacf6d9ecb3d767aa8a3ffffa20767a2ce359a3b3056582c9f591cb1f56362c5b5894b0e56142c17580cafd55f22bd35784aec55d02b8f56fcadb55ae2b4b5674aca558c2b0755ecb415569e8924ca090390e61f8a3a906c18c621682288047f87de0d7a167023d835a047204609987693ad26ffffb497692ad24da48b48f691ad22da44b487690ad20da40b47f68fad1eda3cb47768ead1cda38b46f68dad1ada34b46768cad18da30b45f68bbfffcc9eb411679ace259a2b301657ac9e591ab1f1635ac5a5892b0e1613ac16580aafd15f1abd25782aec15cfab8e56faadb15adab4a5672aca158bab0655eab49957228a24cc090790ee1f9a3ab06c58c6a169228a048387e60d8a1690241836204820480aa43fffea8fd51eaa3b5472a8dd51aaa335462a8bd516aa2b5452a89d512aa235442a87d50eaa1b5432a85d50aaa135422a83d506aa0b5412a81d502aa035402ae555a8ab0d5592aa17fffa9fd5372a5d5498a8ed5152a195410a7dd4f329d55388a6cd4d129915300a5bd4af294d5278a4ad48d290951f0a39d46b28c55168b349548284e4c188f290c41f463a086b08c40163e27f846e87bc0d3615e822c8338042e03d8ffff68b2d15da2ab45368a2d13da26b44b6892d11da22b4436882d0fda1eb43b6872d0dda1ab4336862d0bda16b42b6852d09da12b4236842d07da0eb41b6832d27ffffb41767a6ce3d9a5b3076586c9fd91db1f76366c5bd895b0e76146c17d80dafd75f26bd3d785aec75d06b8fd6fdadb75ae6b4bd675aca758c6b07d5edb45b56a6892cca1903b0e65f8aba916c1ac625682a88147fa7de4d7a967123da35a44728461
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 23120 23672)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 23120 23672 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n92 := eval% (catRows 23120 (row 20 34 34 P) 92 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n92eq : catRows 23120 (row 20 34 34 P) 92 0 = block0n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block92n92 := eval% (catRows 23120 (row 20 34 34 P) 92 92)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92n92eq : catRows 23120 (row 20 34 34 P) 92 92 = block92n92 := by decide +kernel
def block0n184 := block0n92 + (block92n92 <<< 2127040)
theorem block0n184eq : catRows 23120 (row 20 34 34 P) 184 0 = block0n184 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 92 0 block0n92 block92n92 block0n92eq block92n92eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block184n92 := eval% (catRows 23120 (row 20 34 34 P) 92 184)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block184n92eq : catRows 23120 (row 20 34 34 P) 92 184 = block184n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block276n93 := eval% (catRows 23120 (row 20 34 34 P) 93 276)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block276n93eq : catRows 23120 (row 20 34 34 P) 93 276 = block276n93 := by decide +kernel
def block184n185 := block184n92 + (block276n93 <<< 2127040)
theorem block184n185eq : catRows 23120 (row 20 34 34 P) 185 184 = block184n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 184 block184n92 block276n93 block184n92eq block276n93eq
def block0n369 := block0n184 + (block184n185 <<< 4254080)
theorem block0n369eq : catRows 23120 (row 20 34 34 P) 369 0 = block0n369 :=
  PivotSteps.join 23120 (row 20 34 34 P) 184 185 0 block0n184 block184n185 block0n184eq block184n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block369n92 := eval% (catRows 23120 (row 20 34 34 P) 92 369)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block369n92eq : catRows 23120 (row 20 34 34 P) 92 369 = block369n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block461n93 := eval% (catRows 23120 (row 20 34 34 P) 93 461)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block461n93eq : catRows 23120 (row 20 34 34 P) 93 461 = block461n93 := by decide +kernel
def block369n185 := block369n92 + (block461n93 <<< 2127040)
theorem block369n185eq : catRows 23120 (row 20 34 34 P) 185 369 = block369n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 369 block369n92 block461n93 block369n92eq block461n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block554n92 := eval% (catRows 23120 (row 20 34 34 P) 92 554)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block554n92eq : catRows 23120 (row 20 34 34 P) 92 554 = block554n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block646n93 := eval% (catRows 23120 (row 20 34 34 P) 93 646)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block646n93eq : catRows 23120 (row 20 34 34 P) 93 646 = block646n93 := by decide +kernel
def block554n185 := block554n92 + (block646n93 <<< 2127040)
theorem block554n185eq : catRows 23120 (row 20 34 34 P) 185 554 = block554n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 554 block554n92 block646n93 block554n92eq block646n93eq
def block369n370 := block369n185 + (block554n185 <<< 4277200)
theorem block369n370eq : catRows 23120 (row 20 34 34 P) 370 369 = block369n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 369 block369n185 block554n185 block369n185eq block554n185eq
def block0n739 := block0n369 + (block369n370 <<< 8531280)
theorem block0n739eq : catRows 23120 (row 20 34 34 P) 739 0 = block0n739 :=
  PivotSteps.join 23120 (row 20 34 34 P) 369 370 0 block0n369 block369n370 block0n369eq block369n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block739n92 := eval% (catRows 23120 (row 20 34 34 P) 92 739)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block739n92eq : catRows 23120 (row 20 34 34 P) 92 739 = block739n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block831n93 := eval% (catRows 23120 (row 20 34 34 P) 93 831)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block831n93eq : catRows 23120 (row 20 34 34 P) 93 831 = block831n93 := by decide +kernel
def block739n185 := block739n92 + (block831n93 <<< 2127040)
theorem block739n185eq : catRows 23120 (row 20 34 34 P) 185 739 = block739n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 739 block739n92 block831n93 block739n92eq block831n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block924n92 := eval% (catRows 23120 (row 20 34 34 P) 92 924)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block924n92eq : catRows 23120 (row 20 34 34 P) 92 924 = block924n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1016n93 := eval% (catRows 23120 (row 20 34 34 P) 93 1016)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1016n93eq : catRows 23120 (row 20 34 34 P) 93 1016 = block1016n93 := by decide +kernel
def block924n185 := block924n92 + (block1016n93 <<< 2127040)
theorem block924n185eq : catRows 23120 (row 20 34 34 P) 185 924 = block924n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 924 block924n92 block1016n93 block924n92eq block1016n93eq
def block739n370 := block739n185 + (block924n185 <<< 4277200)
theorem block739n370eq : catRows 23120 (row 20 34 34 P) 370 739 = block739n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 739 block739n185 block924n185 block739n185eq block924n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1109n92 := eval% (catRows 23120 (row 20 34 34 P) 92 1109)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1109n92eq : catRows 23120 (row 20 34 34 P) 92 1109 = block1109n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1201n93 := eval% (catRows 23120 (row 20 34 34 P) 93 1201)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1201n93eq : catRows 23120 (row 20 34 34 P) 93 1201 = block1201n93 := by decide +kernel
def block1109n185 := block1109n92 + (block1201n93 <<< 2127040)
theorem block1109n185eq : catRows 23120 (row 20 34 34 P) 185 1109 = block1109n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 1109 block1109n92 block1201n93 block1109n92eq block1201n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1294n92 := eval% (catRows 23120 (row 20 34 34 P) 92 1294)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1294n92eq : catRows 23120 (row 20 34 34 P) 92 1294 = block1294n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1386n93 := eval% (catRows 23120 (row 20 34 34 P) 93 1386)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1386n93eq : catRows 23120 (row 20 34 34 P) 93 1386 = block1386n93 := by decide +kernel
def block1294n185 := block1294n92 + (block1386n93 <<< 2127040)
theorem block1294n185eq : catRows 23120 (row 20 34 34 P) 185 1294 = block1294n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 1294 block1294n92 block1386n93 block1294n92eq block1386n93eq
def block1109n370 := block1109n185 + (block1294n185 <<< 4277200)
theorem block1109n370eq : catRows 23120 (row 20 34 34 P) 370 1109 = block1109n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 1109 block1109n185 block1294n185 block1109n185eq block1294n185eq
def block739n740 := block739n370 + (block1109n370 <<< 8554400)
theorem block739n740eq : catRows 23120 (row 20 34 34 P) 740 739 = block739n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 739 block739n370 block1109n370 block739n370eq block1109n370eq
def block0n1479 := block0n739 + (block739n740 <<< 17085680)
theorem block0n1479eq : catRows 23120 (row 20 34 34 P) 1479 0 = block0n1479 :=
  PivotSteps.join 23120 (row 20 34 34 P) 739 740 0 block0n739 block739n740 block0n739eq block739n740eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1479n92 := eval% (catRows 23120 (row 20 34 34 P) 92 1479)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1479n92eq : catRows 23120 (row 20 34 34 P) 92 1479 = block1479n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1571n93 := eval% (catRows 23120 (row 20 34 34 P) 93 1571)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1571n93eq : catRows 23120 (row 20 34 34 P) 93 1571 = block1571n93 := by decide +kernel
def block1479n185 := block1479n92 + (block1571n93 <<< 2127040)
theorem block1479n185eq : catRows 23120 (row 20 34 34 P) 185 1479 = block1479n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 1479 block1479n92 block1571n93 block1479n92eq block1571n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1664n92 := eval% (catRows 23120 (row 20 34 34 P) 92 1664)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1664n92eq : catRows 23120 (row 20 34 34 P) 92 1664 = block1664n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1756n93 := eval% (catRows 23120 (row 20 34 34 P) 93 1756)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1756n93eq : catRows 23120 (row 20 34 34 P) 93 1756 = block1756n93 := by decide +kernel
def block1664n185 := block1664n92 + (block1756n93 <<< 2127040)
theorem block1664n185eq : catRows 23120 (row 20 34 34 P) 185 1664 = block1664n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 1664 block1664n92 block1756n93 block1664n92eq block1756n93eq
def block1479n370 := block1479n185 + (block1664n185 <<< 4277200)
theorem block1479n370eq : catRows 23120 (row 20 34 34 P) 370 1479 = block1479n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 1479 block1479n185 block1664n185 block1479n185eq block1664n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1849n92 := eval% (catRows 23120 (row 20 34 34 P) 92 1849)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1849n92eq : catRows 23120 (row 20 34 34 P) 92 1849 = block1849n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1941n93 := eval% (catRows 23120 (row 20 34 34 P) 93 1941)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1941n93eq : catRows 23120 (row 20 34 34 P) 93 1941 = block1941n93 := by decide +kernel
def block1849n185 := block1849n92 + (block1941n93 <<< 2127040)
theorem block1849n185eq : catRows 23120 (row 20 34 34 P) 185 1849 = block1849n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 1849 block1849n92 block1941n93 block1849n92eq block1941n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2034n92 := eval% (catRows 23120 (row 20 34 34 P) 92 2034)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2034n92eq : catRows 23120 (row 20 34 34 P) 92 2034 = block2034n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2126n93 := eval% (catRows 23120 (row 20 34 34 P) 93 2126)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2126n93eq : catRows 23120 (row 20 34 34 P) 93 2126 = block2126n93 := by decide +kernel
def block2034n185 := block2034n92 + (block2126n93 <<< 2127040)
theorem block2034n185eq : catRows 23120 (row 20 34 34 P) 185 2034 = block2034n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 2034 block2034n92 block2126n93 block2034n92eq block2126n93eq
def block1849n370 := block1849n185 + (block2034n185 <<< 4277200)
theorem block1849n370eq : catRows 23120 (row 20 34 34 P) 370 1849 = block1849n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 1849 block1849n185 block2034n185 block1849n185eq block2034n185eq
def block1479n740 := block1479n370 + (block1849n370 <<< 8554400)
theorem block1479n740eq : catRows 23120 (row 20 34 34 P) 740 1479 = block1479n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 1479 block1479n370 block1849n370 block1479n370eq block1849n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2219n92 := eval% (catRows 23120 (row 20 34 34 P) 92 2219)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2219n92eq : catRows 23120 (row 20 34 34 P) 92 2219 = block2219n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2311n93 := eval% (catRows 23120 (row 20 34 34 P) 93 2311)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2311n93eq : catRows 23120 (row 20 34 34 P) 93 2311 = block2311n93 := by decide +kernel
def block2219n185 := block2219n92 + (block2311n93 <<< 2127040)
theorem block2219n185eq : catRows 23120 (row 20 34 34 P) 185 2219 = block2219n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 2219 block2219n92 block2311n93 block2219n92eq block2311n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2404n92 := eval% (catRows 23120 (row 20 34 34 P) 92 2404)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2404n92eq : catRows 23120 (row 20 34 34 P) 92 2404 = block2404n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2496n93 := eval% (catRows 23120 (row 20 34 34 P) 93 2496)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2496n93eq : catRows 23120 (row 20 34 34 P) 93 2496 = block2496n93 := by decide +kernel
def block2404n185 := block2404n92 + (block2496n93 <<< 2127040)
theorem block2404n185eq : catRows 23120 (row 20 34 34 P) 185 2404 = block2404n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 2404 block2404n92 block2496n93 block2404n92eq block2496n93eq
def block2219n370 := block2219n185 + (block2404n185 <<< 4277200)
theorem block2219n370eq : catRows 23120 (row 20 34 34 P) 370 2219 = block2219n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 2219 block2219n185 block2404n185 block2219n185eq block2404n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2589n92 := eval% (catRows 23120 (row 20 34 34 P) 92 2589)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2589n92eq : catRows 23120 (row 20 34 34 P) 92 2589 = block2589n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2681n93 := eval% (catRows 23120 (row 20 34 34 P) 93 2681)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2681n93eq : catRows 23120 (row 20 34 34 P) 93 2681 = block2681n93 := by decide +kernel
def block2589n185 := block2589n92 + (block2681n93 <<< 2127040)
theorem block2589n185eq : catRows 23120 (row 20 34 34 P) 185 2589 = block2589n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 2589 block2589n92 block2681n93 block2589n92eq block2681n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2774n92 := eval% (catRows 23120 (row 20 34 34 P) 92 2774)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2774n92eq : catRows 23120 (row 20 34 34 P) 92 2774 = block2774n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2866n93 := eval% (catRows 23120 (row 20 34 34 P) 93 2866)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2866n93eq : catRows 23120 (row 20 34 34 P) 93 2866 = block2866n93 := by decide +kernel
def block2774n185 := block2774n92 + (block2866n93 <<< 2127040)
theorem block2774n185eq : catRows 23120 (row 20 34 34 P) 185 2774 = block2774n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 2774 block2774n92 block2866n93 block2774n92eq block2866n93eq
def block2589n370 := block2589n185 + (block2774n185 <<< 4277200)
theorem block2589n370eq : catRows 23120 (row 20 34 34 P) 370 2589 = block2589n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 2589 block2589n185 block2774n185 block2589n185eq block2774n185eq
def block2219n740 := block2219n370 + (block2589n370 <<< 8554400)
theorem block2219n740eq : catRows 23120 (row 20 34 34 P) 740 2219 = block2219n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 2219 block2219n370 block2589n370 block2219n370eq block2589n370eq
def block1479n1480 := block1479n740 + (block2219n740 <<< 17108800)
theorem block1479n1480eq : catRows 23120 (row 20 34 34 P) 1480 1479 = block1479n1480 :=
  PivotSteps.join 23120 (row 20 34 34 P) 740 740 1479 block1479n740 block2219n740 block1479n740eq block2219n740eq
def block0n2959 := block0n1479 + (block1479n1480 <<< 34194480)
theorem block0n2959eq : catRows 23120 (row 20 34 34 P) 2959 0 = block0n2959 :=
  PivotSteps.join 23120 (row 20 34 34 P) 1479 1480 0 block0n1479 block1479n1480 block0n1479eq block1479n1480eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2959n92 := eval% (catRows 23120 (row 20 34 34 P) 92 2959)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2959n92eq : catRows 23120 (row 20 34 34 P) 92 2959 = block2959n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3051n92 := eval% (catRows 23120 (row 20 34 34 P) 92 3051)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3051n92eq : catRows 23120 (row 20 34 34 P) 92 3051 = block3051n92 := by decide +kernel
def block2959n184 := block2959n92 + (block3051n92 <<< 2127040)
theorem block2959n184eq : catRows 23120 (row 20 34 34 P) 184 2959 = block2959n184 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 92 2959 block2959n92 block3051n92 block2959n92eq block3051n92eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3143n92 := eval% (catRows 23120 (row 20 34 34 P) 92 3143)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3143n92eq : catRows 23120 (row 20 34 34 P) 92 3143 = block3143n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3235n93 := eval% (catRows 23120 (row 20 34 34 P) 93 3235)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3235n93eq : catRows 23120 (row 20 34 34 P) 93 3235 = block3235n93 := by decide +kernel
def block3143n185 := block3143n92 + (block3235n93 <<< 2127040)
theorem block3143n185eq : catRows 23120 (row 20 34 34 P) 185 3143 = block3143n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 3143 block3143n92 block3235n93 block3143n92eq block3235n93eq
def block2959n369 := block2959n184 + (block3143n185 <<< 4254080)
theorem block2959n369eq : catRows 23120 (row 20 34 34 P) 369 2959 = block2959n369 :=
  PivotSteps.join 23120 (row 20 34 34 P) 184 185 2959 block2959n184 block3143n185 block2959n184eq block3143n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3328n92 := eval% (catRows 23120 (row 20 34 34 P) 92 3328)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3328n92eq : catRows 23120 (row 20 34 34 P) 92 3328 = block3328n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3420n93 := eval% (catRows 23120 (row 20 34 34 P) 93 3420)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3420n93eq : catRows 23120 (row 20 34 34 P) 93 3420 = block3420n93 := by decide +kernel
def block3328n185 := block3328n92 + (block3420n93 <<< 2127040)
theorem block3328n185eq : catRows 23120 (row 20 34 34 P) 185 3328 = block3328n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 3328 block3328n92 block3420n93 block3328n92eq block3420n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3513n92 := eval% (catRows 23120 (row 20 34 34 P) 92 3513)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3513n92eq : catRows 23120 (row 20 34 34 P) 92 3513 = block3513n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3605n93 := eval% (catRows 23120 (row 20 34 34 P) 93 3605)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3605n93eq : catRows 23120 (row 20 34 34 P) 93 3605 = block3605n93 := by decide +kernel
def block3513n185 := block3513n92 + (block3605n93 <<< 2127040)
theorem block3513n185eq : catRows 23120 (row 20 34 34 P) 185 3513 = block3513n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 3513 block3513n92 block3605n93 block3513n92eq block3605n93eq
def block3328n370 := block3328n185 + (block3513n185 <<< 4277200)
theorem block3328n370eq : catRows 23120 (row 20 34 34 P) 370 3328 = block3328n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 3328 block3328n185 block3513n185 block3328n185eq block3513n185eq
def block2959n739 := block2959n369 + (block3328n370 <<< 8531280)
theorem block2959n739eq : catRows 23120 (row 20 34 34 P) 739 2959 = block2959n739 :=
  PivotSteps.join 23120 (row 20 34 34 P) 369 370 2959 block2959n369 block3328n370 block2959n369eq block3328n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3698n92 := eval% (catRows 23120 (row 20 34 34 P) 92 3698)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3698n92eq : catRows 23120 (row 20 34 34 P) 92 3698 = block3698n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3790n93 := eval% (catRows 23120 (row 20 34 34 P) 93 3790)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3790n93eq : catRows 23120 (row 20 34 34 P) 93 3790 = block3790n93 := by decide +kernel
def block3698n185 := block3698n92 + (block3790n93 <<< 2127040)
theorem block3698n185eq : catRows 23120 (row 20 34 34 P) 185 3698 = block3698n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 3698 block3698n92 block3790n93 block3698n92eq block3790n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3883n92 := eval% (catRows 23120 (row 20 34 34 P) 92 3883)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3883n92eq : catRows 23120 (row 20 34 34 P) 92 3883 = block3883n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3975n93 := eval% (catRows 23120 (row 20 34 34 P) 93 3975)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3975n93eq : catRows 23120 (row 20 34 34 P) 93 3975 = block3975n93 := by decide +kernel
def block3883n185 := block3883n92 + (block3975n93 <<< 2127040)
theorem block3883n185eq : catRows 23120 (row 20 34 34 P) 185 3883 = block3883n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 3883 block3883n92 block3975n93 block3883n92eq block3975n93eq
def block3698n370 := block3698n185 + (block3883n185 <<< 4277200)
theorem block3698n370eq : catRows 23120 (row 20 34 34 P) 370 3698 = block3698n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 3698 block3698n185 block3883n185 block3698n185eq block3883n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4068n92 := eval% (catRows 23120 (row 20 34 34 P) 92 4068)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4068n92eq : catRows 23120 (row 20 34 34 P) 92 4068 = block4068n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4160n93 := eval% (catRows 23120 (row 20 34 34 P) 93 4160)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4160n93eq : catRows 23120 (row 20 34 34 P) 93 4160 = block4160n93 := by decide +kernel
def block4068n185 := block4068n92 + (block4160n93 <<< 2127040)
theorem block4068n185eq : catRows 23120 (row 20 34 34 P) 185 4068 = block4068n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 4068 block4068n92 block4160n93 block4068n92eq block4160n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4253n92 := eval% (catRows 23120 (row 20 34 34 P) 92 4253)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4253n92eq : catRows 23120 (row 20 34 34 P) 92 4253 = block4253n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4345n93 := eval% (catRows 23120 (row 20 34 34 P) 93 4345)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4345n93eq : catRows 23120 (row 20 34 34 P) 93 4345 = block4345n93 := by decide +kernel
def block4253n185 := block4253n92 + (block4345n93 <<< 2127040)
theorem block4253n185eq : catRows 23120 (row 20 34 34 P) 185 4253 = block4253n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 4253 block4253n92 block4345n93 block4253n92eq block4345n93eq
def block4068n370 := block4068n185 + (block4253n185 <<< 4277200)
theorem block4068n370eq : catRows 23120 (row 20 34 34 P) 370 4068 = block4068n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 4068 block4068n185 block4253n185 block4068n185eq block4253n185eq
def block3698n740 := block3698n370 + (block4068n370 <<< 8554400)
theorem block3698n740eq : catRows 23120 (row 20 34 34 P) 740 3698 = block3698n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 3698 block3698n370 block4068n370 block3698n370eq block4068n370eq
def block2959n1479 := block2959n739 + (block3698n740 <<< 17085680)
theorem block2959n1479eq : catRows 23120 (row 20 34 34 P) 1479 2959 = block2959n1479 :=
  PivotSteps.join 23120 (row 20 34 34 P) 739 740 2959 block2959n739 block3698n740 block2959n739eq block3698n740eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4438n92 := eval% (catRows 23120 (row 20 34 34 P) 92 4438)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4438n92eq : catRows 23120 (row 20 34 34 P) 92 4438 = block4438n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4530n93 := eval% (catRows 23120 (row 20 34 34 P) 93 4530)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4530n93eq : catRows 23120 (row 20 34 34 P) 93 4530 = block4530n93 := by decide +kernel
def block4438n185 := block4438n92 + (block4530n93 <<< 2127040)
theorem block4438n185eq : catRows 23120 (row 20 34 34 P) 185 4438 = block4438n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 4438 block4438n92 block4530n93 block4438n92eq block4530n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4623n92 := eval% (catRows 23120 (row 20 34 34 P) 92 4623)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4623n92eq : catRows 23120 (row 20 34 34 P) 92 4623 = block4623n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4715n93 := eval% (catRows 23120 (row 20 34 34 P) 93 4715)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4715n93eq : catRows 23120 (row 20 34 34 P) 93 4715 = block4715n93 := by decide +kernel
def block4623n185 := block4623n92 + (block4715n93 <<< 2127040)
theorem block4623n185eq : catRows 23120 (row 20 34 34 P) 185 4623 = block4623n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 4623 block4623n92 block4715n93 block4623n92eq block4715n93eq
def block4438n370 := block4438n185 + (block4623n185 <<< 4277200)
theorem block4438n370eq : catRows 23120 (row 20 34 34 P) 370 4438 = block4438n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 4438 block4438n185 block4623n185 block4438n185eq block4623n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4808n92 := eval% (catRows 23120 (row 20 34 34 P) 92 4808)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4808n92eq : catRows 23120 (row 20 34 34 P) 92 4808 = block4808n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4900n93 := eval% (catRows 23120 (row 20 34 34 P) 93 4900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4900n93eq : catRows 23120 (row 20 34 34 P) 93 4900 = block4900n93 := by decide +kernel
def block4808n185 := block4808n92 + (block4900n93 <<< 2127040)
theorem block4808n185eq : catRows 23120 (row 20 34 34 P) 185 4808 = block4808n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 4808 block4808n92 block4900n93 block4808n92eq block4900n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4993n92 := eval% (catRows 23120 (row 20 34 34 P) 92 4993)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4993n92eq : catRows 23120 (row 20 34 34 P) 92 4993 = block4993n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5085n93 := eval% (catRows 23120 (row 20 34 34 P) 93 5085)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5085n93eq : catRows 23120 (row 20 34 34 P) 93 5085 = block5085n93 := by decide +kernel
def block4993n185 := block4993n92 + (block5085n93 <<< 2127040)
theorem block4993n185eq : catRows 23120 (row 20 34 34 P) 185 4993 = block4993n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 4993 block4993n92 block5085n93 block4993n92eq block5085n93eq
def block4808n370 := block4808n185 + (block4993n185 <<< 4277200)
theorem block4808n370eq : catRows 23120 (row 20 34 34 P) 370 4808 = block4808n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 4808 block4808n185 block4993n185 block4808n185eq block4993n185eq
def block4438n740 := block4438n370 + (block4808n370 <<< 8554400)
theorem block4438n740eq : catRows 23120 (row 20 34 34 P) 740 4438 = block4438n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 4438 block4438n370 block4808n370 block4438n370eq block4808n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5178n92 := eval% (catRows 23120 (row 20 34 34 P) 92 5178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5178n92eq : catRows 23120 (row 20 34 34 P) 92 5178 = block5178n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5270n93 := eval% (catRows 23120 (row 20 34 34 P) 93 5270)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5270n93eq : catRows 23120 (row 20 34 34 P) 93 5270 = block5270n93 := by decide +kernel
def block5178n185 := block5178n92 + (block5270n93 <<< 2127040)
theorem block5178n185eq : catRows 23120 (row 20 34 34 P) 185 5178 = block5178n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 5178 block5178n92 block5270n93 block5178n92eq block5270n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5363n92 := eval% (catRows 23120 (row 20 34 34 P) 92 5363)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5363n92eq : catRows 23120 (row 20 34 34 P) 92 5363 = block5363n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5455n93 := eval% (catRows 23120 (row 20 34 34 P) 93 5455)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5455n93eq : catRows 23120 (row 20 34 34 P) 93 5455 = block5455n93 := by decide +kernel
def block5363n185 := block5363n92 + (block5455n93 <<< 2127040)
theorem block5363n185eq : catRows 23120 (row 20 34 34 P) 185 5363 = block5363n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 5363 block5363n92 block5455n93 block5363n92eq block5455n93eq
def block5178n370 := block5178n185 + (block5363n185 <<< 4277200)
theorem block5178n370eq : catRows 23120 (row 20 34 34 P) 370 5178 = block5178n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 5178 block5178n185 block5363n185 block5178n185eq block5363n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5548n92 := eval% (catRows 23120 (row 20 34 34 P) 92 5548)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5548n92eq : catRows 23120 (row 20 34 34 P) 92 5548 = block5548n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5640n93 := eval% (catRows 23120 (row 20 34 34 P) 93 5640)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5640n93eq : catRows 23120 (row 20 34 34 P) 93 5640 = block5640n93 := by decide +kernel
def block5548n185 := block5548n92 + (block5640n93 <<< 2127040)
theorem block5548n185eq : catRows 23120 (row 20 34 34 P) 185 5548 = block5548n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 5548 block5548n92 block5640n93 block5548n92eq block5640n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5733n92 := eval% (catRows 23120 (row 20 34 34 P) 92 5733)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5733n92eq : catRows 23120 (row 20 34 34 P) 92 5733 = block5733n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5825n93 := eval% (catRows 23120 (row 20 34 34 P) 93 5825)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5825n93eq : catRows 23120 (row 20 34 34 P) 93 5825 = block5825n93 := by decide +kernel
def block5733n185 := block5733n92 + (block5825n93 <<< 2127040)
theorem block5733n185eq : catRows 23120 (row 20 34 34 P) 185 5733 = block5733n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 5733 block5733n92 block5825n93 block5733n92eq block5825n93eq
def block5548n370 := block5548n185 + (block5733n185 <<< 4277200)
theorem block5548n370eq : catRows 23120 (row 20 34 34 P) 370 5548 = block5548n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 5548 block5548n185 block5733n185 block5548n185eq block5733n185eq
def block5178n740 := block5178n370 + (block5548n370 <<< 8554400)
theorem block5178n740eq : catRows 23120 (row 20 34 34 P) 740 5178 = block5178n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 5178 block5178n370 block5548n370 block5178n370eq block5548n370eq
def block4438n1480 := block4438n740 + (block5178n740 <<< 17108800)
theorem block4438n1480eq : catRows 23120 (row 20 34 34 P) 1480 4438 = block4438n1480 :=
  PivotSteps.join 23120 (row 20 34 34 P) 740 740 4438 block4438n740 block5178n740 block4438n740eq block5178n740eq
def block2959n2959 := block2959n1479 + (block4438n1480 <<< 34194480)
theorem block2959n2959eq : catRows 23120 (row 20 34 34 P) 2959 2959 = block2959n2959 :=
  PivotSteps.join 23120 (row 20 34 34 P) 1479 1480 2959 block2959n1479 block4438n1480 block2959n1479eq block4438n1480eq
def block0n5918 := block0n2959 + (block2959n2959 <<< 68412080)
theorem block0n5918eq : catRows 23120 (row 20 34 34 P) 5918 0 = block0n5918 :=
  PivotSteps.join 23120 (row 20 34 34 P) 2959 2959 0 block0n2959 block2959n2959 block0n2959eq block2959n2959eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5918n92 := eval% (catRows 23120 (row 20 34 34 P) 92 5918)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5918n92eq : catRows 23120 (row 20 34 34 P) 92 5918 = block5918n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6010n92 := eval% (catRows 23120 (row 20 34 34 P) 92 6010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6010n92eq : catRows 23120 (row 20 34 34 P) 92 6010 = block6010n92 := by decide +kernel
def block5918n184 := block5918n92 + (block6010n92 <<< 2127040)
theorem block5918n184eq : catRows 23120 (row 20 34 34 P) 184 5918 = block5918n184 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 92 5918 block5918n92 block6010n92 block5918n92eq block6010n92eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6102n92 := eval% (catRows 23120 (row 20 34 34 P) 92 6102)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6102n92eq : catRows 23120 (row 20 34 34 P) 92 6102 = block6102n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6194n93 := eval% (catRows 23120 (row 20 34 34 P) 93 6194)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6194n93eq : catRows 23120 (row 20 34 34 P) 93 6194 = block6194n93 := by decide +kernel
def block6102n185 := block6102n92 + (block6194n93 <<< 2127040)
theorem block6102n185eq : catRows 23120 (row 20 34 34 P) 185 6102 = block6102n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 6102 block6102n92 block6194n93 block6102n92eq block6194n93eq
def block5918n369 := block5918n184 + (block6102n185 <<< 4254080)
theorem block5918n369eq : catRows 23120 (row 20 34 34 P) 369 5918 = block5918n369 :=
  PivotSteps.join 23120 (row 20 34 34 P) 184 185 5918 block5918n184 block6102n185 block5918n184eq block6102n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6287n92 := eval% (catRows 23120 (row 20 34 34 P) 92 6287)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6287n92eq : catRows 23120 (row 20 34 34 P) 92 6287 = block6287n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6379n93 := eval% (catRows 23120 (row 20 34 34 P) 93 6379)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6379n93eq : catRows 23120 (row 20 34 34 P) 93 6379 = block6379n93 := by decide +kernel
def block6287n185 := block6287n92 + (block6379n93 <<< 2127040)
theorem block6287n185eq : catRows 23120 (row 20 34 34 P) 185 6287 = block6287n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 6287 block6287n92 block6379n93 block6287n92eq block6379n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6472n92 := eval% (catRows 23120 (row 20 34 34 P) 92 6472)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6472n92eq : catRows 23120 (row 20 34 34 P) 92 6472 = block6472n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6564n93 := eval% (catRows 23120 (row 20 34 34 P) 93 6564)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6564n93eq : catRows 23120 (row 20 34 34 P) 93 6564 = block6564n93 := by decide +kernel
def block6472n185 := block6472n92 + (block6564n93 <<< 2127040)
theorem block6472n185eq : catRows 23120 (row 20 34 34 P) 185 6472 = block6472n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 6472 block6472n92 block6564n93 block6472n92eq block6564n93eq
def block6287n370 := block6287n185 + (block6472n185 <<< 4277200)
theorem block6287n370eq : catRows 23120 (row 20 34 34 P) 370 6287 = block6287n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 6287 block6287n185 block6472n185 block6287n185eq block6472n185eq
def block5918n739 := block5918n369 + (block6287n370 <<< 8531280)
theorem block5918n739eq : catRows 23120 (row 20 34 34 P) 739 5918 = block5918n739 :=
  PivotSteps.join 23120 (row 20 34 34 P) 369 370 5918 block5918n369 block6287n370 block5918n369eq block6287n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6657n92 := eval% (catRows 23120 (row 20 34 34 P) 92 6657)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6657n92eq : catRows 23120 (row 20 34 34 P) 92 6657 = block6657n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6749n93 := eval% (catRows 23120 (row 20 34 34 P) 93 6749)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6749n93eq : catRows 23120 (row 20 34 34 P) 93 6749 = block6749n93 := by decide +kernel
def block6657n185 := block6657n92 + (block6749n93 <<< 2127040)
theorem block6657n185eq : catRows 23120 (row 20 34 34 P) 185 6657 = block6657n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 6657 block6657n92 block6749n93 block6657n92eq block6749n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6842n92 := eval% (catRows 23120 (row 20 34 34 P) 92 6842)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6842n92eq : catRows 23120 (row 20 34 34 P) 92 6842 = block6842n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6934n93 := eval% (catRows 23120 (row 20 34 34 P) 93 6934)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6934n93eq : catRows 23120 (row 20 34 34 P) 93 6934 = block6934n93 := by decide +kernel
def block6842n185 := block6842n92 + (block6934n93 <<< 2127040)
theorem block6842n185eq : catRows 23120 (row 20 34 34 P) 185 6842 = block6842n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 6842 block6842n92 block6934n93 block6842n92eq block6934n93eq
def block6657n370 := block6657n185 + (block6842n185 <<< 4277200)
theorem block6657n370eq : catRows 23120 (row 20 34 34 P) 370 6657 = block6657n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 6657 block6657n185 block6842n185 block6657n185eq block6842n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7027n92 := eval% (catRows 23120 (row 20 34 34 P) 92 7027)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7027n92eq : catRows 23120 (row 20 34 34 P) 92 7027 = block7027n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7119n93 := eval% (catRows 23120 (row 20 34 34 P) 93 7119)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7119n93eq : catRows 23120 (row 20 34 34 P) 93 7119 = block7119n93 := by decide +kernel
def block7027n185 := block7027n92 + (block7119n93 <<< 2127040)
theorem block7027n185eq : catRows 23120 (row 20 34 34 P) 185 7027 = block7027n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 7027 block7027n92 block7119n93 block7027n92eq block7119n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7212n92 := eval% (catRows 23120 (row 20 34 34 P) 92 7212)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7212n92eq : catRows 23120 (row 20 34 34 P) 92 7212 = block7212n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7304n93 := eval% (catRows 23120 (row 20 34 34 P) 93 7304)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7304n93eq : catRows 23120 (row 20 34 34 P) 93 7304 = block7304n93 := by decide +kernel
def block7212n185 := block7212n92 + (block7304n93 <<< 2127040)
theorem block7212n185eq : catRows 23120 (row 20 34 34 P) 185 7212 = block7212n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 7212 block7212n92 block7304n93 block7212n92eq block7304n93eq
def block7027n370 := block7027n185 + (block7212n185 <<< 4277200)
theorem block7027n370eq : catRows 23120 (row 20 34 34 P) 370 7027 = block7027n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 7027 block7027n185 block7212n185 block7027n185eq block7212n185eq
def block6657n740 := block6657n370 + (block7027n370 <<< 8554400)
theorem block6657n740eq : catRows 23120 (row 20 34 34 P) 740 6657 = block6657n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 6657 block6657n370 block7027n370 block6657n370eq block7027n370eq
def block5918n1479 := block5918n739 + (block6657n740 <<< 17085680)
theorem block5918n1479eq : catRows 23120 (row 20 34 34 P) 1479 5918 = block5918n1479 :=
  PivotSteps.join 23120 (row 20 34 34 P) 739 740 5918 block5918n739 block6657n740 block5918n739eq block6657n740eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7397n92 := eval% (catRows 23120 (row 20 34 34 P) 92 7397)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7397n92eq : catRows 23120 (row 20 34 34 P) 92 7397 = block7397n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7489n93 := eval% (catRows 23120 (row 20 34 34 P) 93 7489)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7489n93eq : catRows 23120 (row 20 34 34 P) 93 7489 = block7489n93 := by decide +kernel
def block7397n185 := block7397n92 + (block7489n93 <<< 2127040)
theorem block7397n185eq : catRows 23120 (row 20 34 34 P) 185 7397 = block7397n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 7397 block7397n92 block7489n93 block7397n92eq block7489n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7582n92 := eval% (catRows 23120 (row 20 34 34 P) 92 7582)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7582n92eq : catRows 23120 (row 20 34 34 P) 92 7582 = block7582n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7674n93 := eval% (catRows 23120 (row 20 34 34 P) 93 7674)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7674n93eq : catRows 23120 (row 20 34 34 P) 93 7674 = block7674n93 := by decide +kernel
def block7582n185 := block7582n92 + (block7674n93 <<< 2127040)
theorem block7582n185eq : catRows 23120 (row 20 34 34 P) 185 7582 = block7582n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 7582 block7582n92 block7674n93 block7582n92eq block7674n93eq
def block7397n370 := block7397n185 + (block7582n185 <<< 4277200)
theorem block7397n370eq : catRows 23120 (row 20 34 34 P) 370 7397 = block7397n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 7397 block7397n185 block7582n185 block7397n185eq block7582n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7767n92 := eval% (catRows 23120 (row 20 34 34 P) 92 7767)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7767n92eq : catRows 23120 (row 20 34 34 P) 92 7767 = block7767n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7859n93 := eval% (catRows 23120 (row 20 34 34 P) 93 7859)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7859n93eq : catRows 23120 (row 20 34 34 P) 93 7859 = block7859n93 := by decide +kernel
def block7767n185 := block7767n92 + (block7859n93 <<< 2127040)
theorem block7767n185eq : catRows 23120 (row 20 34 34 P) 185 7767 = block7767n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 7767 block7767n92 block7859n93 block7767n92eq block7859n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7952n92 := eval% (catRows 23120 (row 20 34 34 P) 92 7952)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7952n92eq : catRows 23120 (row 20 34 34 P) 92 7952 = block7952n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8044n93 := eval% (catRows 23120 (row 20 34 34 P) 93 8044)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8044n93eq : catRows 23120 (row 20 34 34 P) 93 8044 = block8044n93 := by decide +kernel
def block7952n185 := block7952n92 + (block8044n93 <<< 2127040)
theorem block7952n185eq : catRows 23120 (row 20 34 34 P) 185 7952 = block7952n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 7952 block7952n92 block8044n93 block7952n92eq block8044n93eq
def block7767n370 := block7767n185 + (block7952n185 <<< 4277200)
theorem block7767n370eq : catRows 23120 (row 20 34 34 P) 370 7767 = block7767n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 7767 block7767n185 block7952n185 block7767n185eq block7952n185eq
def block7397n740 := block7397n370 + (block7767n370 <<< 8554400)
theorem block7397n740eq : catRows 23120 (row 20 34 34 P) 740 7397 = block7397n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 7397 block7397n370 block7767n370 block7397n370eq block7767n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8137n92 := eval% (catRows 23120 (row 20 34 34 P) 92 8137)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8137n92eq : catRows 23120 (row 20 34 34 P) 92 8137 = block8137n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8229n93 := eval% (catRows 23120 (row 20 34 34 P) 93 8229)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8229n93eq : catRows 23120 (row 20 34 34 P) 93 8229 = block8229n93 := by decide +kernel
def block8137n185 := block8137n92 + (block8229n93 <<< 2127040)
theorem block8137n185eq : catRows 23120 (row 20 34 34 P) 185 8137 = block8137n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 8137 block8137n92 block8229n93 block8137n92eq block8229n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8322n92 := eval% (catRows 23120 (row 20 34 34 P) 92 8322)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8322n92eq : catRows 23120 (row 20 34 34 P) 92 8322 = block8322n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8414n93 := eval% (catRows 23120 (row 20 34 34 P) 93 8414)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8414n93eq : catRows 23120 (row 20 34 34 P) 93 8414 = block8414n93 := by decide +kernel
def block8322n185 := block8322n92 + (block8414n93 <<< 2127040)
theorem block8322n185eq : catRows 23120 (row 20 34 34 P) 185 8322 = block8322n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 8322 block8322n92 block8414n93 block8322n92eq block8414n93eq
def block8137n370 := block8137n185 + (block8322n185 <<< 4277200)
theorem block8137n370eq : catRows 23120 (row 20 34 34 P) 370 8137 = block8137n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 8137 block8137n185 block8322n185 block8137n185eq block8322n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8507n92 := eval% (catRows 23120 (row 20 34 34 P) 92 8507)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8507n92eq : catRows 23120 (row 20 34 34 P) 92 8507 = block8507n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8599n93 := eval% (catRows 23120 (row 20 34 34 P) 93 8599)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8599n93eq : catRows 23120 (row 20 34 34 P) 93 8599 = block8599n93 := by decide +kernel
def block8507n185 := block8507n92 + (block8599n93 <<< 2127040)
theorem block8507n185eq : catRows 23120 (row 20 34 34 P) 185 8507 = block8507n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 8507 block8507n92 block8599n93 block8507n92eq block8599n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8692n92 := eval% (catRows 23120 (row 20 34 34 P) 92 8692)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8692n92eq : catRows 23120 (row 20 34 34 P) 92 8692 = block8692n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8784n93 := eval% (catRows 23120 (row 20 34 34 P) 93 8784)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8784n93eq : catRows 23120 (row 20 34 34 P) 93 8784 = block8784n93 := by decide +kernel
def block8692n185 := block8692n92 + (block8784n93 <<< 2127040)
theorem block8692n185eq : catRows 23120 (row 20 34 34 P) 185 8692 = block8692n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 8692 block8692n92 block8784n93 block8692n92eq block8784n93eq
def block8507n370 := block8507n185 + (block8692n185 <<< 4277200)
theorem block8507n370eq : catRows 23120 (row 20 34 34 P) 370 8507 = block8507n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 8507 block8507n185 block8692n185 block8507n185eq block8692n185eq
def block8137n740 := block8137n370 + (block8507n370 <<< 8554400)
theorem block8137n740eq : catRows 23120 (row 20 34 34 P) 740 8137 = block8137n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 8137 block8137n370 block8507n370 block8137n370eq block8507n370eq
def block7397n1480 := block7397n740 + (block8137n740 <<< 17108800)
theorem block7397n1480eq : catRows 23120 (row 20 34 34 P) 1480 7397 = block7397n1480 :=
  PivotSteps.join 23120 (row 20 34 34 P) 740 740 7397 block7397n740 block8137n740 block7397n740eq block8137n740eq
def block5918n2959 := block5918n1479 + (block7397n1480 <<< 34194480)
theorem block5918n2959eq : catRows 23120 (row 20 34 34 P) 2959 5918 = block5918n2959 :=
  PivotSteps.join 23120 (row 20 34 34 P) 1479 1480 5918 block5918n1479 block7397n1480 block5918n1479eq block7397n1480eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8877n92 := eval% (catRows 23120 (row 20 34 34 P) 92 8877)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8877n92eq : catRows 23120 (row 20 34 34 P) 92 8877 = block8877n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8969n92 := eval% (catRows 23120 (row 20 34 34 P) 92 8969)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8969n92eq : catRows 23120 (row 20 34 34 P) 92 8969 = block8969n92 := by decide +kernel
def block8877n184 := block8877n92 + (block8969n92 <<< 2127040)
theorem block8877n184eq : catRows 23120 (row 20 34 34 P) 184 8877 = block8877n184 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 92 8877 block8877n92 block8969n92 block8877n92eq block8969n92eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9061n92 := eval% (catRows 23120 (row 20 34 34 P) 92 9061)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9061n92eq : catRows 23120 (row 20 34 34 P) 92 9061 = block9061n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9153n93 := eval% (catRows 23120 (row 20 34 34 P) 93 9153)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9153n93eq : catRows 23120 (row 20 34 34 P) 93 9153 = block9153n93 := by decide +kernel
def block9061n185 := block9061n92 + (block9153n93 <<< 2127040)
theorem block9061n185eq : catRows 23120 (row 20 34 34 P) 185 9061 = block9061n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 9061 block9061n92 block9153n93 block9061n92eq block9153n93eq
def block8877n369 := block8877n184 + (block9061n185 <<< 4254080)
theorem block8877n369eq : catRows 23120 (row 20 34 34 P) 369 8877 = block8877n369 :=
  PivotSteps.join 23120 (row 20 34 34 P) 184 185 8877 block8877n184 block9061n185 block8877n184eq block9061n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9246n92 := eval% (catRows 23120 (row 20 34 34 P) 92 9246)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9246n92eq : catRows 23120 (row 20 34 34 P) 92 9246 = block9246n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9338n93 := eval% (catRows 23120 (row 20 34 34 P) 93 9338)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9338n93eq : catRows 23120 (row 20 34 34 P) 93 9338 = block9338n93 := by decide +kernel
def block9246n185 := block9246n92 + (block9338n93 <<< 2127040)
theorem block9246n185eq : catRows 23120 (row 20 34 34 P) 185 9246 = block9246n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 9246 block9246n92 block9338n93 block9246n92eq block9338n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9431n92 := eval% (catRows 23120 (row 20 34 34 P) 92 9431)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9431n92eq : catRows 23120 (row 20 34 34 P) 92 9431 = block9431n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9523n93 := eval% (catRows 23120 (row 20 34 34 P) 93 9523)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9523n93eq : catRows 23120 (row 20 34 34 P) 93 9523 = block9523n93 := by decide +kernel
def block9431n185 := block9431n92 + (block9523n93 <<< 2127040)
theorem block9431n185eq : catRows 23120 (row 20 34 34 P) 185 9431 = block9431n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 9431 block9431n92 block9523n93 block9431n92eq block9523n93eq
def block9246n370 := block9246n185 + (block9431n185 <<< 4277200)
theorem block9246n370eq : catRows 23120 (row 20 34 34 P) 370 9246 = block9246n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 9246 block9246n185 block9431n185 block9246n185eq block9431n185eq
def block8877n739 := block8877n369 + (block9246n370 <<< 8531280)
theorem block8877n739eq : catRows 23120 (row 20 34 34 P) 739 8877 = block8877n739 :=
  PivotSteps.join 23120 (row 20 34 34 P) 369 370 8877 block8877n369 block9246n370 block8877n369eq block9246n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9616n92 := eval% (catRows 23120 (row 20 34 34 P) 92 9616)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9616n92eq : catRows 23120 (row 20 34 34 P) 92 9616 = block9616n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9708n93 := eval% (catRows 23120 (row 20 34 34 P) 93 9708)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9708n93eq : catRows 23120 (row 20 34 34 P) 93 9708 = block9708n93 := by decide +kernel
def block9616n185 := block9616n92 + (block9708n93 <<< 2127040)
theorem block9616n185eq : catRows 23120 (row 20 34 34 P) 185 9616 = block9616n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 9616 block9616n92 block9708n93 block9616n92eq block9708n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9801n92 := eval% (catRows 23120 (row 20 34 34 P) 92 9801)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9801n92eq : catRows 23120 (row 20 34 34 P) 92 9801 = block9801n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9893n93 := eval% (catRows 23120 (row 20 34 34 P) 93 9893)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9893n93eq : catRows 23120 (row 20 34 34 P) 93 9893 = block9893n93 := by decide +kernel
def block9801n185 := block9801n92 + (block9893n93 <<< 2127040)
theorem block9801n185eq : catRows 23120 (row 20 34 34 P) 185 9801 = block9801n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 9801 block9801n92 block9893n93 block9801n92eq block9893n93eq
def block9616n370 := block9616n185 + (block9801n185 <<< 4277200)
theorem block9616n370eq : catRows 23120 (row 20 34 34 P) 370 9616 = block9616n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 9616 block9616n185 block9801n185 block9616n185eq block9801n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9986n92 := eval% (catRows 23120 (row 20 34 34 P) 92 9986)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9986n92eq : catRows 23120 (row 20 34 34 P) 92 9986 = block9986n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10078n93 := eval% (catRows 23120 (row 20 34 34 P) 93 10078)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10078n93eq : catRows 23120 (row 20 34 34 P) 93 10078 = block10078n93 := by decide +kernel
def block9986n185 := block9986n92 + (block10078n93 <<< 2127040)
theorem block9986n185eq : catRows 23120 (row 20 34 34 P) 185 9986 = block9986n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 9986 block9986n92 block10078n93 block9986n92eq block10078n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10171n92 := eval% (catRows 23120 (row 20 34 34 P) 92 10171)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10171n92eq : catRows 23120 (row 20 34 34 P) 92 10171 = block10171n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10263n93 := eval% (catRows 23120 (row 20 34 34 P) 93 10263)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10263n93eq : catRows 23120 (row 20 34 34 P) 93 10263 = block10263n93 := by decide +kernel
def block10171n185 := block10171n92 + (block10263n93 <<< 2127040)
theorem block10171n185eq : catRows 23120 (row 20 34 34 P) 185 10171 = block10171n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 10171 block10171n92 block10263n93 block10171n92eq block10263n93eq
def block9986n370 := block9986n185 + (block10171n185 <<< 4277200)
theorem block9986n370eq : catRows 23120 (row 20 34 34 P) 370 9986 = block9986n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 9986 block9986n185 block10171n185 block9986n185eq block10171n185eq
def block9616n740 := block9616n370 + (block9986n370 <<< 8554400)
theorem block9616n740eq : catRows 23120 (row 20 34 34 P) 740 9616 = block9616n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 9616 block9616n370 block9986n370 block9616n370eq block9986n370eq
def block8877n1479 := block8877n739 + (block9616n740 <<< 17085680)
theorem block8877n1479eq : catRows 23120 (row 20 34 34 P) 1479 8877 = block8877n1479 :=
  PivotSteps.join 23120 (row 20 34 34 P) 739 740 8877 block8877n739 block9616n740 block8877n739eq block9616n740eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10356n92 := eval% (catRows 23120 (row 20 34 34 P) 92 10356)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10356n92eq : catRows 23120 (row 20 34 34 P) 92 10356 = block10356n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10448n93 := eval% (catRows 23120 (row 20 34 34 P) 93 10448)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10448n93eq : catRows 23120 (row 20 34 34 P) 93 10448 = block10448n93 := by decide +kernel
def block10356n185 := block10356n92 + (block10448n93 <<< 2127040)
theorem block10356n185eq : catRows 23120 (row 20 34 34 P) 185 10356 = block10356n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 10356 block10356n92 block10448n93 block10356n92eq block10448n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10541n92 := eval% (catRows 23120 (row 20 34 34 P) 92 10541)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10541n92eq : catRows 23120 (row 20 34 34 P) 92 10541 = block10541n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10633n93 := eval% (catRows 23120 (row 20 34 34 P) 93 10633)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10633n93eq : catRows 23120 (row 20 34 34 P) 93 10633 = block10633n93 := by decide +kernel
def block10541n185 := block10541n92 + (block10633n93 <<< 2127040)
theorem block10541n185eq : catRows 23120 (row 20 34 34 P) 185 10541 = block10541n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 10541 block10541n92 block10633n93 block10541n92eq block10633n93eq
def block10356n370 := block10356n185 + (block10541n185 <<< 4277200)
theorem block10356n370eq : catRows 23120 (row 20 34 34 P) 370 10356 = block10356n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 10356 block10356n185 block10541n185 block10356n185eq block10541n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10726n92 := eval% (catRows 23120 (row 20 34 34 P) 92 10726)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10726n92eq : catRows 23120 (row 20 34 34 P) 92 10726 = block10726n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10818n93 := eval% (catRows 23120 (row 20 34 34 P) 93 10818)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10818n93eq : catRows 23120 (row 20 34 34 P) 93 10818 = block10818n93 := by decide +kernel
def block10726n185 := block10726n92 + (block10818n93 <<< 2127040)
theorem block10726n185eq : catRows 23120 (row 20 34 34 P) 185 10726 = block10726n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 10726 block10726n92 block10818n93 block10726n92eq block10818n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10911n92 := eval% (catRows 23120 (row 20 34 34 P) 92 10911)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10911n92eq : catRows 23120 (row 20 34 34 P) 92 10911 = block10911n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11003n93 := eval% (catRows 23120 (row 20 34 34 P) 93 11003)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11003n93eq : catRows 23120 (row 20 34 34 P) 93 11003 = block11003n93 := by decide +kernel
def block10911n185 := block10911n92 + (block11003n93 <<< 2127040)
theorem block10911n185eq : catRows 23120 (row 20 34 34 P) 185 10911 = block10911n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 10911 block10911n92 block11003n93 block10911n92eq block11003n93eq
def block10726n370 := block10726n185 + (block10911n185 <<< 4277200)
theorem block10726n370eq : catRows 23120 (row 20 34 34 P) 370 10726 = block10726n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 10726 block10726n185 block10911n185 block10726n185eq block10911n185eq
def block10356n740 := block10356n370 + (block10726n370 <<< 8554400)
theorem block10356n740eq : catRows 23120 (row 20 34 34 P) 740 10356 = block10356n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 10356 block10356n370 block10726n370 block10356n370eq block10726n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11096n92 := eval% (catRows 23120 (row 20 34 34 P) 92 11096)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11096n92eq : catRows 23120 (row 20 34 34 P) 92 11096 = block11096n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11188n93 := eval% (catRows 23120 (row 20 34 34 P) 93 11188)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11188n93eq : catRows 23120 (row 20 34 34 P) 93 11188 = block11188n93 := by decide +kernel
def block11096n185 := block11096n92 + (block11188n93 <<< 2127040)
theorem block11096n185eq : catRows 23120 (row 20 34 34 P) 185 11096 = block11096n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 11096 block11096n92 block11188n93 block11096n92eq block11188n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11281n92 := eval% (catRows 23120 (row 20 34 34 P) 92 11281)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11281n92eq : catRows 23120 (row 20 34 34 P) 92 11281 = block11281n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11373n93 := eval% (catRows 23120 (row 20 34 34 P) 93 11373)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11373n93eq : catRows 23120 (row 20 34 34 P) 93 11373 = block11373n93 := by decide +kernel
def block11281n185 := block11281n92 + (block11373n93 <<< 2127040)
theorem block11281n185eq : catRows 23120 (row 20 34 34 P) 185 11281 = block11281n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 11281 block11281n92 block11373n93 block11281n92eq block11373n93eq
def block11096n370 := block11096n185 + (block11281n185 <<< 4277200)
theorem block11096n370eq : catRows 23120 (row 20 34 34 P) 370 11096 = block11096n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 11096 block11096n185 block11281n185 block11096n185eq block11281n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11466n92 := eval% (catRows 23120 (row 20 34 34 P) 92 11466)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11466n92eq : catRows 23120 (row 20 34 34 P) 92 11466 = block11466n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11558n93 := eval% (catRows 23120 (row 20 34 34 P) 93 11558)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11558n93eq : catRows 23120 (row 20 34 34 P) 93 11558 = block11558n93 := by decide +kernel
def block11466n185 := block11466n92 + (block11558n93 <<< 2127040)
theorem block11466n185eq : catRows 23120 (row 20 34 34 P) 185 11466 = block11466n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 11466 block11466n92 block11558n93 block11466n92eq block11558n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11651n92 := eval% (catRows 23120 (row 20 34 34 P) 92 11651)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11651n92eq : catRows 23120 (row 20 34 34 P) 92 11651 = block11651n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11743n93 := eval% (catRows 23120 (row 20 34 34 P) 93 11743)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11743n93eq : catRows 23120 (row 20 34 34 P) 93 11743 = block11743n93 := by decide +kernel
def block11651n185 := block11651n92 + (block11743n93 <<< 2127040)
theorem block11651n185eq : catRows 23120 (row 20 34 34 P) 185 11651 = block11651n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 11651 block11651n92 block11743n93 block11651n92eq block11743n93eq
def block11466n370 := block11466n185 + (block11651n185 <<< 4277200)
theorem block11466n370eq : catRows 23120 (row 20 34 34 P) 370 11466 = block11466n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 11466 block11466n185 block11651n185 block11466n185eq block11651n185eq
def block11096n740 := block11096n370 + (block11466n370 <<< 8554400)
theorem block11096n740eq : catRows 23120 (row 20 34 34 P) 740 11096 = block11096n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 11096 block11096n370 block11466n370 block11096n370eq block11466n370eq
def block10356n1480 := block10356n740 + (block11096n740 <<< 17108800)
theorem block10356n1480eq : catRows 23120 (row 20 34 34 P) 1480 10356 = block10356n1480 :=
  PivotSteps.join 23120 (row 20 34 34 P) 740 740 10356 block10356n740 block11096n740 block10356n740eq block11096n740eq
def block8877n2959 := block8877n1479 + (block10356n1480 <<< 34194480)
theorem block8877n2959eq : catRows 23120 (row 20 34 34 P) 2959 8877 = block8877n2959 :=
  PivotSteps.join 23120 (row 20 34 34 P) 1479 1480 8877 block8877n1479 block10356n1480 block8877n1479eq block10356n1480eq
def block5918n5918 := block5918n2959 + (block8877n2959 <<< 68412080)
theorem block5918n5918eq : catRows 23120 (row 20 34 34 P) 5918 5918 = block5918n5918 :=
  PivotSteps.join 23120 (row 20 34 34 P) 2959 2959 5918 block5918n2959 block8877n2959 block5918n2959eq block8877n2959eq
def block0n11836 := block0n5918 + (block5918n5918 <<< 136824160)
theorem block0n11836eq : catRows 23120 (row 20 34 34 P) 11836 0 = block0n11836 :=
  PivotSteps.join 23120 (row 20 34 34 P) 5918 5918 0 block0n5918 block5918n5918 block0n5918eq block5918n5918eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11836n92 := eval% (catRows 23120 (row 20 34 34 P) 92 11836)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11836n92eq : catRows 23120 (row 20 34 34 P) 92 11836 = block11836n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11928n92 := eval% (catRows 23120 (row 20 34 34 P) 92 11928)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11928n92eq : catRows 23120 (row 20 34 34 P) 92 11928 = block11928n92 := by decide +kernel
def block11836n184 := block11836n92 + (block11928n92 <<< 2127040)
theorem block11836n184eq : catRows 23120 (row 20 34 34 P) 184 11836 = block11836n184 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 92 11836 block11836n92 block11928n92 block11836n92eq block11928n92eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12020n92 := eval% (catRows 23120 (row 20 34 34 P) 92 12020)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12020n92eq : catRows 23120 (row 20 34 34 P) 92 12020 = block12020n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12112n93 := eval% (catRows 23120 (row 20 34 34 P) 93 12112)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12112n93eq : catRows 23120 (row 20 34 34 P) 93 12112 = block12112n93 := by decide +kernel
def block12020n185 := block12020n92 + (block12112n93 <<< 2127040)
theorem block12020n185eq : catRows 23120 (row 20 34 34 P) 185 12020 = block12020n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 12020 block12020n92 block12112n93 block12020n92eq block12112n93eq
def block11836n369 := block11836n184 + (block12020n185 <<< 4254080)
theorem block11836n369eq : catRows 23120 (row 20 34 34 P) 369 11836 = block11836n369 :=
  PivotSteps.join 23120 (row 20 34 34 P) 184 185 11836 block11836n184 block12020n185 block11836n184eq block12020n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12205n92 := eval% (catRows 23120 (row 20 34 34 P) 92 12205)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12205n92eq : catRows 23120 (row 20 34 34 P) 92 12205 = block12205n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12297n93 := eval% (catRows 23120 (row 20 34 34 P) 93 12297)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12297n93eq : catRows 23120 (row 20 34 34 P) 93 12297 = block12297n93 := by decide +kernel
def block12205n185 := block12205n92 + (block12297n93 <<< 2127040)
theorem block12205n185eq : catRows 23120 (row 20 34 34 P) 185 12205 = block12205n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 12205 block12205n92 block12297n93 block12205n92eq block12297n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12390n92 := eval% (catRows 23120 (row 20 34 34 P) 92 12390)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12390n92eq : catRows 23120 (row 20 34 34 P) 92 12390 = block12390n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12482n93 := eval% (catRows 23120 (row 20 34 34 P) 93 12482)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12482n93eq : catRows 23120 (row 20 34 34 P) 93 12482 = block12482n93 := by decide +kernel
def block12390n185 := block12390n92 + (block12482n93 <<< 2127040)
theorem block12390n185eq : catRows 23120 (row 20 34 34 P) 185 12390 = block12390n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 12390 block12390n92 block12482n93 block12390n92eq block12482n93eq
def block12205n370 := block12205n185 + (block12390n185 <<< 4277200)
theorem block12205n370eq : catRows 23120 (row 20 34 34 P) 370 12205 = block12205n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 12205 block12205n185 block12390n185 block12205n185eq block12390n185eq
def block11836n739 := block11836n369 + (block12205n370 <<< 8531280)
theorem block11836n739eq : catRows 23120 (row 20 34 34 P) 739 11836 = block11836n739 :=
  PivotSteps.join 23120 (row 20 34 34 P) 369 370 11836 block11836n369 block12205n370 block11836n369eq block12205n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12575n92 := eval% (catRows 23120 (row 20 34 34 P) 92 12575)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12575n92eq : catRows 23120 (row 20 34 34 P) 92 12575 = block12575n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12667n93 := eval% (catRows 23120 (row 20 34 34 P) 93 12667)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12667n93eq : catRows 23120 (row 20 34 34 P) 93 12667 = block12667n93 := by decide +kernel
def block12575n185 := block12575n92 + (block12667n93 <<< 2127040)
theorem block12575n185eq : catRows 23120 (row 20 34 34 P) 185 12575 = block12575n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 12575 block12575n92 block12667n93 block12575n92eq block12667n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12760n92 := eval% (catRows 23120 (row 20 34 34 P) 92 12760)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12760n92eq : catRows 23120 (row 20 34 34 P) 92 12760 = block12760n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12852n93 := eval% (catRows 23120 (row 20 34 34 P) 93 12852)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12852n93eq : catRows 23120 (row 20 34 34 P) 93 12852 = block12852n93 := by decide +kernel
def block12760n185 := block12760n92 + (block12852n93 <<< 2127040)
theorem block12760n185eq : catRows 23120 (row 20 34 34 P) 185 12760 = block12760n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 12760 block12760n92 block12852n93 block12760n92eq block12852n93eq
def block12575n370 := block12575n185 + (block12760n185 <<< 4277200)
theorem block12575n370eq : catRows 23120 (row 20 34 34 P) 370 12575 = block12575n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 12575 block12575n185 block12760n185 block12575n185eq block12760n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12945n92 := eval% (catRows 23120 (row 20 34 34 P) 92 12945)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12945n92eq : catRows 23120 (row 20 34 34 P) 92 12945 = block12945n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13037n93 := eval% (catRows 23120 (row 20 34 34 P) 93 13037)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13037n93eq : catRows 23120 (row 20 34 34 P) 93 13037 = block13037n93 := by decide +kernel
def block12945n185 := block12945n92 + (block13037n93 <<< 2127040)
theorem block12945n185eq : catRows 23120 (row 20 34 34 P) 185 12945 = block12945n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 12945 block12945n92 block13037n93 block12945n92eq block13037n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13130n92 := eval% (catRows 23120 (row 20 34 34 P) 92 13130)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13130n92eq : catRows 23120 (row 20 34 34 P) 92 13130 = block13130n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13222n93 := eval% (catRows 23120 (row 20 34 34 P) 93 13222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13222n93eq : catRows 23120 (row 20 34 34 P) 93 13222 = block13222n93 := by decide +kernel
def block13130n185 := block13130n92 + (block13222n93 <<< 2127040)
theorem block13130n185eq : catRows 23120 (row 20 34 34 P) 185 13130 = block13130n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 13130 block13130n92 block13222n93 block13130n92eq block13222n93eq
def block12945n370 := block12945n185 + (block13130n185 <<< 4277200)
theorem block12945n370eq : catRows 23120 (row 20 34 34 P) 370 12945 = block12945n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 12945 block12945n185 block13130n185 block12945n185eq block13130n185eq
def block12575n740 := block12575n370 + (block12945n370 <<< 8554400)
theorem block12575n740eq : catRows 23120 (row 20 34 34 P) 740 12575 = block12575n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 12575 block12575n370 block12945n370 block12575n370eq block12945n370eq
def block11836n1479 := block11836n739 + (block12575n740 <<< 17085680)
theorem block11836n1479eq : catRows 23120 (row 20 34 34 P) 1479 11836 = block11836n1479 :=
  PivotSteps.join 23120 (row 20 34 34 P) 739 740 11836 block11836n739 block12575n740 block11836n739eq block12575n740eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13315n92 := eval% (catRows 23120 (row 20 34 34 P) 92 13315)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13315n92eq : catRows 23120 (row 20 34 34 P) 92 13315 = block13315n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13407n93 := eval% (catRows 23120 (row 20 34 34 P) 93 13407)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13407n93eq : catRows 23120 (row 20 34 34 P) 93 13407 = block13407n93 := by decide +kernel
def block13315n185 := block13315n92 + (block13407n93 <<< 2127040)
theorem block13315n185eq : catRows 23120 (row 20 34 34 P) 185 13315 = block13315n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 13315 block13315n92 block13407n93 block13315n92eq block13407n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13500n92 := eval% (catRows 23120 (row 20 34 34 P) 92 13500)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13500n92eq : catRows 23120 (row 20 34 34 P) 92 13500 = block13500n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13592n93 := eval% (catRows 23120 (row 20 34 34 P) 93 13592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13592n93eq : catRows 23120 (row 20 34 34 P) 93 13592 = block13592n93 := by decide +kernel
def block13500n185 := block13500n92 + (block13592n93 <<< 2127040)
theorem block13500n185eq : catRows 23120 (row 20 34 34 P) 185 13500 = block13500n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 13500 block13500n92 block13592n93 block13500n92eq block13592n93eq
def block13315n370 := block13315n185 + (block13500n185 <<< 4277200)
theorem block13315n370eq : catRows 23120 (row 20 34 34 P) 370 13315 = block13315n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 13315 block13315n185 block13500n185 block13315n185eq block13500n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13685n92 := eval% (catRows 23120 (row 20 34 34 P) 92 13685)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13685n92eq : catRows 23120 (row 20 34 34 P) 92 13685 = block13685n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13777n93 := eval% (catRows 23120 (row 20 34 34 P) 93 13777)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13777n93eq : catRows 23120 (row 20 34 34 P) 93 13777 = block13777n93 := by decide +kernel
def block13685n185 := block13685n92 + (block13777n93 <<< 2127040)
theorem block13685n185eq : catRows 23120 (row 20 34 34 P) 185 13685 = block13685n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 13685 block13685n92 block13777n93 block13685n92eq block13777n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13870n92 := eval% (catRows 23120 (row 20 34 34 P) 92 13870)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13870n92eq : catRows 23120 (row 20 34 34 P) 92 13870 = block13870n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13962n93 := eval% (catRows 23120 (row 20 34 34 P) 93 13962)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13962n93eq : catRows 23120 (row 20 34 34 P) 93 13962 = block13962n93 := by decide +kernel
def block13870n185 := block13870n92 + (block13962n93 <<< 2127040)
theorem block13870n185eq : catRows 23120 (row 20 34 34 P) 185 13870 = block13870n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 13870 block13870n92 block13962n93 block13870n92eq block13962n93eq
def block13685n370 := block13685n185 + (block13870n185 <<< 4277200)
theorem block13685n370eq : catRows 23120 (row 20 34 34 P) 370 13685 = block13685n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 13685 block13685n185 block13870n185 block13685n185eq block13870n185eq
def block13315n740 := block13315n370 + (block13685n370 <<< 8554400)
theorem block13315n740eq : catRows 23120 (row 20 34 34 P) 740 13315 = block13315n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 13315 block13315n370 block13685n370 block13315n370eq block13685n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14055n92 := eval% (catRows 23120 (row 20 34 34 P) 92 14055)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14055n92eq : catRows 23120 (row 20 34 34 P) 92 14055 = block14055n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14147n93 := eval% (catRows 23120 (row 20 34 34 P) 93 14147)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14147n93eq : catRows 23120 (row 20 34 34 P) 93 14147 = block14147n93 := by decide +kernel
def block14055n185 := block14055n92 + (block14147n93 <<< 2127040)
theorem block14055n185eq : catRows 23120 (row 20 34 34 P) 185 14055 = block14055n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 14055 block14055n92 block14147n93 block14055n92eq block14147n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14240n92 := eval% (catRows 23120 (row 20 34 34 P) 92 14240)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14240n92eq : catRows 23120 (row 20 34 34 P) 92 14240 = block14240n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14332n93 := eval% (catRows 23120 (row 20 34 34 P) 93 14332)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14332n93eq : catRows 23120 (row 20 34 34 P) 93 14332 = block14332n93 := by decide +kernel
def block14240n185 := block14240n92 + (block14332n93 <<< 2127040)
theorem block14240n185eq : catRows 23120 (row 20 34 34 P) 185 14240 = block14240n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 14240 block14240n92 block14332n93 block14240n92eq block14332n93eq
def block14055n370 := block14055n185 + (block14240n185 <<< 4277200)
theorem block14055n370eq : catRows 23120 (row 20 34 34 P) 370 14055 = block14055n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 14055 block14055n185 block14240n185 block14055n185eq block14240n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14425n92 := eval% (catRows 23120 (row 20 34 34 P) 92 14425)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14425n92eq : catRows 23120 (row 20 34 34 P) 92 14425 = block14425n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14517n93 := eval% (catRows 23120 (row 20 34 34 P) 93 14517)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14517n93eq : catRows 23120 (row 20 34 34 P) 93 14517 = block14517n93 := by decide +kernel
def block14425n185 := block14425n92 + (block14517n93 <<< 2127040)
theorem block14425n185eq : catRows 23120 (row 20 34 34 P) 185 14425 = block14425n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 14425 block14425n92 block14517n93 block14425n92eq block14517n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14610n92 := eval% (catRows 23120 (row 20 34 34 P) 92 14610)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14610n92eq : catRows 23120 (row 20 34 34 P) 92 14610 = block14610n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14702n93 := eval% (catRows 23120 (row 20 34 34 P) 93 14702)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14702n93eq : catRows 23120 (row 20 34 34 P) 93 14702 = block14702n93 := by decide +kernel
def block14610n185 := block14610n92 + (block14702n93 <<< 2127040)
theorem block14610n185eq : catRows 23120 (row 20 34 34 P) 185 14610 = block14610n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 14610 block14610n92 block14702n93 block14610n92eq block14702n93eq
def block14425n370 := block14425n185 + (block14610n185 <<< 4277200)
theorem block14425n370eq : catRows 23120 (row 20 34 34 P) 370 14425 = block14425n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 14425 block14425n185 block14610n185 block14425n185eq block14610n185eq
def block14055n740 := block14055n370 + (block14425n370 <<< 8554400)
theorem block14055n740eq : catRows 23120 (row 20 34 34 P) 740 14055 = block14055n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 14055 block14055n370 block14425n370 block14055n370eq block14425n370eq
def block13315n1480 := block13315n740 + (block14055n740 <<< 17108800)
theorem block13315n1480eq : catRows 23120 (row 20 34 34 P) 1480 13315 = block13315n1480 :=
  PivotSteps.join 23120 (row 20 34 34 P) 740 740 13315 block13315n740 block14055n740 block13315n740eq block14055n740eq
def block11836n2959 := block11836n1479 + (block13315n1480 <<< 34194480)
theorem block11836n2959eq : catRows 23120 (row 20 34 34 P) 2959 11836 = block11836n2959 :=
  PivotSteps.join 23120 (row 20 34 34 P) 1479 1480 11836 block11836n1479 block13315n1480 block11836n1479eq block13315n1480eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14795n92 := eval% (catRows 23120 (row 20 34 34 P) 92 14795)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14795n92eq : catRows 23120 (row 20 34 34 P) 92 14795 = block14795n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14887n92 := eval% (catRows 23120 (row 20 34 34 P) 92 14887)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14887n92eq : catRows 23120 (row 20 34 34 P) 92 14887 = block14887n92 := by decide +kernel
def block14795n184 := block14795n92 + (block14887n92 <<< 2127040)
theorem block14795n184eq : catRows 23120 (row 20 34 34 P) 184 14795 = block14795n184 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 92 14795 block14795n92 block14887n92 block14795n92eq block14887n92eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14979n92 := eval% (catRows 23120 (row 20 34 34 P) 92 14979)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14979n92eq : catRows 23120 (row 20 34 34 P) 92 14979 = block14979n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15071n93 := eval% (catRows 23120 (row 20 34 34 P) 93 15071)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15071n93eq : catRows 23120 (row 20 34 34 P) 93 15071 = block15071n93 := by decide +kernel
def block14979n185 := block14979n92 + (block15071n93 <<< 2127040)
theorem block14979n185eq : catRows 23120 (row 20 34 34 P) 185 14979 = block14979n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 14979 block14979n92 block15071n93 block14979n92eq block15071n93eq
def block14795n369 := block14795n184 + (block14979n185 <<< 4254080)
theorem block14795n369eq : catRows 23120 (row 20 34 34 P) 369 14795 = block14795n369 :=
  PivotSteps.join 23120 (row 20 34 34 P) 184 185 14795 block14795n184 block14979n185 block14795n184eq block14979n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15164n92 := eval% (catRows 23120 (row 20 34 34 P) 92 15164)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15164n92eq : catRows 23120 (row 20 34 34 P) 92 15164 = block15164n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15256n93 := eval% (catRows 23120 (row 20 34 34 P) 93 15256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15256n93eq : catRows 23120 (row 20 34 34 P) 93 15256 = block15256n93 := by decide +kernel
def block15164n185 := block15164n92 + (block15256n93 <<< 2127040)
theorem block15164n185eq : catRows 23120 (row 20 34 34 P) 185 15164 = block15164n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 15164 block15164n92 block15256n93 block15164n92eq block15256n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15349n92 := eval% (catRows 23120 (row 20 34 34 P) 92 15349)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15349n92eq : catRows 23120 (row 20 34 34 P) 92 15349 = block15349n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15441n93 := eval% (catRows 23120 (row 20 34 34 P) 93 15441)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15441n93eq : catRows 23120 (row 20 34 34 P) 93 15441 = block15441n93 := by decide +kernel
def block15349n185 := block15349n92 + (block15441n93 <<< 2127040)
theorem block15349n185eq : catRows 23120 (row 20 34 34 P) 185 15349 = block15349n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 15349 block15349n92 block15441n93 block15349n92eq block15441n93eq
def block15164n370 := block15164n185 + (block15349n185 <<< 4277200)
theorem block15164n370eq : catRows 23120 (row 20 34 34 P) 370 15164 = block15164n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 15164 block15164n185 block15349n185 block15164n185eq block15349n185eq
def block14795n739 := block14795n369 + (block15164n370 <<< 8531280)
theorem block14795n739eq : catRows 23120 (row 20 34 34 P) 739 14795 = block14795n739 :=
  PivotSteps.join 23120 (row 20 34 34 P) 369 370 14795 block14795n369 block15164n370 block14795n369eq block15164n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15534n92 := eval% (catRows 23120 (row 20 34 34 P) 92 15534)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15534n92eq : catRows 23120 (row 20 34 34 P) 92 15534 = block15534n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15626n93 := eval% (catRows 23120 (row 20 34 34 P) 93 15626)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15626n93eq : catRows 23120 (row 20 34 34 P) 93 15626 = block15626n93 := by decide +kernel
def block15534n185 := block15534n92 + (block15626n93 <<< 2127040)
theorem block15534n185eq : catRows 23120 (row 20 34 34 P) 185 15534 = block15534n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 15534 block15534n92 block15626n93 block15534n92eq block15626n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15719n92 := eval% (catRows 23120 (row 20 34 34 P) 92 15719)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15719n92eq : catRows 23120 (row 20 34 34 P) 92 15719 = block15719n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15811n93 := eval% (catRows 23120 (row 20 34 34 P) 93 15811)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15811n93eq : catRows 23120 (row 20 34 34 P) 93 15811 = block15811n93 := by decide +kernel
def block15719n185 := block15719n92 + (block15811n93 <<< 2127040)
theorem block15719n185eq : catRows 23120 (row 20 34 34 P) 185 15719 = block15719n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 15719 block15719n92 block15811n93 block15719n92eq block15811n93eq
def block15534n370 := block15534n185 + (block15719n185 <<< 4277200)
theorem block15534n370eq : catRows 23120 (row 20 34 34 P) 370 15534 = block15534n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 15534 block15534n185 block15719n185 block15534n185eq block15719n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15904n92 := eval% (catRows 23120 (row 20 34 34 P) 92 15904)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15904n92eq : catRows 23120 (row 20 34 34 P) 92 15904 = block15904n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15996n93 := eval% (catRows 23120 (row 20 34 34 P) 93 15996)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15996n93eq : catRows 23120 (row 20 34 34 P) 93 15996 = block15996n93 := by decide +kernel
def block15904n185 := block15904n92 + (block15996n93 <<< 2127040)
theorem block15904n185eq : catRows 23120 (row 20 34 34 P) 185 15904 = block15904n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 15904 block15904n92 block15996n93 block15904n92eq block15996n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16089n92 := eval% (catRows 23120 (row 20 34 34 P) 92 16089)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16089n92eq : catRows 23120 (row 20 34 34 P) 92 16089 = block16089n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16181n93 := eval% (catRows 23120 (row 20 34 34 P) 93 16181)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16181n93eq : catRows 23120 (row 20 34 34 P) 93 16181 = block16181n93 := by decide +kernel
def block16089n185 := block16089n92 + (block16181n93 <<< 2127040)
theorem block16089n185eq : catRows 23120 (row 20 34 34 P) 185 16089 = block16089n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 16089 block16089n92 block16181n93 block16089n92eq block16181n93eq
def block15904n370 := block15904n185 + (block16089n185 <<< 4277200)
theorem block15904n370eq : catRows 23120 (row 20 34 34 P) 370 15904 = block15904n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 15904 block15904n185 block16089n185 block15904n185eq block16089n185eq
def block15534n740 := block15534n370 + (block15904n370 <<< 8554400)
theorem block15534n740eq : catRows 23120 (row 20 34 34 P) 740 15534 = block15534n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 15534 block15534n370 block15904n370 block15534n370eq block15904n370eq
def block14795n1479 := block14795n739 + (block15534n740 <<< 17085680)
theorem block14795n1479eq : catRows 23120 (row 20 34 34 P) 1479 14795 = block14795n1479 :=
  PivotSteps.join 23120 (row 20 34 34 P) 739 740 14795 block14795n739 block15534n740 block14795n739eq block15534n740eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16274n92 := eval% (catRows 23120 (row 20 34 34 P) 92 16274)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16274n92eq : catRows 23120 (row 20 34 34 P) 92 16274 = block16274n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16366n93 := eval% (catRows 23120 (row 20 34 34 P) 93 16366)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16366n93eq : catRows 23120 (row 20 34 34 P) 93 16366 = block16366n93 := by decide +kernel
def block16274n185 := block16274n92 + (block16366n93 <<< 2127040)
theorem block16274n185eq : catRows 23120 (row 20 34 34 P) 185 16274 = block16274n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 16274 block16274n92 block16366n93 block16274n92eq block16366n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16459n92 := eval% (catRows 23120 (row 20 34 34 P) 92 16459)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16459n92eq : catRows 23120 (row 20 34 34 P) 92 16459 = block16459n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16551n93 := eval% (catRows 23120 (row 20 34 34 P) 93 16551)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16551n93eq : catRows 23120 (row 20 34 34 P) 93 16551 = block16551n93 := by decide +kernel
def block16459n185 := block16459n92 + (block16551n93 <<< 2127040)
theorem block16459n185eq : catRows 23120 (row 20 34 34 P) 185 16459 = block16459n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 16459 block16459n92 block16551n93 block16459n92eq block16551n93eq
def block16274n370 := block16274n185 + (block16459n185 <<< 4277200)
theorem block16274n370eq : catRows 23120 (row 20 34 34 P) 370 16274 = block16274n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 16274 block16274n185 block16459n185 block16274n185eq block16459n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16644n92 := eval% (catRows 23120 (row 20 34 34 P) 92 16644)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16644n92eq : catRows 23120 (row 20 34 34 P) 92 16644 = block16644n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16736n93 := eval% (catRows 23120 (row 20 34 34 P) 93 16736)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16736n93eq : catRows 23120 (row 20 34 34 P) 93 16736 = block16736n93 := by decide +kernel
def block16644n185 := block16644n92 + (block16736n93 <<< 2127040)
theorem block16644n185eq : catRows 23120 (row 20 34 34 P) 185 16644 = block16644n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 16644 block16644n92 block16736n93 block16644n92eq block16736n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16829n92 := eval% (catRows 23120 (row 20 34 34 P) 92 16829)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16829n92eq : catRows 23120 (row 20 34 34 P) 92 16829 = block16829n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16921n93 := eval% (catRows 23120 (row 20 34 34 P) 93 16921)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16921n93eq : catRows 23120 (row 20 34 34 P) 93 16921 = block16921n93 := by decide +kernel
def block16829n185 := block16829n92 + (block16921n93 <<< 2127040)
theorem block16829n185eq : catRows 23120 (row 20 34 34 P) 185 16829 = block16829n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 16829 block16829n92 block16921n93 block16829n92eq block16921n93eq
def block16644n370 := block16644n185 + (block16829n185 <<< 4277200)
theorem block16644n370eq : catRows 23120 (row 20 34 34 P) 370 16644 = block16644n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 16644 block16644n185 block16829n185 block16644n185eq block16829n185eq
def block16274n740 := block16274n370 + (block16644n370 <<< 8554400)
theorem block16274n740eq : catRows 23120 (row 20 34 34 P) 740 16274 = block16274n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 16274 block16274n370 block16644n370 block16274n370eq block16644n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17014n92 := eval% (catRows 23120 (row 20 34 34 P) 92 17014)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17014n92eq : catRows 23120 (row 20 34 34 P) 92 17014 = block17014n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17106n93 := eval% (catRows 23120 (row 20 34 34 P) 93 17106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17106n93eq : catRows 23120 (row 20 34 34 P) 93 17106 = block17106n93 := by decide +kernel
def block17014n185 := block17014n92 + (block17106n93 <<< 2127040)
theorem block17014n185eq : catRows 23120 (row 20 34 34 P) 185 17014 = block17014n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 17014 block17014n92 block17106n93 block17014n92eq block17106n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17199n92 := eval% (catRows 23120 (row 20 34 34 P) 92 17199)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17199n92eq : catRows 23120 (row 20 34 34 P) 92 17199 = block17199n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17291n93 := eval% (catRows 23120 (row 20 34 34 P) 93 17291)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17291n93eq : catRows 23120 (row 20 34 34 P) 93 17291 = block17291n93 := by decide +kernel
def block17199n185 := block17199n92 + (block17291n93 <<< 2127040)
theorem block17199n185eq : catRows 23120 (row 20 34 34 P) 185 17199 = block17199n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 17199 block17199n92 block17291n93 block17199n92eq block17291n93eq
def block17014n370 := block17014n185 + (block17199n185 <<< 4277200)
theorem block17014n370eq : catRows 23120 (row 20 34 34 P) 370 17014 = block17014n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 17014 block17014n185 block17199n185 block17014n185eq block17199n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17384n92 := eval% (catRows 23120 (row 20 34 34 P) 92 17384)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17384n92eq : catRows 23120 (row 20 34 34 P) 92 17384 = block17384n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17476n93 := eval% (catRows 23120 (row 20 34 34 P) 93 17476)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17476n93eq : catRows 23120 (row 20 34 34 P) 93 17476 = block17476n93 := by decide +kernel
def block17384n185 := block17384n92 + (block17476n93 <<< 2127040)
theorem block17384n185eq : catRows 23120 (row 20 34 34 P) 185 17384 = block17384n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 17384 block17384n92 block17476n93 block17384n92eq block17476n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17569n92 := eval% (catRows 23120 (row 20 34 34 P) 92 17569)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17569n92eq : catRows 23120 (row 20 34 34 P) 92 17569 = block17569n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17661n93 := eval% (catRows 23120 (row 20 34 34 P) 93 17661)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17661n93eq : catRows 23120 (row 20 34 34 P) 93 17661 = block17661n93 := by decide +kernel
def block17569n185 := block17569n92 + (block17661n93 <<< 2127040)
theorem block17569n185eq : catRows 23120 (row 20 34 34 P) 185 17569 = block17569n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 17569 block17569n92 block17661n93 block17569n92eq block17661n93eq
def block17384n370 := block17384n185 + (block17569n185 <<< 4277200)
theorem block17384n370eq : catRows 23120 (row 20 34 34 P) 370 17384 = block17384n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 17384 block17384n185 block17569n185 block17384n185eq block17569n185eq
def block17014n740 := block17014n370 + (block17384n370 <<< 8554400)
theorem block17014n740eq : catRows 23120 (row 20 34 34 P) 740 17014 = block17014n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 17014 block17014n370 block17384n370 block17014n370eq block17384n370eq
def block16274n1480 := block16274n740 + (block17014n740 <<< 17108800)
theorem block16274n1480eq : catRows 23120 (row 20 34 34 P) 1480 16274 = block16274n1480 :=
  PivotSteps.join 23120 (row 20 34 34 P) 740 740 16274 block16274n740 block17014n740 block16274n740eq block17014n740eq
def block14795n2959 := block14795n1479 + (block16274n1480 <<< 34194480)
theorem block14795n2959eq : catRows 23120 (row 20 34 34 P) 2959 14795 = block14795n2959 :=
  PivotSteps.join 23120 (row 20 34 34 P) 1479 1480 14795 block14795n1479 block16274n1480 block14795n1479eq block16274n1480eq
def block11836n5918 := block11836n2959 + (block14795n2959 <<< 68412080)
theorem block11836n5918eq : catRows 23120 (row 20 34 34 P) 5918 11836 = block11836n5918 :=
  PivotSteps.join 23120 (row 20 34 34 P) 2959 2959 11836 block11836n2959 block14795n2959 block11836n2959eq block14795n2959eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17754n92 := eval% (catRows 23120 (row 20 34 34 P) 92 17754)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17754n92eq : catRows 23120 (row 20 34 34 P) 92 17754 = block17754n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17846n92 := eval% (catRows 23120 (row 20 34 34 P) 92 17846)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17846n92eq : catRows 23120 (row 20 34 34 P) 92 17846 = block17846n92 := by decide +kernel
def block17754n184 := block17754n92 + (block17846n92 <<< 2127040)
theorem block17754n184eq : catRows 23120 (row 20 34 34 P) 184 17754 = block17754n184 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 92 17754 block17754n92 block17846n92 block17754n92eq block17846n92eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17938n92 := eval% (catRows 23120 (row 20 34 34 P) 92 17938)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17938n92eq : catRows 23120 (row 20 34 34 P) 92 17938 = block17938n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18030n93 := eval% (catRows 23120 (row 20 34 34 P) 93 18030)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18030n93eq : catRows 23120 (row 20 34 34 P) 93 18030 = block18030n93 := by decide +kernel
def block17938n185 := block17938n92 + (block18030n93 <<< 2127040)
theorem block17938n185eq : catRows 23120 (row 20 34 34 P) 185 17938 = block17938n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 17938 block17938n92 block18030n93 block17938n92eq block18030n93eq
def block17754n369 := block17754n184 + (block17938n185 <<< 4254080)
theorem block17754n369eq : catRows 23120 (row 20 34 34 P) 369 17754 = block17754n369 :=
  PivotSteps.join 23120 (row 20 34 34 P) 184 185 17754 block17754n184 block17938n185 block17754n184eq block17938n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18123n92 := eval% (catRows 23120 (row 20 34 34 P) 92 18123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18123n92eq : catRows 23120 (row 20 34 34 P) 92 18123 = block18123n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18215n93 := eval% (catRows 23120 (row 20 34 34 P) 93 18215)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18215n93eq : catRows 23120 (row 20 34 34 P) 93 18215 = block18215n93 := by decide +kernel
def block18123n185 := block18123n92 + (block18215n93 <<< 2127040)
theorem block18123n185eq : catRows 23120 (row 20 34 34 P) 185 18123 = block18123n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 18123 block18123n92 block18215n93 block18123n92eq block18215n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18308n92 := eval% (catRows 23120 (row 20 34 34 P) 92 18308)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18308n92eq : catRows 23120 (row 20 34 34 P) 92 18308 = block18308n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18400n93 := eval% (catRows 23120 (row 20 34 34 P) 93 18400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18400n93eq : catRows 23120 (row 20 34 34 P) 93 18400 = block18400n93 := by decide +kernel
def block18308n185 := block18308n92 + (block18400n93 <<< 2127040)
theorem block18308n185eq : catRows 23120 (row 20 34 34 P) 185 18308 = block18308n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 18308 block18308n92 block18400n93 block18308n92eq block18400n93eq
def block18123n370 := block18123n185 + (block18308n185 <<< 4277200)
theorem block18123n370eq : catRows 23120 (row 20 34 34 P) 370 18123 = block18123n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 18123 block18123n185 block18308n185 block18123n185eq block18308n185eq
def block17754n739 := block17754n369 + (block18123n370 <<< 8531280)
theorem block17754n739eq : catRows 23120 (row 20 34 34 P) 739 17754 = block17754n739 :=
  PivotSteps.join 23120 (row 20 34 34 P) 369 370 17754 block17754n369 block18123n370 block17754n369eq block18123n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18493n92 := eval% (catRows 23120 (row 20 34 34 P) 92 18493)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18493n92eq : catRows 23120 (row 20 34 34 P) 92 18493 = block18493n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18585n93 := eval% (catRows 23120 (row 20 34 34 P) 93 18585)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18585n93eq : catRows 23120 (row 20 34 34 P) 93 18585 = block18585n93 := by decide +kernel
def block18493n185 := block18493n92 + (block18585n93 <<< 2127040)
theorem block18493n185eq : catRows 23120 (row 20 34 34 P) 185 18493 = block18493n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 18493 block18493n92 block18585n93 block18493n92eq block18585n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18678n92 := eval% (catRows 23120 (row 20 34 34 P) 92 18678)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18678n92eq : catRows 23120 (row 20 34 34 P) 92 18678 = block18678n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18770n93 := eval% (catRows 23120 (row 20 34 34 P) 93 18770)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18770n93eq : catRows 23120 (row 20 34 34 P) 93 18770 = block18770n93 := by decide +kernel
def block18678n185 := block18678n92 + (block18770n93 <<< 2127040)
theorem block18678n185eq : catRows 23120 (row 20 34 34 P) 185 18678 = block18678n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 18678 block18678n92 block18770n93 block18678n92eq block18770n93eq
def block18493n370 := block18493n185 + (block18678n185 <<< 4277200)
theorem block18493n370eq : catRows 23120 (row 20 34 34 P) 370 18493 = block18493n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 18493 block18493n185 block18678n185 block18493n185eq block18678n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18863n92 := eval% (catRows 23120 (row 20 34 34 P) 92 18863)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18863n92eq : catRows 23120 (row 20 34 34 P) 92 18863 = block18863n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18955n93 := eval% (catRows 23120 (row 20 34 34 P) 93 18955)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18955n93eq : catRows 23120 (row 20 34 34 P) 93 18955 = block18955n93 := by decide +kernel
def block18863n185 := block18863n92 + (block18955n93 <<< 2127040)
theorem block18863n185eq : catRows 23120 (row 20 34 34 P) 185 18863 = block18863n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 18863 block18863n92 block18955n93 block18863n92eq block18955n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19048n92 := eval% (catRows 23120 (row 20 34 34 P) 92 19048)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19048n92eq : catRows 23120 (row 20 34 34 P) 92 19048 = block19048n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19140n93 := eval% (catRows 23120 (row 20 34 34 P) 93 19140)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19140n93eq : catRows 23120 (row 20 34 34 P) 93 19140 = block19140n93 := by decide +kernel
def block19048n185 := block19048n92 + (block19140n93 <<< 2127040)
theorem block19048n185eq : catRows 23120 (row 20 34 34 P) 185 19048 = block19048n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 19048 block19048n92 block19140n93 block19048n92eq block19140n93eq
def block18863n370 := block18863n185 + (block19048n185 <<< 4277200)
theorem block18863n370eq : catRows 23120 (row 20 34 34 P) 370 18863 = block18863n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 18863 block18863n185 block19048n185 block18863n185eq block19048n185eq
def block18493n740 := block18493n370 + (block18863n370 <<< 8554400)
theorem block18493n740eq : catRows 23120 (row 20 34 34 P) 740 18493 = block18493n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 18493 block18493n370 block18863n370 block18493n370eq block18863n370eq
def block17754n1479 := block17754n739 + (block18493n740 <<< 17085680)
theorem block17754n1479eq : catRows 23120 (row 20 34 34 P) 1479 17754 = block17754n1479 :=
  PivotSteps.join 23120 (row 20 34 34 P) 739 740 17754 block17754n739 block18493n740 block17754n739eq block18493n740eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19233n92 := eval% (catRows 23120 (row 20 34 34 P) 92 19233)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19233n92eq : catRows 23120 (row 20 34 34 P) 92 19233 = block19233n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19325n93 := eval% (catRows 23120 (row 20 34 34 P) 93 19325)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19325n93eq : catRows 23120 (row 20 34 34 P) 93 19325 = block19325n93 := by decide +kernel
def block19233n185 := block19233n92 + (block19325n93 <<< 2127040)
theorem block19233n185eq : catRows 23120 (row 20 34 34 P) 185 19233 = block19233n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 19233 block19233n92 block19325n93 block19233n92eq block19325n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19418n92 := eval% (catRows 23120 (row 20 34 34 P) 92 19418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19418n92eq : catRows 23120 (row 20 34 34 P) 92 19418 = block19418n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19510n93 := eval% (catRows 23120 (row 20 34 34 P) 93 19510)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19510n93eq : catRows 23120 (row 20 34 34 P) 93 19510 = block19510n93 := by decide +kernel
def block19418n185 := block19418n92 + (block19510n93 <<< 2127040)
theorem block19418n185eq : catRows 23120 (row 20 34 34 P) 185 19418 = block19418n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 19418 block19418n92 block19510n93 block19418n92eq block19510n93eq
def block19233n370 := block19233n185 + (block19418n185 <<< 4277200)
theorem block19233n370eq : catRows 23120 (row 20 34 34 P) 370 19233 = block19233n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 19233 block19233n185 block19418n185 block19233n185eq block19418n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19603n92 := eval% (catRows 23120 (row 20 34 34 P) 92 19603)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19603n92eq : catRows 23120 (row 20 34 34 P) 92 19603 = block19603n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19695n93 := eval% (catRows 23120 (row 20 34 34 P) 93 19695)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19695n93eq : catRows 23120 (row 20 34 34 P) 93 19695 = block19695n93 := by decide +kernel
def block19603n185 := block19603n92 + (block19695n93 <<< 2127040)
theorem block19603n185eq : catRows 23120 (row 20 34 34 P) 185 19603 = block19603n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 19603 block19603n92 block19695n93 block19603n92eq block19695n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19788n92 := eval% (catRows 23120 (row 20 34 34 P) 92 19788)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19788n92eq : catRows 23120 (row 20 34 34 P) 92 19788 = block19788n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19880n93 := eval% (catRows 23120 (row 20 34 34 P) 93 19880)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19880n93eq : catRows 23120 (row 20 34 34 P) 93 19880 = block19880n93 := by decide +kernel
def block19788n185 := block19788n92 + (block19880n93 <<< 2127040)
theorem block19788n185eq : catRows 23120 (row 20 34 34 P) 185 19788 = block19788n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 19788 block19788n92 block19880n93 block19788n92eq block19880n93eq
def block19603n370 := block19603n185 + (block19788n185 <<< 4277200)
theorem block19603n370eq : catRows 23120 (row 20 34 34 P) 370 19603 = block19603n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 19603 block19603n185 block19788n185 block19603n185eq block19788n185eq
def block19233n740 := block19233n370 + (block19603n370 <<< 8554400)
theorem block19233n740eq : catRows 23120 (row 20 34 34 P) 740 19233 = block19233n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 19233 block19233n370 block19603n370 block19233n370eq block19603n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19973n92 := eval% (catRows 23120 (row 20 34 34 P) 92 19973)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19973n92eq : catRows 23120 (row 20 34 34 P) 92 19973 = block19973n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20065n93 := eval% (catRows 23120 (row 20 34 34 P) 93 20065)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20065n93eq : catRows 23120 (row 20 34 34 P) 93 20065 = block20065n93 := by decide +kernel
def block19973n185 := block19973n92 + (block20065n93 <<< 2127040)
theorem block19973n185eq : catRows 23120 (row 20 34 34 P) 185 19973 = block19973n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 19973 block19973n92 block20065n93 block19973n92eq block20065n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20158n92 := eval% (catRows 23120 (row 20 34 34 P) 92 20158)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20158n92eq : catRows 23120 (row 20 34 34 P) 92 20158 = block20158n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20250n93 := eval% (catRows 23120 (row 20 34 34 P) 93 20250)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20250n93eq : catRows 23120 (row 20 34 34 P) 93 20250 = block20250n93 := by decide +kernel
def block20158n185 := block20158n92 + (block20250n93 <<< 2127040)
theorem block20158n185eq : catRows 23120 (row 20 34 34 P) 185 20158 = block20158n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 20158 block20158n92 block20250n93 block20158n92eq block20250n93eq
def block19973n370 := block19973n185 + (block20158n185 <<< 4277200)
theorem block19973n370eq : catRows 23120 (row 20 34 34 P) 370 19973 = block19973n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 19973 block19973n185 block20158n185 block19973n185eq block20158n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20343n92 := eval% (catRows 23120 (row 20 34 34 P) 92 20343)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20343n92eq : catRows 23120 (row 20 34 34 P) 92 20343 = block20343n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20435n93 := eval% (catRows 23120 (row 20 34 34 P) 93 20435)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20435n93eq : catRows 23120 (row 20 34 34 P) 93 20435 = block20435n93 := by decide +kernel
def block20343n185 := block20343n92 + (block20435n93 <<< 2127040)
theorem block20343n185eq : catRows 23120 (row 20 34 34 P) 185 20343 = block20343n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 20343 block20343n92 block20435n93 block20343n92eq block20435n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20528n92 := eval% (catRows 23120 (row 20 34 34 P) 92 20528)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20528n92eq : catRows 23120 (row 20 34 34 P) 92 20528 = block20528n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20620n93 := eval% (catRows 23120 (row 20 34 34 P) 93 20620)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20620n93eq : catRows 23120 (row 20 34 34 P) 93 20620 = block20620n93 := by decide +kernel
def block20528n185 := block20528n92 + (block20620n93 <<< 2127040)
theorem block20528n185eq : catRows 23120 (row 20 34 34 P) 185 20528 = block20528n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 20528 block20528n92 block20620n93 block20528n92eq block20620n93eq
def block20343n370 := block20343n185 + (block20528n185 <<< 4277200)
theorem block20343n370eq : catRows 23120 (row 20 34 34 P) 370 20343 = block20343n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 20343 block20343n185 block20528n185 block20343n185eq block20528n185eq
def block19973n740 := block19973n370 + (block20343n370 <<< 8554400)
theorem block19973n740eq : catRows 23120 (row 20 34 34 P) 740 19973 = block19973n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 19973 block19973n370 block20343n370 block19973n370eq block20343n370eq
def block19233n1480 := block19233n740 + (block19973n740 <<< 17108800)
theorem block19233n1480eq : catRows 23120 (row 20 34 34 P) 1480 19233 = block19233n1480 :=
  PivotSteps.join 23120 (row 20 34 34 P) 740 740 19233 block19233n740 block19973n740 block19233n740eq block19973n740eq
def block17754n2959 := block17754n1479 + (block19233n1480 <<< 34194480)
theorem block17754n2959eq : catRows 23120 (row 20 34 34 P) 2959 17754 = block17754n2959 :=
  PivotSteps.join 23120 (row 20 34 34 P) 1479 1480 17754 block17754n1479 block19233n1480 block17754n1479eq block19233n1480eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20713n92 := eval% (catRows 23120 (row 20 34 34 P) 92 20713)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20713n92eq : catRows 23120 (row 20 34 34 P) 92 20713 = block20713n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20805n92 := eval% (catRows 23120 (row 20 34 34 P) 92 20805)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20805n92eq : catRows 23120 (row 20 34 34 P) 92 20805 = block20805n92 := by decide +kernel
def block20713n184 := block20713n92 + (block20805n92 <<< 2127040)
theorem block20713n184eq : catRows 23120 (row 20 34 34 P) 184 20713 = block20713n184 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 92 20713 block20713n92 block20805n92 block20713n92eq block20805n92eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20897n92 := eval% (catRows 23120 (row 20 34 34 P) 92 20897)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20897n92eq : catRows 23120 (row 20 34 34 P) 92 20897 = block20897n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20989n93 := eval% (catRows 23120 (row 20 34 34 P) 93 20989)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20989n93eq : catRows 23120 (row 20 34 34 P) 93 20989 = block20989n93 := by decide +kernel
def block20897n185 := block20897n92 + (block20989n93 <<< 2127040)
theorem block20897n185eq : catRows 23120 (row 20 34 34 P) 185 20897 = block20897n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 20897 block20897n92 block20989n93 block20897n92eq block20989n93eq
def block20713n369 := block20713n184 + (block20897n185 <<< 4254080)
theorem block20713n369eq : catRows 23120 (row 20 34 34 P) 369 20713 = block20713n369 :=
  PivotSteps.join 23120 (row 20 34 34 P) 184 185 20713 block20713n184 block20897n185 block20713n184eq block20897n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21082n92 := eval% (catRows 23120 (row 20 34 34 P) 92 21082)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21082n92eq : catRows 23120 (row 20 34 34 P) 92 21082 = block21082n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21174n93 := eval% (catRows 23120 (row 20 34 34 P) 93 21174)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21174n93eq : catRows 23120 (row 20 34 34 P) 93 21174 = block21174n93 := by decide +kernel
def block21082n185 := block21082n92 + (block21174n93 <<< 2127040)
theorem block21082n185eq : catRows 23120 (row 20 34 34 P) 185 21082 = block21082n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 21082 block21082n92 block21174n93 block21082n92eq block21174n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21267n92 := eval% (catRows 23120 (row 20 34 34 P) 92 21267)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21267n92eq : catRows 23120 (row 20 34 34 P) 92 21267 = block21267n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21359n93 := eval% (catRows 23120 (row 20 34 34 P) 93 21359)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21359n93eq : catRows 23120 (row 20 34 34 P) 93 21359 = block21359n93 := by decide +kernel
def block21267n185 := block21267n92 + (block21359n93 <<< 2127040)
theorem block21267n185eq : catRows 23120 (row 20 34 34 P) 185 21267 = block21267n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 21267 block21267n92 block21359n93 block21267n92eq block21359n93eq
def block21082n370 := block21082n185 + (block21267n185 <<< 4277200)
theorem block21082n370eq : catRows 23120 (row 20 34 34 P) 370 21082 = block21082n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 21082 block21082n185 block21267n185 block21082n185eq block21267n185eq
def block20713n739 := block20713n369 + (block21082n370 <<< 8531280)
theorem block20713n739eq : catRows 23120 (row 20 34 34 P) 739 20713 = block20713n739 :=
  PivotSteps.join 23120 (row 20 34 34 P) 369 370 20713 block20713n369 block21082n370 block20713n369eq block21082n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21452n92 := eval% (catRows 23120 (row 20 34 34 P) 92 21452)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21452n92eq : catRows 23120 (row 20 34 34 P) 92 21452 = block21452n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21544n93 := eval% (catRows 23120 (row 20 34 34 P) 93 21544)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21544n93eq : catRows 23120 (row 20 34 34 P) 93 21544 = block21544n93 := by decide +kernel
def block21452n185 := block21452n92 + (block21544n93 <<< 2127040)
theorem block21452n185eq : catRows 23120 (row 20 34 34 P) 185 21452 = block21452n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 21452 block21452n92 block21544n93 block21452n92eq block21544n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21637n92 := eval% (catRows 23120 (row 20 34 34 P) 92 21637)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21637n92eq : catRows 23120 (row 20 34 34 P) 92 21637 = block21637n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21729n93 := eval% (catRows 23120 (row 20 34 34 P) 93 21729)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21729n93eq : catRows 23120 (row 20 34 34 P) 93 21729 = block21729n93 := by decide +kernel
def block21637n185 := block21637n92 + (block21729n93 <<< 2127040)
theorem block21637n185eq : catRows 23120 (row 20 34 34 P) 185 21637 = block21637n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 21637 block21637n92 block21729n93 block21637n92eq block21729n93eq
def block21452n370 := block21452n185 + (block21637n185 <<< 4277200)
theorem block21452n370eq : catRows 23120 (row 20 34 34 P) 370 21452 = block21452n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 21452 block21452n185 block21637n185 block21452n185eq block21637n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21822n92 := eval% (catRows 23120 (row 20 34 34 P) 92 21822)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21822n92eq : catRows 23120 (row 20 34 34 P) 92 21822 = block21822n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21914n93 := eval% (catRows 23120 (row 20 34 34 P) 93 21914)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21914n93eq : catRows 23120 (row 20 34 34 P) 93 21914 = block21914n93 := by decide +kernel
def block21822n185 := block21822n92 + (block21914n93 <<< 2127040)
theorem block21822n185eq : catRows 23120 (row 20 34 34 P) 185 21822 = block21822n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 21822 block21822n92 block21914n93 block21822n92eq block21914n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22007n92 := eval% (catRows 23120 (row 20 34 34 P) 92 22007)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22007n92eq : catRows 23120 (row 20 34 34 P) 92 22007 = block22007n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22099n93 := eval% (catRows 23120 (row 20 34 34 P) 93 22099)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22099n93eq : catRows 23120 (row 20 34 34 P) 93 22099 = block22099n93 := by decide +kernel
def block22007n185 := block22007n92 + (block22099n93 <<< 2127040)
theorem block22007n185eq : catRows 23120 (row 20 34 34 P) 185 22007 = block22007n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 22007 block22007n92 block22099n93 block22007n92eq block22099n93eq
def block21822n370 := block21822n185 + (block22007n185 <<< 4277200)
theorem block21822n370eq : catRows 23120 (row 20 34 34 P) 370 21822 = block21822n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 21822 block21822n185 block22007n185 block21822n185eq block22007n185eq
def block21452n740 := block21452n370 + (block21822n370 <<< 8554400)
theorem block21452n740eq : catRows 23120 (row 20 34 34 P) 740 21452 = block21452n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 21452 block21452n370 block21822n370 block21452n370eq block21822n370eq
def block20713n1479 := block20713n739 + (block21452n740 <<< 17085680)
theorem block20713n1479eq : catRows 23120 (row 20 34 34 P) 1479 20713 = block20713n1479 :=
  PivotSteps.join 23120 (row 20 34 34 P) 739 740 20713 block20713n739 block21452n740 block20713n739eq block21452n740eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22192n92 := eval% (catRows 23120 (row 20 34 34 P) 92 22192)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22192n92eq : catRows 23120 (row 20 34 34 P) 92 22192 = block22192n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22284n93 := eval% (catRows 23120 (row 20 34 34 P) 93 22284)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22284n93eq : catRows 23120 (row 20 34 34 P) 93 22284 = block22284n93 := by decide +kernel
def block22192n185 := block22192n92 + (block22284n93 <<< 2127040)
theorem block22192n185eq : catRows 23120 (row 20 34 34 P) 185 22192 = block22192n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 22192 block22192n92 block22284n93 block22192n92eq block22284n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22377n92 := eval% (catRows 23120 (row 20 34 34 P) 92 22377)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22377n92eq : catRows 23120 (row 20 34 34 P) 92 22377 = block22377n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22469n93 := eval% (catRows 23120 (row 20 34 34 P) 93 22469)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22469n93eq : catRows 23120 (row 20 34 34 P) 93 22469 = block22469n93 := by decide +kernel
def block22377n185 := block22377n92 + (block22469n93 <<< 2127040)
theorem block22377n185eq : catRows 23120 (row 20 34 34 P) 185 22377 = block22377n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 22377 block22377n92 block22469n93 block22377n92eq block22469n93eq
def block22192n370 := block22192n185 + (block22377n185 <<< 4277200)
theorem block22192n370eq : catRows 23120 (row 20 34 34 P) 370 22192 = block22192n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 22192 block22192n185 block22377n185 block22192n185eq block22377n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22562n92 := eval% (catRows 23120 (row 20 34 34 P) 92 22562)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22562n92eq : catRows 23120 (row 20 34 34 P) 92 22562 = block22562n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22654n93 := eval% (catRows 23120 (row 20 34 34 P) 93 22654)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22654n93eq : catRows 23120 (row 20 34 34 P) 93 22654 = block22654n93 := by decide +kernel
def block22562n185 := block22562n92 + (block22654n93 <<< 2127040)
theorem block22562n185eq : catRows 23120 (row 20 34 34 P) 185 22562 = block22562n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 22562 block22562n92 block22654n93 block22562n92eq block22654n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22747n92 := eval% (catRows 23120 (row 20 34 34 P) 92 22747)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22747n92eq : catRows 23120 (row 20 34 34 P) 92 22747 = block22747n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22839n93 := eval% (catRows 23120 (row 20 34 34 P) 93 22839)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22839n93eq : catRows 23120 (row 20 34 34 P) 93 22839 = block22839n93 := by decide +kernel
def block22747n185 := block22747n92 + (block22839n93 <<< 2127040)
theorem block22747n185eq : catRows 23120 (row 20 34 34 P) 185 22747 = block22747n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 22747 block22747n92 block22839n93 block22747n92eq block22839n93eq
def block22562n370 := block22562n185 + (block22747n185 <<< 4277200)
theorem block22562n370eq : catRows 23120 (row 20 34 34 P) 370 22562 = block22562n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 22562 block22562n185 block22747n185 block22562n185eq block22747n185eq
def block22192n740 := block22192n370 + (block22562n370 <<< 8554400)
theorem block22192n740eq : catRows 23120 (row 20 34 34 P) 740 22192 = block22192n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 22192 block22192n370 block22562n370 block22192n370eq block22562n370eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22932n92 := eval% (catRows 23120 (row 20 34 34 P) 92 22932)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22932n92eq : catRows 23120 (row 20 34 34 P) 92 22932 = block22932n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23024n93 := eval% (catRows 23120 (row 20 34 34 P) 93 23024)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23024n93eq : catRows 23120 (row 20 34 34 P) 93 23024 = block23024n93 := by decide +kernel
def block22932n185 := block22932n92 + (block23024n93 <<< 2127040)
theorem block22932n185eq : catRows 23120 (row 20 34 34 P) 185 22932 = block22932n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 22932 block22932n92 block23024n93 block22932n92eq block23024n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23117n92 := eval% (catRows 23120 (row 20 34 34 P) 92 23117)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23117n92eq : catRows 23120 (row 20 34 34 P) 92 23117 = block23117n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23209n93 := eval% (catRows 23120 (row 20 34 34 P) 93 23209)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23209n93eq : catRows 23120 (row 20 34 34 P) 93 23209 = block23209n93 := by decide +kernel
def block23117n185 := block23117n92 + (block23209n93 <<< 2127040)
theorem block23117n185eq : catRows 23120 (row 20 34 34 P) 185 23117 = block23117n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 23117 block23117n92 block23209n93 block23117n92eq block23209n93eq
def block22932n370 := block22932n185 + (block23117n185 <<< 4277200)
theorem block22932n370eq : catRows 23120 (row 20 34 34 P) 370 22932 = block22932n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 22932 block22932n185 block23117n185 block22932n185eq block23117n185eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23302n92 := eval% (catRows 23120 (row 20 34 34 P) 92 23302)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23302n92eq : catRows 23120 (row 20 34 34 P) 92 23302 = block23302n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23394n93 := eval% (catRows 23120 (row 20 34 34 P) 93 23394)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23394n93eq : catRows 23120 (row 20 34 34 P) 93 23394 = block23394n93 := by decide +kernel
def block23302n185 := block23302n92 + (block23394n93 <<< 2127040)
theorem block23302n185eq : catRows 23120 (row 20 34 34 P) 185 23302 = block23302n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 23302 block23302n92 block23394n93 block23302n92eq block23394n93eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23487n92 := eval% (catRows 23120 (row 20 34 34 P) 92 23487)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23487n92eq : catRows 23120 (row 20 34 34 P) 92 23487 = block23487n92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23579n93 := eval% (catRows 23120 (row 20 34 34 P) 93 23579)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23579n93eq : catRows 23120 (row 20 34 34 P) 93 23579 = block23579n93 := by decide +kernel
def block23487n185 := block23487n92 + (block23579n93 <<< 2127040)
theorem block23487n185eq : catRows 23120 (row 20 34 34 P) 185 23487 = block23487n185 :=
  PivotSteps.join 23120 (row 20 34 34 P) 92 93 23487 block23487n92 block23579n93 block23487n92eq block23579n93eq
def block23302n370 := block23302n185 + (block23487n185 <<< 4277200)
theorem block23302n370eq : catRows 23120 (row 20 34 34 P) 370 23302 = block23302n370 :=
  PivotSteps.join 23120 (row 20 34 34 P) 185 185 23302 block23302n185 block23487n185 block23302n185eq block23487n185eq
def block22932n740 := block22932n370 + (block23302n370 <<< 8554400)
theorem block22932n740eq : catRows 23120 (row 20 34 34 P) 740 22932 = block22932n740 :=
  PivotSteps.join 23120 (row 20 34 34 P) 370 370 22932 block22932n370 block23302n370 block22932n370eq block23302n370eq
def block22192n1480 := block22192n740 + (block22932n740 <<< 17108800)
theorem block22192n1480eq : catRows 23120 (row 20 34 34 P) 1480 22192 = block22192n1480 :=
  PivotSteps.join 23120 (row 20 34 34 P) 740 740 22192 block22192n740 block22932n740 block22192n740eq block22932n740eq
def block20713n2959 := block20713n1479 + (block22192n1480 <<< 34194480)
theorem block20713n2959eq : catRows 23120 (row 20 34 34 P) 2959 20713 = block20713n2959 :=
  PivotSteps.join 23120 (row 20 34 34 P) 1479 1480 20713 block20713n1479 block22192n1480 block20713n1479eq block22192n1480eq
def block17754n5918 := block17754n2959 + (block20713n2959 <<< 68412080)
theorem block17754n5918eq : catRows 23120 (row 20 34 34 P) 5918 17754 = block17754n5918 :=
  PivotSteps.join 23120 (row 20 34 34 P) 2959 2959 17754 block17754n2959 block20713n2959 block17754n2959eq block20713n2959eq
def block11836n11836 := block11836n5918 + (block17754n5918 <<< 136824160)
theorem block11836n11836eq : catRows 23120 (row 20 34 34 P) 11836 11836 = block11836n11836 :=
  PivotSteps.join 23120 (row 20 34 34 P) 5918 5918 11836 block11836n5918 block17754n5918 block11836n5918eq block17754n5918eq
def block0n23672 := block0n11836 + (block11836n11836 <<< 273648320)
theorem block0n23672eq : catRows 23120 (row 20 34 34 P) 23672 0 = block0n23672 :=
  PivotSteps.join 23120 (row 20 34 34 P) 11836 11836 0 block0n11836 block11836n11836 block0n11836eq block11836n11836eq
def initialWord := block0n23672
theorem initialEq : catRows 23120 (row 20 34 34 P) 23672 0 = initialWord := block0n23672eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 23120 mask 46 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 23120 mask 46 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 23120 mask 46 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 23120 mask 46 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 23120 mask 47 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 23120 mask 47 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 23120 mask 47 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 23120 mask 47 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 23120 mask 47 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 23120 mask 47 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 23120 mask 47 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 23120 mask 47 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 23120 mask 47 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 23120 mask 47 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 23120 mask 47 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 23120 mask 47 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 23120 mask 47 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 23120 mask 47 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 23120 mask 47 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 23120 mask 47 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 23120 mask 47 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 23120 mask 47 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 23120 mask 47 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 23120 mask 47 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 23120 mask 48 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 23120 mask 48 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 23120 mask 48 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 23120 mask 48 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 23120 mask 48 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 23120 mask 48 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 23120 mask 48 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 23120 mask 48 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 23120 mask 48 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 23120 mask 48 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 23120 mask 48 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 23120 mask 48 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 23120 mask 48 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 23120 mask 48 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 23120 mask 48 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 23120 mask 48 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 23120 mask 48 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 23120 mask 48 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 23120 mask 48 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 23120 mask 48 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 23120 mask 49 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 23120 mask 49 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 23120 mask 49 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 23120 mask 49 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 23120 mask 49 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 23120 mask 49 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 23120 mask 49 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 23120 mask 49 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 23120 mask 49 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 23120 mask 49 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 23120 mask 49 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 23120 mask 49 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 23120 mask 49 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 23120 mask 49 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 23120 mask 49 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 23120 mask 49 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 23120 mask 49 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 23120 mask 49 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 23120 mask 50 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 23120 mask 50 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 23120 mask 50 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 23120 mask 50 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 23120 mask 50 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 23120 mask 50 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 23120 mask 50 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 23120 mask 50 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 23120 mask 50 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 23120 mask 50 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 23120 mask 50 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 23120 mask 50 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 23120 mask 50 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 23120 mask 50 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 23120 mask 50 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 23120 mask 50 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 23120 mask 50 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 23120 mask 50 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 23120 mask 51 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 23120 mask 51 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 23120 mask 51 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 23120 mask 51 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 23120 mask 51 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 23120 mask 51 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 23120 mask 51 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 23120 mask 51 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 23120 mask 51 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 23120 mask 51 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 23120 mask 51 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 23120 mask 51 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 23120 mask 51 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 23120 mask 51 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 23120 mask 51 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 23120 mask 51 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 23120 mask 52 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 23120 mask 52 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 23120 mask 52 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 23120 mask 52 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 23120 mask 52 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 23120 mask 52 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 23120 mask 52 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 23120 mask 52 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 23120 mask 52 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 23120 mask 52 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 23120 mask 52 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 23120 mask 52 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 23120 mask 52 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 23120 mask 52 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 23120 mask 52 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 23120 mask 52 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 23120 mask 53 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 23120 mask 53 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 23120 mask 53 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 23120 mask 53 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 23120 mask 53 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 23120 mask 53 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 23120 mask 53 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 23120 mask 53 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 23120 mask 53 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 23120 mask 53 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 23120 mask 53 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 23120 mask 53 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 23120 mask 53 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 23120 mask 53 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 23120 mask 54 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 23120 mask 54 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 23120 mask 54 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 23120 mask 54 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 23120 mask 54 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 23120 mask 54 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 23120 mask 54 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 23120 mask 54 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 23120 mask 54 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 23120 mask 54 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 23120 mask 54 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 23120 mask 54 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 23120 mask 54 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 23120 mask 54 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 23120 mask 55 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 23120 mask 55 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 23120 mask 55 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 23120 mask 55 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 23120 mask 55 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 23120 mask 55 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 23120 mask 55 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 23120 mask 55 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 23120 mask 55 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 23120 mask 55 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 23120 mask 55 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 23120 mask 55 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 23120 mask 55 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 23120 mask 55 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 23120 mask 56 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 23120 mask 56 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 23120 mask 56 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 23120 mask 56 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 23120 mask 56 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 23120 mask 56 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 23120 mask 56 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 23120 mask 56 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 23120 mask 56 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 23120 mask 56 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 23120 mask 56 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 23120 mask 56 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 23120 mask 57 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 23120 mask 57 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 23120 mask 57 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 23120 mask 57 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 23120 mask 57 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 23120 mask 57 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 23120 mask 57 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 23120 mask 57 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 23120 mask 57 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 23120 mask 57 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 23120 mask 57 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 23120 mask 57 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 23120 mask 58 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 23120 mask 58 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 23120 mask 58 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 23120 mask 58 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 23120 mask 58 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 23120 mask 58 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 23120 mask 58 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 23120 mask 58 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 23120 mask 58 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 23120 mask 58 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 23120 mask 59 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 23120 mask 59 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 23120 mask 59 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 23120 mask 59 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 23120 mask 59 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 23120 mask 59 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 23120 mask 59 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 23120 mask 59 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 23120 mask 59 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 23120 mask 59 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 23120 mask 59 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 23120 mask 59 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 23120 mask 60 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 23120 mask 60 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 23120 mask 60 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 23120 mask 60 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 23120 mask 60 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 23120 mask 60 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 23120 mask 60 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 23120 mask 60 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 23120 mask 60 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 23120 mask 60 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 23120 mask 61 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 23120 mask 61 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 23120 mask 61 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 23120 mask 61 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 23120 mask 61 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 23120 mask 61 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 23120 mask 61 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 23120 mask 61 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 23120 mask 61 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 23120 mask 61 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 23120 mask 62 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 23120 mask 62 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 23120 mask 62 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 23120 mask 62 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 23120 mask 62 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 23120 mask 62 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 23120 mask 62 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 23120 mask 62 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 23120 mask 63 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 23120 mask 63 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 23120 mask 63 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 23120 mask 63 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 23120 mask 63 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 23120 mask 63 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 23120 mask 63 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 23120 mask 63 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 23120 mask 64 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 23120 mask 64 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 23120 mask 64 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 23120 mask 64 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 23120 mask 64 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 23120 mask 64 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 23120 mask 64 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 23120 mask 64 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 23120 mask 64 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 23120 mask 64 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 23120 mask 65 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 23120 mask 65 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 23120 mask 65 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 23120 mask 65 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 23120 mask 65 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 23120 mask 65 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 23120 mask 65 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 23120 mask 65 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 23120 mask 66 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 23120 mask 66 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 23120 mask 66 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 23120 mask 66 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 23120 mask 66 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 23120 mask 66 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 23120 mask 67 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 23120 mask 67 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 23120 mask 67 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 23120 mask 67 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 23120 mask 67 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 23120 mask 67 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 23120 mask 67 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 23120 mask 67 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 23120 mask 68 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 23120 mask 68 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 23120 mask 68 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 23120 mask 68 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 23120 mask 68 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 23120 mask 68 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 23120 mask 68 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 23120 mask 68 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 23120 mask 69 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 23120 mask 69 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 23120 mask 69 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 23120 mask 69 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 23120 mask 69 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 23120 mask 69 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 23120 mask 70 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 23120 mask 70 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 23120 mask 70 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 23120 mask 70 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 23120 mask 70 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 23120 mask 70 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 23120 mask 71 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 23120 mask 71 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 23120 mask 71 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 23120 mask 71 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 23120 mask 71 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 23120 mask 71 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 23120 mask 72 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 23120 mask 72 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 23120 mask 72 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 23120 mask 72 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 23120 mask 72 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 23120 mask 72 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 23120 mask 73 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 23120 mask 73 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 23120 mask 73 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 23120 mask 73 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 23120 mask 73 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 23120 mask 73 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 23120 mask 74 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 23120 mask 74 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 23120 mask 74 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 23120 mask 74 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 23120 mask 74 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 23120 mask 74 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 23120 mask 75 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 23120 mask 75 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 23120 mask 75 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 23120 mask 75 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 23120 mask 76 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 23120 mask 76 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 23120 mask 76 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 23120 mask 76 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 23120 mask 76 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 23120 mask 76 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 23120 mask 77 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 23120 mask 77 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 23120 mask 77 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 23120 mask 77 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 23120 mask 78 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 23120 mask 78 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 23120 mask 78 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 23120 mask 78 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 23120 mask 79 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 23120 mask 79 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 23120 mask 79 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 23120 mask 79 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 23120 mask 79 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 23120 mask 79 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 23120 mask 80 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 23120 mask 80 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 23120 mask 80 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 23120 mask 80 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 23120 mask 81 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 23120 mask 81 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 23120 mask 81 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 23120 mask 81 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 23120 mask 82 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 23120 mask 82 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 23120 mask 82 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 23120 mask 82 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 23120 mask 83 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 23120 mask 83 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 23120 mask 83 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 23120 mask 83 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 23120 mask 84 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 23120 mask 84 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 23120 mask 84 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 23120 mask 84 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 23120 mask 85 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 23120 mask 85 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 23120 mask 85 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 23120 mask 85 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 23120 mask 86 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 23120 mask 86 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 23120 mask 87 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 23120 mask 87 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 23120 mask 87 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 23120 mask 87 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 23120 mask 88 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 23120 mask 88 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 23120 mask 88 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 23120 mask 88 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 23120 mask 89 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 23120 mask 89 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 23120 mask 90 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 23120 mask 90 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 23120 mask 90 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 23120 mask 90 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 23120 mask 91 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 23120 mask 91 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 23120 mask 92 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 23120 mask 92 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 23120 mask 93 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 23120 mask 93 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 23120 mask 93 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 23120 mask 93 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 23120 mask 94 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 23120 mask 94 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 23120 mask 95 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 23120 mask 95 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 23120 mask 96 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 23120 mask 96 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 23120 mask 96 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 23120 mask 96 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 23120 mask 97 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 23120 mask 97 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 23120 mask 98 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 23120 mask 98 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 23120 mask 99 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 23120 mask 99 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 23120 mask 100 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 23120 mask 100 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 23120 mask 101 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 23120 mask 101 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 23120 mask 102 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 23120 mask 102 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 23120 mask 103 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 23120 mask 103 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 23120 mask 104 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 23120 mask 104 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 23120 mask 105 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 23120 mask 105 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 23120 mask 106 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 23120 mask 106 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 23120 mask 107 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 23120 mask 107 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 23120 mask 108 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 23120 mask 108 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 23120 mask 109 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 23120 mask 109 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 23120 mask 110 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 23120 mask 110 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 23120 mask 111 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 23120 mask 111 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 23120 mask 113 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 23120 mask 113 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 23120 mask 114 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 23120 mask 114 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 23120 mask 115 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 23120 mask 115 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 23120 mask 117 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 23120 mask 117 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 23120 mask 118 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 23120 mask 118 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 23120 mask 120 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 23120 mask 120 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 23120 mask 121 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 23120 mask 121 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 23120 mask 123 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 23120 mask 123 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 23120 mask 125 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 23120 mask 125 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 23120 mask 126 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 23120 mask 126 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 23120 mask 128 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 23120 mask 128 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 23120 mask 130 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 23120 mask 130 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 23120 mask 132 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 23120 mask 132 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 23120 mask 134 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 23120 mask 134 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 23120 mask 137 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 23120 mask 137 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 23120 mask 139 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 23120 mask 139 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 23120 mask 142 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 23120 mask 142 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 23120 mask 144 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 23120 mask 144 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 23120 mask 147 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 23120 mask 147 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 23120 mask 150 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 23120 mask 150 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 23120 mask 153 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 23120 mask 153 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 23120 mask 156 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 23120 mask 156 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 23120 mask 160 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 23120 mask 160 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 23120 mask 164 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 23120 mask 164 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 23120 mask 168 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 23120 mask 168 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 23120 mask 172 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 23120 mask 172 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 23120 mask 177 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 23120 mask 177 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 23120 mask 182 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 23120 mask 182 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 23120 mask 188 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 23120 mask 188 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 23120 mask 194 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 23120 mask 194 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 23120 mask 201 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 23120 mask 201 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 23120 mask 208 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 23120 mask 208 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 23120 mask 217 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 23120 mask 217 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 23120 mask 226 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 23120 mask 226 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 23120 mask 237 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 23120 mask 237 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 23120 mask 250 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 23120 mask 250 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 23120 mask 265 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 23120 mask 265 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 23120 mask 283 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 23120 mask 283 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 23120 mask 305 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 23120 mask 305 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 23120 mask 333 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 23120 mask 333 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 23120 mask 371 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 23120 mask 371 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 23120 mask 423 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 23120 mask 423 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 23120 mask 505 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 23120 mask 505 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 23120 mask 655 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 23120 mask 655 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 23120 mask 1036 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 23120 mask 1036 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 23120 mask 1 z256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 20 34 34 269 P 23658 ops=true :=
  PivotSteps.verify_of_pass 20 34 34 269 P 23658 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 23120 mask 46 23612 z0 z1 step0 (PivotSteps.append 23120 mask 46 23566 z1 z2 step1 (PivotSteps.append 23120 mask 47 23519 z2 z3 step2 (PivotSteps.append 23120 mask 47 23472 z3 z4 step3 (PivotSteps.append 23120 mask 47 23425 z4 z5 step4 (PivotSteps.append 23120 mask 47 23378 z5 z6 step5 (PivotSteps.append 23120 mask 47 23331 z6 z7 step6 (PivotSteps.append 23120 mask 47 23284 z7 z8 step7 (PivotSteps.append 23120 mask 47 23237 z8 z9 step8 (PivotSteps.append 23120 mask 47 23190 z9 z10 step9 (PivotSteps.append 23120 mask 47 23143 z10 z11 step10 (PivotSteps.append 23120 mask 47 23096 z11 z12 step11 (PivotSteps.append 23120 mask 48 23048 z12 z13 step12 (PivotSteps.append 23120 mask 48 23000 z13 z14 step13 (PivotSteps.append 23120 mask 48 22952 z14 z15 step14 (PivotSteps.append 23120 mask 48 22904 z15 z16 step15 (PivotSteps.append 23120 mask 48 22856 z16 z17 step16 (PivotSteps.append 23120 mask 48 22808 z17 z18 step17 (PivotSteps.append 23120 mask 48 22760 z18 z19 step18 (PivotSteps.append 23120 mask 48 22712 z19 z20 step19 (PivotSteps.append 23120 mask 48 22664 z20 z21 step20 (PivotSteps.append 23120 mask 48 22616 z21 z22 step21 (PivotSteps.append 23120 mask 49 22567 z22 z23 step22 (PivotSteps.append 23120 mask 49 22518 z23 z24 step23 (PivotSteps.append 23120 mask 49 22469 z24 z25 step24 (PivotSteps.append 23120 mask 49 22420 z25 z26 step25 (PivotSteps.append 23120 mask 49 22371 z26 z27 step26 (PivotSteps.append 23120 mask 49 22322 z27 z28 step27 (PivotSteps.append 23120 mask 49 22273 z28 z29 step28 (PivotSteps.append 23120 mask 49 22224 z29 z30 step29 (PivotSteps.append 23120 mask 49 22175 z30 z31 step30 (PivotSteps.append 23120 mask 50 22125 z31 z32 step31 (PivotSteps.append 23120 mask 50 22075 z32 z33 step32 (PivotSteps.append 23120 mask 50 22025 z33 z34 step33 (PivotSteps.append 23120 mask 50 21975 z34 z35 step34 (PivotSteps.append 23120 mask 50 21925 z35 z36 step35 (PivotSteps.append 23120 mask 50 21875 z36 z37 step36 (PivotSteps.append 23120 mask 50 21825 z37 z38 step37 (PivotSteps.append 23120 mask 50 21775 z38 z39 step38 (PivotSteps.append 23120 mask 50 21725 z39 z40 step39 (PivotSteps.append 23120 mask 51 21674 z40 z41 step40 (PivotSteps.append 23120 mask 51 21623 z41 z42 step41 (PivotSteps.append 23120 mask 51 21572 z42 z43 step42 (PivotSteps.append 23120 mask 51 21521 z43 z44 step43 (PivotSteps.append 23120 mask 51 21470 z44 z45 step44 (PivotSteps.append 23120 mask 51 21419 z45 z46 step45 (PivotSteps.append 23120 mask 51 21368 z46 z47 step46 (PivotSteps.append 23120 mask 51 21317 z47 z48 step47 (PivotSteps.append 23120 mask 52 21265 z48 z49 step48 (PivotSteps.append 23120 mask 52 21213 z49 z50 step49 (PivotSteps.append 23120 mask 52 21161 z50 z51 step50 (PivotSteps.append 23120 mask 52 21109 z51 z52 step51 (PivotSteps.append 23120 mask 52 21057 z52 z53 step52 (PivotSteps.append 23120 mask 52 21005 z53 z54 step53 (PivotSteps.append 23120 mask 52 20953 z54 z55 step54 (PivotSteps.append 23120 mask 52 20901 z55 z56 step55 (PivotSteps.append 23120 mask 53 20848 z56 z57 step56 (PivotSteps.append 23120 mask 53 20795 z57 z58 step57 (PivotSteps.append 23120 mask 53 20742 z58 z59 step58 (PivotSteps.append 23120 mask 53 20689 z59 z60 step59 (PivotSteps.append 23120 mask 53 20636 z60 z61 step60 (PivotSteps.append 23120 mask 53 20583 z61 z62 step61 (PivotSteps.append 23120 mask 53 20530 z62 z63 step62 (PivotSteps.append 23120 mask 54 20476 z63 z64 step63 (PivotSteps.append 23120 mask 54 20422 z64 z65 step64 (PivotSteps.append 23120 mask 54 20368 z65 z66 step65 (PivotSteps.append 23120 mask 54 20314 z66 z67 step66 (PivotSteps.append 23120 mask 54 20260 z67 z68 step67 (PivotSteps.append 23120 mask 54 20206 z68 z69 step68 (PivotSteps.append 23120 mask 54 20152 z69 z70 step69 (PivotSteps.append 23120 mask 55 20097 z70 z71 step70 (PivotSteps.append 23120 mask 55 20042 z71 z72 step71 (PivotSteps.append 23120 mask 55 19987 z72 z73 step72 (PivotSteps.append 23120 mask 55 19932 z73 z74 step73 (PivotSteps.append 23120 mask 55 19877 z74 z75 step74 (PivotSteps.append 23120 mask 55 19822 z75 z76 step75 (PivotSteps.append 23120 mask 55 19767 z76 z77 step76 (PivotSteps.append 23120 mask 56 19711 z77 z78 step77 (PivotSteps.append 23120 mask 56 19655 z78 z79 step78 (PivotSteps.append 23120 mask 56 19599 z79 z80 step79 (PivotSteps.append 23120 mask 56 19543 z80 z81 step80 (PivotSteps.append 23120 mask 56 19487 z81 z82 step81 (PivotSteps.append 23120 mask 56 19431 z82 z83 step82 (PivotSteps.append 23120 mask 57 19374 z83 z84 step83 (PivotSteps.append 23120 mask 57 19317 z84 z85 step84 (PivotSteps.append 23120 mask 57 19260 z85 z86 step85 (PivotSteps.append 23120 mask 57 19203 z86 z87 step86 (PivotSteps.append 23120 mask 57 19146 z87 z88 step87 (PivotSteps.append 23120 mask 57 19089 z88 z89 step88 (PivotSteps.append 23120 mask 58 19031 z89 z90 step89 (PivotSteps.append 23120 mask 58 18973 z90 z91 step90 (PivotSteps.append 23120 mask 58 18915 z91 z92 step91 (PivotSteps.append 23120 mask 58 18857 z92 z93 step92 (PivotSteps.append 23120 mask 58 18799 z93 z94 step93 (PivotSteps.append 23120 mask 59 18740 z94 z95 step94 (PivotSteps.append 23120 mask 59 18681 z95 z96 step95 (PivotSteps.append 23120 mask 59 18622 z96 z97 step96 (PivotSteps.append 23120 mask 59 18563 z97 z98 step97 (PivotSteps.append 23120 mask 59 18504 z98 z99 step98 (PivotSteps.append 23120 mask 59 18445 z99 z100 step99 (PivotSteps.append 23120 mask 60 18385 z100 z101 step100 (PivotSteps.append 23120 mask 60 18325 z101 z102 step101 (PivotSteps.append 23120 mask 60 18265 z102 z103 step102 (PivotSteps.append 23120 mask 60 18205 z103 z104 step103 (PivotSteps.append 23120 mask 60 18145 z104 z105 step104 (PivotSteps.append 23120 mask 61 18084 z105 z106 step105 (PivotSteps.append 23120 mask 61 18023 z106 z107 step106 (PivotSteps.append 23120 mask 61 17962 z107 z108 step107 (PivotSteps.append 23120 mask 61 17901 z108 z109 step108 (PivotSteps.append 23120 mask 61 17840 z109 z110 step109 (PivotSteps.append 23120 mask 62 17778 z110 z111 step110 (PivotSteps.append 23120 mask 62 17716 z111 z112 step111 (PivotSteps.append 23120 mask 62 17654 z112 z113 step112 (PivotSteps.append 23120 mask 62 17592 z113 z114 step113 (PivotSteps.append 23120 mask 63 17529 z114 z115 step114 (PivotSteps.append 23120 mask 63 17466 z115 z116 step115 (PivotSteps.append 23120 mask 63 17403 z116 z117 step116 (PivotSteps.append 23120 mask 63 17340 z117 z118 step117 (PivotSteps.append 23120 mask 64 17276 z118 z119 step118 (PivotSteps.append 23120 mask 64 17212 z119 z120 step119 (PivotSteps.append 23120 mask 64 17148 z120 z121 step120 (PivotSteps.append 23120 mask 64 17084 z121 z122 step121 (PivotSteps.append 23120 mask 64 17020 z122 z123 step122 (PivotSteps.append 23120 mask 65 16955 z123 z124 step123 (PivotSteps.append 23120 mask 65 16890 z124 z125 step124 (PivotSteps.append 23120 mask 65 16825 z125 z126 step125 (PivotSteps.append 23120 mask 65 16760 z126 z127 step126 (PivotSteps.append 23120 mask 66 16694 z127 z128 step127 (PivotSteps.append 23120 mask 66 16628 z128 z129 step128 (PivotSteps.append 23120 mask 66 16562 z129 z130 step129 (PivotSteps.append 23120 mask 67 16495 z130 z131 step130 (PivotSteps.append 23120 mask 67 16428 z131 z132 step131 (PivotSteps.append 23120 mask 67 16361 z132 z133 step132 (PivotSteps.append 23120 mask 67 16294 z133 z134 step133 (PivotSteps.append 23120 mask 68 16226 z134 z135 step134 (PivotSteps.append 23120 mask 68 16158 z135 z136 step135 (PivotSteps.append 23120 mask 68 16090 z136 z137 step136 (PivotSteps.append 23120 mask 68 16022 z137 z138 step137 (PivotSteps.append 23120 mask 69 15953 z138 z139 step138 (PivotSteps.append 23120 mask 69 15884 z139 z140 step139 (PivotSteps.append 23120 mask 69 15815 z140 z141 step140 (PivotSteps.append 23120 mask 70 15745 z141 z142 step141 (PivotSteps.append 23120 mask 70 15675 z142 z143 step142 (PivotSteps.append 23120 mask 70 15605 z143 z144 step143 (PivotSteps.append 23120 mask 71 15534 z144 z145 step144 (PivotSteps.append 23120 mask 71 15463 z145 z146 step145 (PivotSteps.append 23120 mask 71 15392 z146 z147 step146 (PivotSteps.append 23120 mask 72 15320 z147 z148 step147 (PivotSteps.append 23120 mask 72 15248 z148 z149 step148 (PivotSteps.append 23120 mask 72 15176 z149 z150 step149 (PivotSteps.append 23120 mask 73 15103 z150 z151 step150 (PivotSteps.append 23120 mask 73 15030 z151 z152 step151 (PivotSteps.append 23120 mask 73 14957 z152 z153 step152 (PivotSteps.append 23120 mask 74 14883 z153 z154 step153 (PivotSteps.append 23120 mask 74 14809 z154 z155 step154 (PivotSteps.append 23120 mask 74 14735 z155 z156 step155 (PivotSteps.append 23120 mask 75 14660 z156 z157 step156 (PivotSteps.append 23120 mask 75 14585 z157 z158 step157 (PivotSteps.append 23120 mask 76 14509 z158 z159 step158 (PivotSteps.append 23120 mask 76 14433 z159 z160 step159 (PivotSteps.append 23120 mask 76 14357 z160 z161 step160 (PivotSteps.append 23120 mask 77 14280 z161 z162 step161 (PivotSteps.append 23120 mask 77 14203 z162 z163 step162 (PivotSteps.append 23120 mask 78 14125 z163 z164 step163 (PivotSteps.append 23120 mask 78 14047 z164 z165 step164 (PivotSteps.append 23120 mask 79 13968 z165 z166 step165 (PivotSteps.append 23120 mask 79 13889 z166 z167 step166 (PivotSteps.append 23120 mask 79 13810 z167 z168 step167 (PivotSteps.append 23120 mask 80 13730 z168 z169 step168 (PivotSteps.append 23120 mask 80 13650 z169 z170 step169 (PivotSteps.append 23120 mask 81 13569 z170 z171 step170 (PivotSteps.append 23120 mask 81 13488 z171 z172 step171 (PivotSteps.append 23120 mask 82 13406 z172 z173 step172 (PivotSteps.append 23120 mask 82 13324 z173 z174 step173 (PivotSteps.append 23120 mask 83 13241 z174 z175 step174 (PivotSteps.append 23120 mask 83 13158 z175 z176 step175 (PivotSteps.append 23120 mask 84 13074 z176 z177 step176 (PivotSteps.append 23120 mask 84 12990 z177 z178 step177 (PivotSteps.append 23120 mask 85 12905 z178 z179 step178 (PivotSteps.append 23120 mask 85 12820 z179 z180 step179 (PivotSteps.append 23120 mask 86 12734 z180 z181 step180 (PivotSteps.append 23120 mask 87 12647 z181 z182 step181 (PivotSteps.append 23120 mask 87 12560 z182 z183 step182 (PivotSteps.append 23120 mask 88 12472 z183 z184 step183 (PivotSteps.append 23120 mask 88 12384 z184 z185 step184 (PivotSteps.append 23120 mask 89 12295 z185 z186 step185 (PivotSteps.append 23120 mask 90 12205 z186 z187 step186 (PivotSteps.append 23120 mask 90 12115 z187 z188 step187 (PivotSteps.append 23120 mask 91 12024 z188 z189 step188 (PivotSteps.append 23120 mask 92 11932 z189 z190 step189 (PivotSteps.append 23120 mask 93 11839 z190 z191 step190 (PivotSteps.append 23120 mask 93 11746 z191 z192 step191 (PivotSteps.append 23120 mask 94 11652 z192 z193 step192 (PivotSteps.append 23120 mask 95 11557 z193 z194 step193 (PivotSteps.append 23120 mask 96 11461 z194 z195 step194 (PivotSteps.append 23120 mask 96 11365 z195 z196 step195 (PivotSteps.append 23120 mask 97 11268 z196 z197 step196 (PivotSteps.append 23120 mask 98 11170 z197 z198 step197 (PivotSteps.append 23120 mask 99 11071 z198 z199 step198 (PivotSteps.append 23120 mask 100 10971 z199 z200 step199 (PivotSteps.append 23120 mask 101 10870 z200 z201 step200 (PivotSteps.append 23120 mask 102 10768 z201 z202 step201 (PivotSteps.append 23120 mask 103 10665 z202 z203 step202 (PivotSteps.append 23120 mask 104 10561 z203 z204 step203 (PivotSteps.append 23120 mask 105 10456 z204 z205 step204 (PivotSteps.append 23120 mask 106 10350 z205 z206 step205 (PivotSteps.append 23120 mask 107 10243 z206 z207 step206 (PivotSteps.append 23120 mask 108 10135 z207 z208 step207 (PivotSteps.append 23120 mask 109 10026 z208 z209 step208 (PivotSteps.append 23120 mask 110 9916 z209 z210 step209 (PivotSteps.append 23120 mask 111 9805 z210 z211 step210 (PivotSteps.append 23120 mask 113 9692 z211 z212 step211 (PivotSteps.append 23120 mask 114 9578 z212 z213 step212 (PivotSteps.append 23120 mask 115 9463 z213 z214 step213 (PivotSteps.append 23120 mask 117 9346 z214 z215 step214 (PivotSteps.append 23120 mask 118 9228 z215 z216 step215 (PivotSteps.append 23120 mask 120 9108 z216 z217 step216 (PivotSteps.append 23120 mask 121 8987 z217 z218 step217 (PivotSteps.append 23120 mask 123 8864 z218 z219 step218 (PivotSteps.append 23120 mask 125 8739 z219 z220 step219 (PivotSteps.append 23120 mask 126 8613 z220 z221 step220 (PivotSteps.append 23120 mask 128 8485 z221 z222 step221 (PivotSteps.append 23120 mask 130 8355 z222 z223 step222 (PivotSteps.append 23120 mask 132 8223 z223 z224 step223 (PivotSteps.append 23120 mask 134 8089 z224 z225 step224 (PivotSteps.append 23120 mask 137 7952 z225 z226 step225 (PivotSteps.append 23120 mask 139 7813 z226 z227 step226 (PivotSteps.append 23120 mask 142 7671 z227 z228 step227 (PivotSteps.append 23120 mask 144 7527 z228 z229 step228 (PivotSteps.append 23120 mask 147 7380 z229 z230 step229 (PivotSteps.append 23120 mask 150 7230 z230 z231 step230 (PivotSteps.append 23120 mask 153 7077 z231 z232 step231 (PivotSteps.append 23120 mask 156 6921 z232 z233 step232 (PivotSteps.append 23120 mask 160 6761 z233 z234 step233 (PivotSteps.append 23120 mask 164 6597 z234 z235 step234 (PivotSteps.append 23120 mask 168 6429 z235 z236 step235 (PivotSteps.append 23120 mask 172 6257 z236 z237 step236 (PivotSteps.append 23120 mask 177 6080 z237 z238 step237 (PivotSteps.append 23120 mask 182 5898 z238 z239 step238 (PivotSteps.append 23120 mask 188 5710 z239 z240 step239 (PivotSteps.append 23120 mask 194 5516 z240 z241 step240 (PivotSteps.append 23120 mask 201 5315 z241 z242 step241 (PivotSteps.append 23120 mask 208 5107 z242 z243 step242 (PivotSteps.append 23120 mask 217 4890 z243 z244 step243 (PivotSteps.append 23120 mask 226 4664 z244 z245 step244 (PivotSteps.append 23120 mask 237 4427 z245 z246 step245 (PivotSteps.append 23120 mask 250 4177 z246 z247 step246 (PivotSteps.append 23120 mask 265 3912 z247 z248 step247 (PivotSteps.append 23120 mask 283 3629 z248 z249 step248 (PivotSteps.append 23120 mask 305 3324 z249 z250 step249 (PivotSteps.append 23120 mask 333 2991 z250 z251 step250 (PivotSteps.append 23120 mask 371 2620 z251 z252 step251 (PivotSteps.append 23120 mask 423 2197 z252 z253 step252 (PivotSteps.append 23120 mask 505 1692 z253 z254 step253 (PivotSteps.append 23120 mask 655 1037 z254 z255 step254 (PivotSteps.append 23120 mask 1036 1 z255 z256 step255 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex23120

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness23120 : BoundedSquare 20 34 :=
  LiftTwo.bounded 20 34 Ex23120.P 23658 Ex23120.ops (by decide) (by decide) Ex23120.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness23120
