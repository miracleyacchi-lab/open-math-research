import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
namespace Friedland.Binary.Ex25392
def P : Array Point := #[(3459,8717572916860,11308055769940),(1578,14819695464074,10474569013676),(3105,56348799064146,46170334483520),(3647,65932305318503,68158814862369),(1723,1604940575413,35533859255073),(166,29951144428318,63408243867194),(1061,7140901102555,35354151319952),(3955,18291560920939,40381426905249),(2095,15539492343114,47747540755053),(1991,45522667486352,56654029461719),(1659,24650110361216,53328538733125),(3762,12689206292970,69701306870962),(3211,35438037334592,52562137724001),(3400,2772260219271,63739145903577),(1243,7102142823535,14503050652089),(3965,69542819059457,37676697218523),(1953,14029043707209,42124614633187),(1467,25229755160518,58104112192211),(2390,51483362372408,33934418702450),(3653,58993395373571,55666407516557),(3720,64634543237353,27345937518727),(895,11920981383664,41264359704283),(2068,47333536188030,59902912057524),(571,68011680791571,56160411583011),(1155,4087809634536,46231115942723),(573,47583034923699,16687043382),(3096,59490271517790,12806478986659),(389,24086872183418,35666707404675),(2533,17641704759148,17908167933577),(3275,41992398678325,4618518717899),(1027,31125290488681,60509618875454),(4044,12303645090988,66354075069667),(3727,33187269005901,21310876190832),(2182,28843631470859,28715174150755),(4026,40050140959599,57000160938676),(2889,35789424767820,4382514532513),(3319,21916863824479,45102155071294),(2466,25132640796996,8963319825901),(3696,58945800376029,20200257482819),(602,17659434993933,58401803290438),(1271,39445638549283,3905559897022),(405,874845422251,2529486036984),(2990,52181524577434,29405413406812),(303,23635544649221,34609451653022),(3682,3215809587483,60751839790089),(3484,19763482363339,50468451155312),(2802,16896980465573,47395314665037),(1353,67073482775192,10654519772290),(1934,24784030729500,69435921469725),(2293,20257686280627,28932414849350),(413,25278774782797,43048608303855),(1450,66634657853486,27210620473028),(1779,44598476302717,3309095702555),(1296,43704959169845,33136108544111),(2503,50354764992661,10654861015814),(2624,27304439818630,2280714513108),(3740,29161747694918,43446163879074),(838,45800796387548,44328927412567),(3960,103425918237,7410209774278),(2264,13531700670858,38644827581503),(1954,23530831237296,24393906674522),(1814,16845549272325,26977526991489),(3545,44853301669959,54635348755383),(2136,26643606863674,34504811458298),(1067,61601471889144,62011214547807),(256,39980449433604,42932751479598),(3298,29162289083144,32876689671508),(3763,28303969967449,44494204750143),(2248,49387277841688,23776655119988),(3752,29431553187334,8747347171416),(58,46599416706690,48030488212042),(383,3292990106485,43773076674739),(2948,31336792960200,55487955466878),(3442,18241000495724,8945768902534),(1634,11096913514584,64162338060963),(2910,37123319461175,56248556633978),(3379,34290524736000,64520260597062),(3216,39509009190100,61399760614635),(2737,53161404285713,47923062753952),(2562,62195421710413,57019914516961),(5,34802287117456,36520628981482),(2507,21957272735576,55275629660302),(2022,32855802899448,13310085788108),(3392,56930005642637,55035874931736),(3554,61576184710624,31281930557303),(1365,57170198767600,53242010532221),(1000,13230282273307,32049864057636),(2992,70328150560824,55561228328004),(1333,44551537009830,5302704120195),(2883,5875423227301,3143729219030),(3566,51057873061022,65746938149088),(258,69441591828355,34209586228336),(783,28273832971378,63407699066771),(3757,47746934737933,66481913261437),(2325,22249723678035,46903276526671),(909,15023810173430,40237698568065),(978,50474517043322,15199356157544),(3291,166450400230,6576581291907),(3964,57896074301468,57658975347763),(584,37180139289420,62542818494698),(3290,6883166394306,54845132184302),(2225,8367414311787,49153763582218),(1835,45688180012302,29564509222276),(374,61474719528988,21485604421383),(330,19702313853776,7984110065502),(4069,68855577978955,29975202494383),(1311,7048823966618,39831062168490),(3585,60088635181000,64941718234461),(2081,27916955722517,65846504529903),(4088,5723592127690,29244882279083),(3821,19327446657719,6979592107515),(2005,31876877393089,54453378483523),(447,55756405689682,51669127259945),(1235,60611075749859,2164468327431),(2258,9385605152657,31438264431077),(1193,36651762985602,48303053712417),(2895,45796451471697,2119209962102),(512,24423954044148,64688635432211),(2243,61349807246913,67713870520882),(1363,19590009152394,50845216563198),(3337,1309326104871,5524412790976),(3778,2860629885974,4949316313960),(2214,47919833749758,25280698818794),(833,39291476095310,2068850421028),(3948,66603409542109,24478502295330),(2471,66036697972843,700843776834),(2242,64027514737071,68564128928756),(2407,2958585807175,57630861139916),(1179,52715768711985,4962258336569),(1823,49353302566095,62872293609231),(376,46117673464226,14633569008250),(2443,50128687111412,14409629159856),(3269,63525332882890,47410679476102),(1577,45047586948886,66025381626006),(1299,26209760643418,8671113356300),(2358,37855289460243,505723709615),(992,14625129385378,25972926793719),(1190,41314903519407,1733833056260),(754,624020245844,42562837230172),(776,10626343758381,60456959797910),(3365,23460276910772,13156094229562),(765,55565441507352,7908984913566),(136,50557637159534,24238547836073),(2510,23798816257847,67498449662169),(4020,43665985101308,9157979316575),(2690,2899256106832,68010927117387),(1066,11528850240759,25487229803615),(1952,69093780627743,33308910251070),(283,20373535788664,20594200281620),(368,27781398552631,65941905694618),(2781,38598825146008,67426169356149),(3104,20646464595469,44747345285050),(534,33638677338621,12950730783635),(3592,16869474138348,69873074970225),(613,3397034607086,7215892129351),(3783,12637116118356,40873198985027),(159,36807255703515,11005028042240),(3451,4989586604766,63167701459415),(329,28369558950664,66542559362946),(3679,23119102688832,56603911878484),(2865,29181292972770,22227412750359),(3781,6992673412169,17087563174726),(3398,63941586881990,53116876984532),(2215,33356782640003,20479194102609),(2800,59168917219594,29538089806381),(1603,68697133776509,3254138646140),(3432,24184154801516,9306597020926),(2149,33711732277272,1445691181097),(1129,49229413397587,5482069632858),(2138,30015369217940,5152681583044),(3325,21243070700497,29571416855732),(965,51704255475102,38754775767728),(3480,62937106905355,52134102963556),(882,64717235788324,10015547609230),(3667,44101439548664,29710827440767),(2784,26429358227163,44823558722047),(2416,68581205067784,5950052546248),(3381,44959681146235,31298492089120),(3891,4630348071274,25982974938610),(1718,5960588996324,66776592636225),(2375,52764523807891,4069606957364),(1128,4300211703286,28752127841495),(1846,551408568426,29356137664474),(2018,27711550229216,51243091413236),(2705,36522496958136,22565334098139),(2627,31560664461892,14355676061082),(4081,34385165230167,20638913852423),(2869,41157762304762,33139762961803),(3756,47801759389175,66868736916053),(4025,29769351425442,56050119749712),(3250,25916191994969,19486733120985),(1464,69553645876324,39277957640040),(338,18360981353430,48428357062067),(1329,54686037147730,55989854575203),(473,30344659406671,31394933602274),(1993,25225167326975,28063008226381),(2405,4493029766118,54018599885791),(2582,60768727683991,30380114890824),(1374,49400081871464,17446907646915),(3462,63539864799506,31911433201812),(780,31780721384403,65942094850394),(996,47634419010960,10030996401501),(67,8367462535619,32540198526073),(2997,28005321744366,44846465882049),(1111,14582515541730,34007922561817),(480,2961985529280,14331253750415),(2890,66709419330466,130114867410),(904,15194724275545,49189531042947),(1524,10297714155913,43540012299442),(3255,13929028322031,547445168075),(699,26600701311682,21007624500918),(1746,38450100474754,54087014748545),(3342,10650775807153,44259546942761),(255,69570330142451,38363941355780),(3208,69173009135415,10993437635026),(600,10443161017161,49698888546110),(3504,28563954468156,33173259461427),(2858,47844382460674,47721779138159),(897,61759152546327,53487365254683),(186,34860193234326,16355067607647),(3347,64530506305268,53620707072299),(2351,22694125218931,19707050726230),(2598,35076282938247,69246177447198),(3728,35089875004547,8499833133342),(3836,47152878558012,62183696489404),(2189,14215803586084,2854729421514),(2467,42909054634244,18051748632613),(2788,15397162749488,37020034362077),(304,23940189389120,40930568297435),(110,67734664759930,27881681993584),(510,63263781810364,7178799827728),(2601,57571108549457,17775781082760),(773,2496758226362,19943052809401),(2484,10439025848323,53145372549890),(3401,18076978258562,63950656639185),(2360,55180032941947,41898247918746),(491,59271218293219,2491447217322),(375,41022860458637,55748978106859),(1517,50531554599991,21506028623262),(3416,56791091437517,23916669864675),(4017,4670649938160,37306593533007),(476,5956260413432,17527157891237),(150,61141077928574,64737572608009),(2481,2774186009783,11509490153470),(89,15835829411567,29188890200677),(798,2856713719938,20387612500604),(3937,1075032239601,36577155885672),(3976,59389772246999,40390449783336),(758,23263469550625,44133035491921)]
def ops : ℕ := 0x2000c0010004000c0014003800900240020005800c001e0028008000d001c00440098014002a006800b80160036007000e801e003e00640108018004000880128023004800980147fff005600b80148027006000b0016802a006200bc0198038006800d401d0032006c00e401b803b0078010001f803d008200f80218042008a01180240044008e0124025004c009e0138029004b00a0014402a004d00a6015402b005700b6016002f805d00b4017802c805cfffe0184030006200c60190032806800d40198034806700d801ac037006f00e001c4036807400e401d4039807600ee01e403d007c00f001f403d807f00fc020c0408082010c02000420087011002140450089011e0233fff808b011c023404880900124024c04a0099012c025404b80980134026c04f009f013a028805200a00138028405380a30150029405300a9015802a805800ab015a02c405700af016e02cc05900b4016c02d405c80bb017002f005d00bf017a02f806080c00184030c06200c7fffe031406300c80196033406500ce0192033006800cf01aa034406900d301ac035006b80d801b4036c06c80dc01be037406f00e101ce038807000e401ca038c07400e601d603a807480ef01da03c407600f001dc03d007980f501ec03e007d80f9fffe03f007b80fd01f403c807f010101fe04000810103020a0410083010702160420084810c021c043c088810a0224044008a010d022a046008b81190226047008d011e022c048408f811d023604800928122024804a00918127024c04b0095812d025dfffc095012f026004a40988132026604d009a8136026e04e009d013d027204ec09e013f027c05000a18142028805040a40145028c052c0a48147029405380a6015502a0053c0aa0151029a05580a9015302ae05600ac815b02b40573fff815e02ba05800af816102c405900b1816502d0059c0b4816602d605b40b5016c02e005bc0b9817402dc05c80bb817502e205e80bb017802f605e40bf818002f805f40bf0181030606080c20186030a061c0c481880314062c0c6018e031a06500c8818f0325fffc0c80193032a06640cb01980334065c0cd819c033e06880ce81a1034006900d4819e034606940d401aa034e06980d601ab035a06b80d801af036406c40d981b4036a06d80dc01b7037206e80de01bd037606fc0df01c2fffe07040e181c4038a07180e001c7039c07240e501c80398072c0e681cf03a007440e981d703a407580ea01d503b2076c0ee01de03ba077c0ec01da03c407840f281e403d407800f181e603ce07a40f401eb03d807c00f681f103ea07bc0f901ee03e807cc0fb81f803ec0803fff81fa03f607f4100820303fe07f80fc81fc040a0810103820204140824103020c041008381058210041e083410882140426085410b02120436085c10f021d0432086810e02180444088010f8221044a089c111822b0448089bfff8228045408a4116022d045c08bc1190235046008c41198236046808e011d0237047808e411e823e047e08ec1220247048209001210243048a0924123024d04980920125024e04960944127825004a4094c12a825604ae095012c026404b2097012d025bfffe097412f026004cc097c130826204d0099c135826304ca09a4136026a04dc09bc138026d04e209c8139827404ea09e413b027704fa09e013e027a050409f813d827f05060a04142828405100a001438289051c0a2bfff828b051a0a18146029005280a3c148829205260a5414b029e05300a5c14c829a05380a6c15002a305440a9014e829f054c0a8415282a8054e0aa415582aa055c0ab015682af05600ac415c82b405640ad415b02b3056e0af415c02be05840ae816002bb05780afc16082c505860b13fff82c705940b2016302cb05920b3416782ce05980b4016882d405a40b4c16b82d605b40b5416c02d905b60b7016e82e605bc0b7c17202e105c00b8817382e305ca0ba017482ec05d40bb817682eb05e00bbc17902f105e9fffc17982f905ec0bd417b82f805fa0bec17d02fe05fe0c0017e030206080c041828303060e0c24183030a06100c30185831106200c34187030f06240c5c189831806360c5018a831606340c6418e0322063a0c781900326063e0c8c193832106480c94194832afffe0cb0195832f06500cc0197032d06660cc419a8334066c0cdc199033806760ce419d033c067e0cf819e834206800d041a20343068a0d1c1a3034a06920d3c1a4034b069a0d301a7035006a20d581a9835206a80d541ac035906affffc1ad035b06b80d781b0035d06be0d8c1b2036706c20d881b2836806cc0da41b5836d06d80da81b7036f06e00dc41b9837206f40dd01bc037506f20dd81bd837d06f80ddc1c0838606fc0e0c1c1037f07080e001c4038707180e141c4838d071c0e581c5038f0721fffc1c5839107240e4c1ca8394072e0e681cc039907360e701cf039d07420e881cf83a307480e801d303a507520ea01d383ab07580ea81d683b007620ebc1d703b207660ed01db03b9076a0edc1dd03bc077a0ee3fff83bb077e0ef81e203c007840f0c1e083c507900f301e303c707960f241e503ce079a0f441e783d307a80f401e903d607aa0f5c1ec83d807b40f7c1ed83dc07c00f741f083de07c80f941f103e307cc0fa01f383e907d40fb41f603ee07e20fac1f803ef07e40fcc1fa03f707ebfffc1fc03f907ec0fe81fd83fc07fa100c20103fe07fe1000202040708021018202840a08101030204840d081e1054207040b0820104420904160826105020b841d0830106820d8419083e107020f04200842108ffff8425084e10882130424085210a0215042b085a10b8218042c085e10c42190433086810dc21a8439086c10e821c043d087c110021e043b087e11082218445088c1104222044708941124224044c089611342270452089e1140228845508a6115c22c045408b2115822d845afffe117422f845c08bc1180233046108c4118c233846908c811ac234046d08d411b0237047008ca11cc237847808e411d0238847708ea11e423b047b08f811f823d047f0900120423e8483090c12202420485090e120bfff848909141230245848f091c12342480494092212482498495092e126024d0499092c127024d849e093a128c25104a00942127c25204a6094a12a425384ab095012b025504ae095a12bc25804b1096412d025984b7096a12d825c04b9097412f025e84be097e130026104bb0982131c26204c5fffe130c26304c90998132026504cd0996133826804cf09a2135026b04d209a6135c26c84d509b4136c26c04e009b8137826f84e109c4139027284dd09c6139827484eb09ce13a027504ec09da13bffff84ee09e013c827a04f109e613d827a84f809ee13e427d04fb09f813fc27f05010a06140027e85020a08141428305080a121430283850e0a16143c28505110a1a144028b85120a26145028a85160a34146028c851b0a38148828f051d0a401484292051f0a4614942940529fffe149829505270a5614b0296852e0a6614bc29805340a6414c429b05370a6a14e429c053a0a7614f029e85420a7e150029f05410a8815142a185460a8e152c2a4054a0a9815382a4854d0aa0153c2a885520aa8154ffff85560aaa155c2ac05590ab4156c2ae055d0abe15802b085630ac415782b285640acc15a02b3856a0ad615b02b685690ae015b82b905710ae615bc2ba85760aee15d02bc05790af815e82be85800af615f82c085820b0816142bf85830b0e16282c485860b1016302c8058dfffe16382c8858b0b1e16582ca05970b2416542c9859b0b3a16782cc859a0b3816842cc05a30b3e16882d205a00b4e16982d285a90b5016a82d585ad0b5816bc2d705b30b6016c82d885b40b6a16d82dc05b70b7816e42ddffff0b8216e82de85bf0b7c17002e185c40b9417082e305c50b8e17382e485c80b9617402e685cc0ba4173c2e885d60ba6175c2ea85d40bb017642ed85dd0bb817682ef05e30bbe17802f285e10bc417902f305ea0bd0179c2f485eb0bde17b02f685ee0be017c82f985f5fffe17c42fa05f70bf017d82fc85fa0bf617f82fe05fd0c0418002ff86030c0c181430406010c0e1810304860a0c18182c307860d0c20184430a06130c1c185430b06120c2e186830c86180c36187830f861d0c3818843100623fffe18a431286220c48189c314062a0c5818bc31706260c5a18c431586300c6618c831a86370c6818d831c06390c7818e831e86400c7618f832206460c8418fc32186410c8a1924323864d0c901928325864e0c98194432806550ca4193c32986560cae195032d06580cb7fffc32c865c0cba197832f86600cc4198433186660cca19a033486640cce19ac335066c0cde19c033906710cdc19b433a06730cea19e033b86790cec19e833d86810cf819f433f86800cfc1a0834306830d141a1034286880d0e1a2ffff86890d181a3434706900d1e1a5034886970d241a5834d06930d361a5434c869d0d421a6034f069c0d401a9835186a40d4e1ab435486aa0d581ac035706b50d5e1aa035906b10d661aac35a06b60d6e1ae035c86bb0d741af035e86bf0d7c1b0436206c00d85fffc36286c60d8e1b0c36506c80d981b2436686ce0d961b3c36906d40dae1b6036a86da0dac1b4436d86d90dba1b7036f06df0dc01b9437086e40dce1b8837486e30dcc1ba037586ec0dd41bb437706ef0de01bc7fff86f40de41bd437b86f80dec1bcc37c86fb0dfc1be837e86fc0dfe1c0038287010e101c0c38107040e141c2438307070e181c38385870d0e1e1c4838887130e201c5038b07150e2e1c6438e071a0e301c7838d871f0e461c8039087240e441c9438e87260e4e1ca039507290e581cb439c7fff0e601ccc39a07310e6a1cc839b873a0e781cec39c87360e7e1cf83a0073d0e861d043a107440e8a1d203a30747108a1d283a4874b0e9a1d30423074e10882128423884810922130425884d109c2143fff884f10a22154429885b10a4215c42a085610b2216042d086a10b8217842e886410c6219442f886010c22188433086b10d2219c436886f10d021b0437087010ea21cc43a087110e421dc43b087910f421e043e887b1100220443e087e10fe222444288861104221c441874f1109fffc444089111142230448088d111c224c449088b1144225044788971130225844e88951134226444f08a01136227045188a1113e229045388a5114c22a045608a9115c22a845a08ab115a22c045788b5116422dbfff88b3116e22c445c88b8117a22e846008bf117822ec45f08c11186230846208c61190232446288cc1196231c46688ca119c234046788d111a4234c46a08d511ae235846c88e011b4236c46c08dc11ba237846f88e111c8238847288e311d2239847408ea11da239c4760750fffe23ac47788ee11e423c047888f411f023d447b08f311ee23e447e88fa11f823ec47f88fe120024044820903120e24204828913120424184858909121a243c485090c121c244448a89121220245848b89191234246048dffff123a245048f091f1238248c4900921124424944920926124e24a0495092b125224c0499892c126824b84968932126224bc49b0937126a24e049d0939127a24f049d893f128424f84a00943128e25044a20948128a25184a5894a129825244a6894f129c25444a80752fffe25544ab095212a625504ab895a12c025644ad895c12ba25604af095f12c425844b2096312ce25944b5096812d225ac4b3096c12da25bc4b8096e12e425c44ba097312ec25f44bc097912ea25f04bd097e12fe25dc4bd8980fffe26044c18984130426204c2898a131626184c3898c131226384c68991132026584cc8992132a264c4c789941330265c4cd899a133a26704d0899e1340267c4d109a6134a26904d409a3134e26a44d509ac135626b44d709af136826c44d809b2136626e04dd8754136bfffc3aa89b7137226d84dd09bd137826f84df89c0138a27084e209c81382270c4e309c7139427244e589cd139827384e789d013a827584e889d213aa275c4ec89d813a627684ed89e013b827744ef89e113bc278bfff875113c627904f389e913ca27984f409eb13d427bc4f689ec13e027c84f709f113ea27d04f989f613ee27e44fd89fc13f027f84fd09ff140428005030a0313fa28105038a05141028245008a0a141e28305058a0d141c284c5080a161422284850a8a141436286450c0756142e286850e8a1efffe288450e0a20143e288c5120a22144a28985138a29145028a85158a30145828b45170a2f146a28e05190a31146e28d051d0a33146c28f851d8a3c147228f451f8a44148229085228a40148629185238a48fffe29245258a4a149829345270a50149e294852a8a5114a8295852b8a5314b6296052d0a5d14bc296452e0a5f14c4298c5300a6414c229985338a6514d029a85360a6914e029ac5368a6e14de29c45390a7414e629e853a8a7614ee29e053d8a7c14fc29f453c8753fffe29fc5400a8115042a0c5438a84150a2a205458a89150c2a285480a8d151e2a305470a9115262a5054a8a9615302a5c5490a9b15322a7054e8a9e15402a685518a9f15442a845520aa515502a985538aa915542aaffff8aae15642abc5560ab615602ac45568ab315682ad455c0abc156e2ae455e8aba15762af855f8ac015862b045610ac4158e2b245628ac8158c2b285658acc159a2b3c5680ace15a22b485698ad515a82b5856e8ad815ae2b6456d0adb15b82b9056f8ade15c02b84571075715d42b98571ffff15ca2bb85758ae715d02bb45760aef15e02ba45790af615e22bf05798af815e82bd457d0af715f22bf857d8b0215fa2bfc5808b0016062c105848b05160e2c445830b0816142c2c5868b0c161c2c405897fff161e2c4c58a8b1616282c5c58c0b1916362c6858e8b1e16422c7058f8b2016442c905930b23164a2c9c5940b2916542cac5960b31165c2cb45978b3016642cd459a0b3716702ccc59b0b3b16722ce859e0b41167a2cfc5a00b3e16842d0c5a28b4416962d1c5a30758fffe2d205a48b4c169a2d285a78b4e16a02d445aa8b5216b02d5c5aa0b5316ac2d685ac8b5c16b62d7c5ae8b5e16c02d845b10b6516c62d9c5b48b6816c82da85b68b6e16d62d985b60b7116ea2dbc5b80b7316e42dd85ba7fff16ee2de05bd0b7d16f22dfc5be0b8116f62e005bf0b8217062e185c28b84170e2e245c58b8c17102e385c98b96171a2e285c78b9017222e505c90b95172e2e645cd0b9f17302e705ce8b9b17402e885cf0ba117462e9c5d30baa17482ea05d48ba5175e2eac5d707591759fffc5d88bb017642ed45d68bb317682edc5db0bb917702eec5dd0bc017782efc5e08bbd17862ef85e28bca17842f1c5e20bc9178c2f205e60bcb179c2f3c5e68bd117a62f405eb8bd617a82f605e90bd517b42f645ee7fff17b62f745ef8be117bc2f805f10be417c62f9c5f30be817d42fac5f60be517da2fa45f70bef17e22fc85f80bf617e62fe05fa0bf517ee2fe85fd8bfd17f22ff05ff0c0017fe30086028c01180830186018c07181230206050c13181630506070c0c181a303c609075bfffe30446080c17182a305860c0c1a1836307460f0c191838307c6120c20184430986118c25184e30846140c2a185a30a46160c30185630b86178c31186630d06190c35186e30e461d8c36187030f061d0c41187c30f7fff8c43188031106228c3f188431186250c47189631246240c4c189c31346278c5018a231486298c5518a8315862b8c5a18b2316062e8c5b18b831786308c6018be318c6310c6418ca31986340c6718d231b06358c6e18d431b46398c7018de31c46390c7618ee31e063a875c18e831effff8c7a18f231f463f0c8318f8320063f8c82190232106428c86191032246438c8b191832386450c8d192032486478c911926325064b8c95192c326464c0c9b193a326864f0ca01938327c6518ca619423290652ffff194432a46538ca8195832ac6568caa195e32d46570cb1196032d065b0cb7196432cc65c0cb9197c32e86610cbb197a32fc6600cbc1982330c6628cc7198833206630cc91994332c6680cd1199c33306668ccf19a8334866d8cd619a6335466c0cd719b4336466f0760fffe337466f8ce219b833846718ce519cc33906738ce019d633a06778ce919da33b06770cea19e233d067b0cf019e433d46798cf719f233f467c0cfb19f433f067f0cff1a0034086828d011a0634246820d071a0c3423fff8d0a1a1634306880d121a1a343868a0d111a26343c68a8d181a38348068c8d161a36346868b8d1d1a3c347c6910d211a46349c6920d261a4a34a06948d2b1a5c34a86960d301a5e34c46968d321a6634d469b0d341a7234dc6a00d3b1a7434e069e0d3f1a8434f469f075efffe35146a18d411a8835286a38d481a9235346a70d461a98354c6a58d4f1aa035546a90d511aa835586ac8d581aae356c6ae0d5f1aba35786b00d621ac635686b08d651acc35906b50d691ad8359c6b40d6b1adc35c3fff8d6d1aea35bc6b88d771af435c86b98d741aec35e46bd8d781af835f86be8d7f1b00360c6c08d881b0836086c28d891b0e36346c58d861b1836386c78d8a1b2036586c88d921b2636546ca0d981b2e36686ce0d991b3636786d00da11b44367c6d30d9d1b48368c6d3875f1b51fffc6d28da91b5636a86d68db01b5836b86d78db11b6436d46da0db31b7036d86dc8db71b7436f06e08dbd1b7636fc6e10dc31b8836f86e00dc51b9037186e68dc71b92373c6e58dca1b9c37406e60dd11ba4374c6ec7fff1baa375c6eb0dd41bb437746ec8ddc1bbe37786f00ddb1bc237906f28de31bc4379c6f40de61bd237a86f58dec1bda37b86f80def1be637c86f88df41bea37e86fb8df81bec37e46fe8dfc1bfe37ec6ff0e001c04380c7008e051c0838307048e071c0c38207050761fffe382c70c0e0d1c1e38407070e111c24384c70a0e151c2e386470d0e1b1c2c387070e8e1e1c40387c7110e211c4c38907128e231c4e38a07160e2b1c5238a871a8e2d1c5c38c07178e341c6438cc71b0e311c6e38ec71c0e39fffe38f071d0e3d1c8038f871f8e411c8839087218e451c8c39207238e4a1c9239347270e4f1c96394872b0e501c98394472a0e551cb0395c7298e5a1cb8396c72f0e591cba39847310e5f1cc039907330e631cca39a47338e681cd439ac7360e701cda39c473707651cde39d3fff8e721ce639d873a8e771cf439e073c8e7b1cf839f873f8e7d1d023a007410e861d083a0c7428e871d183a207458e891d143a3c7488e8d1d1c3a407490e931d2e3a5074a8e961d3a3a6074c8e9a1d363a73fff8e9f1d443a807520e9e1d423a987518ea51d503ab47560ea71d523ab87550eb21d663abc7558eb01d683ac475b0eb51d6e3ae475c0eba1d783aec75e8ebf1d7c3b047600ec21d8a3b0c7630ec71d903b247650ecc1d883b2c7668ece1d9e3b407690ed11da63b5076b0762fffe3b5c76c8ed81db83b6c76d0edd1daa3b7c76f0ee01dc63b9c7708ee21dd03b907728eeb1dda3ba47760eee1dde3ba87790ef01de23bd077a8ef61de63bdc77f0eff1df23be077d0efb1df83bf47800f011e103c1bfff8f031e083c087838f0a1e123c147878f0b1e203c387868f0c1e223c4878a8f131e323c6078d0f1c1e403c5878b8f211e3a3c6c78f0f251e3e3c887918f241e4e3ca07950f261e523cac7978f2c1e5a3cb87980f311e663cd07990f361e743cd479b8f381e723cec79e0764fffe3cf479f0f411e7e3d087a00f431e883d1c7a50f451e8c3d207a78f491e963d307a90f4d1ea03d507a70f511ea63d587ab8f551eb23d607ae8f5b1eb43d847af0f601eb83d887b20f5f1ec63d947b40f661ee83d9c7b48f6bfffe3da87b70f6c1eda3dc47bc0f7c1ee03de47ba8f761eee3de87bd8f7d1efc3dfc7c18f801f023e087c28f861f083e1c7c50f8c1f163e247c68f8e1f203e207c78f921f223e587ca8f971f283e4c7cd8f982114422c846108921104238846908f2120424c7cc8763fffe426484910912128425884c1095213a42688509097213c426c84f909c2140428885190a5214c42a885390a4215042a485590ad215c42b085790b2216242c085990b4216c42e085b90bd217442ec85f90bc21724303fff90be2182430c86290c82188430886490c6218e432886590cc219a433886890d2219e434c86a90d021ae436486a10d621b0436c86e10dd21b4437887110e021c2437c87210e521cc439c87510e821d243b487890ec21ea43ac87710ef21e043d087b10f221e643dc7ce876621f1fffc87c90fa21f643f487f90fe220043f08811101220c440c8829104220e4438884910b22144420887910c221a444c8881115222c444888a1119222e446888c111b22384474890111e223e44888909127224644908937fff224a44a0896112b225a44c0894912a226244b889a912f226444cc89b1134226e44ec89c1139227444f08a0913d228844f88a0114a228c45088a39143229645208a2914d22a245248a7114c229e454c8a8115222a845548ab915622b045688ac915d22bc456c7cd076a22be45708b0116322ce45888b27fff22ca45988b4116122d645a88b4916c22e045bc8b7117222e645c48ba117622f045e48bd117c22ee45d48bd917d22fc46088c0918422fe46148c19180230c46208c3918a231c46308c4918ffffe462c8c89190231a46488cb919a2328464c8ca9198233846588ce919f234646908d09199234046888cf11a8235646b88d291a6234e46a48d511ad235e46c48d611b0236446cc8da91b6236846e88dc11b7237646f08de91be237e46e48e011c2238847047ce0768fffe470c8e291c8238e47288e311cb239e47448e691cc23a847388e991d523a047488eb11d823b2475c8ed11db23bc47708ee91e023c2477c8f111e323c847988f291e723d247a08f511eb23dc47b08f811ed23de47d08f891f3fffe47d88f911f923f047f08fa91fa23fa47ec8ff1200240648108ff92022410480490312052412482c903920a241e483090712122420485090692192422485490d1213242c485c90c121b2438487490f122024444884911921f24484898914122c2452489c7cf876bfffe48ac915122d246048bc9171233246848c89189236246a48e491b9238247448ec91e123d248248fc91f124824844900922124724924918921924524944930925924d249c4940928924f24a4495092a925724ac496092d925cfffe496492d125e24ba498492f926024c44990931926724d04998932926a24d249ac938926d24d849bc937127424e049e0939127524ec49cc93d127724f249f093d927e24fa49fc942128225064a009429286250e4a20944928a251c4a30946928b25264a447d1076c252c4a4094792971f464a5494d92922533fffc94d129825284a7094e929e253e4a8095092a225464aa495212a625504a9c95292ac25564aa895692ae25604acc95b12b525624ac895c12b425724b0c95d12bd257c4adffff8fa525844aec95f92bc25824b1096012c5258c4b2496512c825984b2c96392ce259a4b4096792d125aa4b5896992d225b24b5c96d92d425b44b7896c12dc25c24b7c97012e225ca4b9897212e725c64ba097592e925d44bb497712ef25d84bc097892f225e84bcc7d4876925ea4bdbfff92fa25f24be097b930025f64bf097f92fd26024bf89811304260c4c0c982930a26124c1c9861308261c4c3c988931026264c509891315261a4c6098d131726364c6498f931d262c4c7098f132026424c90991932526504c8bfff9329264c4c9c995132b265c4cbc996132d26624cc0999133326704cd099a9336267e4cdc99d134026764cf499f134326824cf09a21345268c4d089a3934826924d289a5934e26984d349a9934f26a04d589a8935726a44d649ad935526a84d707d0076e26b5fffc9af135f26ba4d609b0136126c64d889b2136626d24d949b4136b26dc4db09b8136f26e64da89b6937126e84dd49b9137726f04e009bc937a26ec4df49bd937e26f84e049bf938227064e149c2138b270e4e209c3138cfffe4e289c49390271e4e4c9c6938e27224e589c91394272e4e609cc939a27384e789ce939b273e4e889d013a1274a4e8c9d213a627544e9c9d593a827584ebc9d493ad27604ed09d893b5275c4ed89d913b727664ee09dc93bc27764f009e113bd27744f107d20767fffe4efc9df13c627824f149e513c827924f389e393d027b24f2c9e693cc279e4f489e893d427a64f549eb13d827ae4f6c9ee13da27c04f789ef93e327ba4f849f113e427ca4f9c9f313e827d24fac9f513ed27d84fb89f87fff27de4fc89fa13f627e64fdc9fc13f927ea4ff89fe13fb27fe4fe89fe940028065004a0294022808501ca051406281a5020a04940b2818503ca09140e28205050a0b1413282e5054a08941828385064a121425283c5068a0e941b28405088a109423284c50a87d3876d284ffffca141429285650b0a16942e286050cca179432286250d0a1b9436287050d4a1c943a287650fca1e943c288050f8a20944228865118a2214452890511ca24944a28965130a27944e28a05148a29945128aa515ca2a145628b3fffca2c145b28b45170a2f946028ba5188a2f146428c25198a31946728d651a8a32946c28d051a4a36946e28e251c8a39946f28e851c0a3a947628ee51e0a3c948028f451f0a3f147d290251fca41148329085218a4294882912521ca45148e291e522c7d6077129205233fff9491291a5248a4a1496292a524ca4b949929305268a4d949c293a527ca4f14a029425288a5214a3294a529ca5414a6295652b4a5514ac295e52b8a5914b6296052dca5894b3296a52d0a5c94ba297052f3fff94bb297a52fca6014be2984530ca6094c529885318a6394c82992532ca6614ca299a5338a6794d029a4534ca6a14d829a25364a6a94db29ac5368a6e94de29be5370a7014e229c25390a7294e329d0539ca7494ea29d85398a7594ed29dc53c0a7794f129e453cc7d3076ffffe53d4a7a14f81f5453d8a7b94f929f453fca7d94fc29fa53f8a8215002a0c5408a8395012a12540ca8595082a145438a8695132a1e5444a8a15122a185454a8815162a2e5464a8d95182a345478a8e151f2a3a5480a91ffff2a443eb4a9215252a42549ca9315282a5454a4a95952c2a5e54b4a98952e2a6854c8a9815362a6a54e0a9b953b2a725500a9e153a2a7e54f4aa115442a7c5504aa495452a86551caa3154d2a945530aa4154b2a9e554caa8954e2aa45540aaa15592ab055547d787722aadfffcaab955a2ab65574aaf95632abc5570ab115602ac85594ab315692ad655a0ab515672ade55b0ab695702adc55c8abb15712ae855d4ab9957a2af255dcabd957f2af055f4abe15802afc5604ac115832b0a5613fff95882b125630ac3158b2b0e5628ac7158d2b205644ac915942b265654acd15982b2c5664acb959e2b36567cace959c2b445684ad015a32b4a5690ad315a72b5256acad515ac2b5a56a0ad715b12b6456c0ad995af2b6856d4adb15b72b7056ecadf15ba2b7256f07d407752b805707fff95c42b8a56fcae415c32b845728ae695c72b8c5724ae715cc2b96573cae915d12bac5740ae995d52ba8575caed15d92bba5760aed95dc2bbc577caf015e32bce5788af295e12bc857a8af315e92bda57a3fff95f02bdc57bcafa15ec2be257c8af995f62bee57e0afc95fa2bea57ecafe16002bfc5804afe96032c0857fcb0296062c04581cb0516082c1c5830b04960f2c1a5844b0996102c165848b0a16172c2a5868b0b161b2c385878b0f96222c3a5880b0c16232c4a58907d907702c51fffcb1496212c4e58b4b13162c2c5458acb1716322c5e58c0b1996342c6a58c4b1c163a2c6c58e4b1b963b2c785900b1e963e2c8258fcb2216422c865914b2316492c945930b24164d2ca2592cb2796532c9c5943fff96522cac5950b2a96572cb45960b2c965b2cb85980b2f965e2cba5984b3116632cc85998b32966c2cce59acb34166a2cd259b8b37966d2ce059c4b3916732cf059d0b3b16792cf459f0b3b967b2cfe5a04b3e96832cfc5a14b4016822d0c5a20b4216892d0e5a287d80773fffe5a50b470fb42d165a30b48168d2d1e5a44b4996922d2c5a5cb4a96982d345a64b4e169d2d405a84b4f969b2d3c5a88b5296a92d485a9cb5516a62d505ab0b5796ab2d5c5ab4b5816b32d685ac4b5a96b62d785ac8b5b96b82d73fffc7d596ba2d7e5aecb5e96be2d805b14b6416c12d8c5b08b6396c42d925b2cb6196ce2d9a5b28b6816cc2da85b3cb6916d32daa5b68b6b96d82db25b6cb6e16d62dc25b8cb6e96de2dbe5b94b7316e02dc45ba8b7416e72dc85ba4b7596ec2dda5bbc7dc07742de1fffcb7716f12de45bccb7b96f52df05bd0b7c96f62df45bf4b7d96fe2e025c00b8217032df85c08b8317092e0a5c1cb8697082e185c28b85970e2e1e5c44b8a17122e205c4cb8b97162e305c54b8c971e2e385c68b8dffff2e3e5c80b8e97242e425c88b9197262e565c94b93972f2e625cb8b9997322e685ce4b9817362e6a5cdcb9e173a2e765ce0b9e973e2e825d1cba017482e885cfcba117432e8a5d3cba6174a2e8c5d24ba8174b2e9a5d38bab17512ea45d5cbac97532ea85d547d707762eb5fffcbaf175c2ec05d74baf97612ec65d88bb217652ece5da4bb417662ed45db4bb5976c2edc5dbcbb917702ee25dccbba17762eee5de8bba97792ef85df4bbf977b2f045e0cbbc17802f085df8bc097862f0a5e28bc47fff2f165e3cbc3978d2f185e38bc997902f225e48bcb17972f325e50bca97982f365e70bcd179e2f3a5e84bd197a22f3e5e80bd597a42f4a5e98bd397a82f545ea4bd697ac319a6330c6717ae31a0633cc6898d531a66350c6918d631ae6364c6c18da31b65ebc7d88779fffe6370c6f17b931ba637cc7098e031c6639cc7218e531c46398c7498ec31d063a8c7598ef31da63c8c7818ee31ec63e4c7898f331e863d4c7b98f831f663e8c7e98fc31fe63f8c81990032026410c831902320a6423fff97b1320e6428c84990b32186438c869915321e6440c8d191432366470c88991732246458c8c191332426464c8e9922323c647cc9019283246649cc921925325264a8c96192b32606498c97192f326264c8c969937326664d0c9a9936327264e8c9d993f32705ee87da8778fffe64f0c9f193d32806504ca1994532906510ca31949328e6528ca5994232986538ca8994d329e6540ca9195332ac655ccaa995432b26568cac195c32bc6580cad995d32c26588cb2996432be65a0cb3196332ce65a8cb5ffff32d865b4cb4997032dc65bccb8997232e665d0cbb997532f065e8cbb197b32f865e4cbe997e32fe6604cc0198333086608cc39989330a6620cc699863318663ccc5998a33206644cc9198e3328664ccca999633306664ccb999b33386678ccd199d333e5ee07d98777fffe3ed8cd019a13344668ccd319a733486694cd419ab335466a4cd619b0335a66bccd719b6336666d0cd919b1336e66d4cdd19bd337066e4cdf19bf337666f0ce019c1338c6710ce119c733866728ce299c8339a6727fff8fb733986738ce899cb33a66750ce819d2339e6758ceb99d533b06770ced19d933b66774cef19e133c0678ccf119e633c8677ccf299ec33d067a4cf399ea33dc67c0cf599f733de67b4cfa19f533e267cccfd19f233f067e4cfb19fb33fc67f4d0019ff33f85ef07de077a3407fffcd009a02340a6810d039a08340c682cd069a0c34146824d071a10341e6848d0a1a11342a684cd0b9a1634306868d0d9a1c343a6878d0f9a1934426888d129a2334406898d139a29344868a0d169a2a345868bcd177fff345668c4d181a32346e68ccd1a1a35346c68e0d1d9a39347468f0d1e9a3e347e6908d201a4434866918d251a41348e6920d249a45349e692cd261a51349c6934d281a5334a86958d2a9a5734a46968d2c9a5f34b0696cd2f1a5c34c46974d309a6034c65eec7de877cfffe69a0d349a6434ca3ee4d351a6b34d8699cd331a6d34e069bcd371a7134e669dcd391a7534ec69d0d3c1a7d34f269e8d3f1a7b34f86a04d3f9a8035086a18d411a83350a6a20d439a8b35186a34d449a8a351c6a447dd7fff35206a3cd491a9335366a54d4a1a96352e6a68d4e1a9935306a7cd4e9aa135486a78d511aa0354c6a9cd519aa535506aa8d549aab355a6ab0d571aaf35626ac0d5a1ab235666adcd5a9ab635706ae4d5d1abf35766af4d609abc35846af8d601ac335905ef47dd877bfffe6b10d63172835966b1c34f9ac535926b34d661aca35a46b38d681ad335a26b3cd6a9ad835a86b5cd6b1adb35b26b70d6f9ada35c06b78d6e9ae235c66b94d721ae735c26b98d749ae835d46bacd771aec35da6bbffff97be35e46bc0d789af335e86bd4d7c06a535ec6be8d7e1afe35ee6bfcd7e9afb35f26c08d801b01360a6c10d819b07360c6c20d849b0a361a6c3cd861b0b36206c38d899b16362a6c44d8a1b1936246c68d8b9b1836366c74d8e1b1e363e6c80d921b2136465f047df077d3645fffcbdf9b25364c6c9cd981b2836546cacd961b2d36526cb8d991b2f36626cccd9a9b34366e6cd8d9c1b3b36746d00d9c9b4436786cf8da11b3d36826cfcda29b43368e6d18da41b4b36926d40da91b4a369e6d33fff97c7369c6d44da99b4d36ac6d50daa9b5836ae6d64dad9b5a36b86d74db01b5f36bc6d84db11b6336cc6d94db51b6736c86da4db41b6b36d86db4db89b6e36de6de4db91b7036e66dd0dbb1b7536f06ddcdbe1b7b36f46df4dbf1b7f37066e00dc39b81370a5f007e0077f3705fffcdc21b8637126e28dc59b8d371c6e20dc89b8c371e6e48dca9b9737206e4cdcb1b94373a6e64dcc1b9b37406e70dcd1ba3373c6e84dd29b9f37446e98dd21ba937506ea8dd39bac37566eb4dd71bb037626ec8dd7ffff376a6ed0dd99bb637706edcddc9bbc37766ee8dde9bc537806ef8de11bbf37866f04de31bc437906f1cde51bcb37986f34de49bce37a06f44de99bcf37b06f50dea9bd737b86f58dec9bd237b46f6cdef1bdf37ba6f84df11be037d06f90df19be637ca5ed47e0878037ce6fa7fff9bec1f846facdf69bf137d46fb8df79bf037e46fccdfa1bf637ea6fdcdfc9bfa37f66ff0dfc1bfe37fa6ffce009c0038047010e029c06380e700ce049c083814702ce071c0c381a703ce081c113824704ce0bffff382a3f0ce0b1c1938287070e0c1c1a38367078e109c1f38487074e101c22384670a8e129c26384e70a0e171c29385870bce181c2d386470ace1a1c33386270d8e1c9c37387670e0e1d1c35387a70f0e1f1c42387e7110e261c40388e710ce209c45388c5f207ea078c389bfffce249c48389e7128e271c4b38a27148e299c5038a87158e2a9c5738b07164e2d1c5f38b8716ce309c5e38ba7188e301c6338c87194e331c6938ce71a8e359c6c38d071b4e371c6f38e071c4e391c7538e671d3fff9c7a38ee71e0e3b1c7b38fe71f0e3f1c79391a71f4e411c8039087204e419c85390c7220e439c8e39127228e459c8f39227230e481c9239287258e499c95392e7260e4c9c9a39367270e4e9c9f39407278e509ca239467294e539ca4395072b4e549ca6395c5f0c7e2077efffe72acbe11caa395e72c4e581cb2395872cce5b1cb8397272d4e5a1cba397672f0e5f1cb7397a72fce609cc239867300e629cc639987320e621cc739927328e681cce39967334e679cd239b0734ce689cd439aa7358e6d7fff39b85f10e6d9cd739b27380e6f9cde39c27374e711ce439c67394e739ce639d073a4e751cec39de73ace781ced39e273b8e7a1cf239e673dce7c1cf539f273e8e7b1cfc39fa73ece7f1d023a00740ce7f9d063a087404e829d073a127428e841d0b3a1a5f247e807813a23fffce871d0c3a20743ce891d153a2e744ce8c1d143a2c7478e8e1d193a367468e8e9d1f3a407484e921d223a4674b4e931d273a5274a8e941d2e3a5e7494e961d2b3a6074c4e9a1d353a6674c8e9b1d393a6e74ece9c1d3a3a7a7504e9e1d3efffe7508e9f9d463a80750cea29d473a887520ea51d4b3a927534ea61d503a9e7538eaa9d513aa67548eaa1d563ab0755cead9d593ab47570eaf1d5f3ac07584eb11d5d3ac67590eb49d663aca759ceb51d683adc75b0eb69d743ae05ec87b9072e3ad7fffceb787823ae275ccebb1d723af075dcebc9d753af675e8ebe1d7e3afe7604ec01d7d3b047610ec31d833b0a761cec59d903b187620ec49d8a3b1a763cec89d8e3b267650ecb9d923b2a7658ecc9d9a3b3a766c3ca1d983b38767bfff9d9f3b407684ed21da33b44769ced41daa3b4a76b4ed59da93b4c76b0ed71db33b6076d8ed79db23b6276d0eda9dbc3b6e76e0edc9dba3b7676f4edf1dbf3b867700ee21dc23b827718ee51dc83b8a772cee61dc73b9e7734ee49dce3ba65f147df87833ba07748ee89dd4fffe7754eeb1dd73bb07770eed1dde3bba777ceec9de03bb6778cef09de23bc877a4ef41de53bcc779cef51dec3bda77acef79df03be277c8efa1dee3bee77ccefd1df53bf677d8eff1df93bfa77e3fff9dfc3c007808eff9e013c067810f029e073c107834f031e093c187828f059e0e3c207850f079e133c247854f0c1e173c2c7864f089e1d3c38786cf0d1e1e3c407884f0f9e223c467890f129e273c4c78a4f159e283c5878a8f169e2e3c6078c8f199e2f3c705f187e2878dfffe78d0f1a9e313c7878e8f1b1e3b3c6e78e4f1f1e3f3c80790cf1e9e423c887904f231e4a3c8a791cf249e4d3c967920f289e4e3ca07948f2a1e4f3ca67930f2a9e573cb27958f2c1e5a3cb67970f2e9e5e3cbe7980f311e653cc3fffcf319e643ccc79a8f361e6f3cd0799cf349e6d3cdc79c4f399e6b3ce079d0f391e753cec79e0f3d1e7c3cf279dcf3d9e7f3cfc79f4f401e863d027a08f419e843d127a14f451e883d167a30f489e8f3d1c7a34f499e903d0e7a50f491e993d2c5f287e8878e3d2ffffcf4c1e953d367a68f4f1e9d3d467a84f501e9f3d4c7a88f521ea73d4a7a70f541ea93d567aa8f561ead3d607ac8f579eae3d627ad0f599eb63d6a7adcf5d1eb83d767ae4f609ebe3d7a7b08f5f9ec03d787b14f619ec43d8dfffcf641ec73d947b2cf661ec93d9c7b3cf669ed13da47b40f699ed53dae7b50f6d9ed63db87b64f6c1eda3dbe7b74f711ee03dc27b78f721ee93dc67b9cf729ee63dd67ba0f769eea3de07bbcf791eec3ddc7bccf7a1ef63dee7bc4f7c9efa3dfc5f2c7e907902f9bfffcf7c1efc3df67bf4f811ef53dfe7c00f809f033e087c18f839f083e0a7c24f881f0c3e147c2cf869f113e1c7c4cf879f123e287c58f8d1f173e2a7c6cf8e9f183e387c78f8c9f1f3e427c8cf911f243e407c97fff97b03e4e7c98f941f293e547cb0f971f2f3e627cc0f991f2b3e5a7cdcf9a9f343e707ce4f999f363e787cecf9d1f3d3e7e7d04f9f1f443e847d0cfa01f453e907d18fa51f473e967d30fa49f4d3ea27d3cfa71f503ea67d54fac9f573ea87d48fac1f5c3eac5f387e987963eb47d6cfaeffff3ec27d80faf1f5f3ecc7d88fb29f633ec87d9cfb49f743ed07dacfb69f6a3ed87dbcfb99f703ee47dd8fba9f773ef07decfbc9f7e3ef47df4fbe1f853efe7e0cfc09f803f0c7e1cfc21f823f187e23fff9f8b3f227e24fc51f8e3f1e7e34fc81f923f2a7e4cfcc9f973f307e50fcd9f9a3f3c7e58fd09f9f3f407e94fce9fa23f4c7e8cfd49fa43f4e7ea8fd61fae3f507eacfd69fb03f647ebcfd89fb43f667ed4fdb1fb73f707ee4fdd1fbc3f767ef4fdf9fc13f7c5f307ea8791fffe7f08fe01fc43f867f14fe31fca3f907f1cfe49fcb3f9a7f38fe81fcc3f9e7f4cfe89fd23fac7f5cfea1fd53fb27f60fed9fdc3fb47f78fee9fe33fc07f7cff11fe43fca7f84ff49fe83fce7fa8ff59fec3fdc7fbcff37fff3fea7fc4ff69ff03fe47fd0ffe1ff33ffa8004fff20023ffe8001001a00540088029003a00640108035005a01040128031007200f40228059009a0124028805500ba01b4032806100e201a403a807901020214220807d08921114228844d012211540545f3c7eb078f404bfffd08ba1184232847108b211a423e846d08ea11e424a8481090a122424884a10932127424684a5095a12f425484b1097212d426284c109aa133426484dd09a213d426c84e109ca13a428284ed09f213f428084f3fffa0234284850d0a2a147428885210a5a146429885250a5214e42a085350a9a14f42a285490aa215642ae85550ac215942b4856d0ae215f42ba85810af216442c285890b1a16642d285b90b2a16742d485a10b6216d42d685bd0b8217142e685c90baa17640585f407eb8793405a85e3fffa17442f285e90be217b430286090bba17d430686110c0218a42fc85fd0c2a189431686190c82187431086350c6218e431e86490c8a194432a864d0cb21994334866d0cba198433886790cfa1a0433a8687fffa1a3404486910d3a1a2434c86a10d4a1ab435a86950d521ac435e86d50d721b8436286cd0d821b7436886d90dd21b2437286f10dda1c1437a86f90e121bf438c87010e1a1c4439487210e2a1c7439687250e621d3439e87350e721d143a087550eba1d2405e5f487ed0792fffe87510ec21d92fa287590ed21db43b887750efa1e043bc87950f121e143cc879d0f221e343d087a50f5a1ea43d887b90f6a1f043e287bd0f921f343ea87d90fa21f743f087e90fca1fb43fe87f10ff2200440487f7fff97d34402880d102a204440c881d104220a44128831107220b441e8841109221344228851106a2154432885910ba2184434886d10f221d44388881111a221443e88a9113a222444888951162226445288b5117a228445c88c1115a232446888c5119a23540565f547ef0795fffe88dd11c2236447c88f111ca23a447688f511fa24044828909121a244448a891d123224844948931124a24b449a8945127224f44a6894112aa25644a4897112c225744a8896912f225944b68975130226144c4898ffffa25f44ca8991133226744d089a5135a26a44da89bd138a26c44e089b9139227644e889cd13ba27544f089e513da27d44fc89e913fa28145008a09141a27c450a8a19142228a45108a1d144a28c451a8a2d147228f45208a4914b229445268a4514aa29c40625f507ee079b3ff3fffd14d229845368a7514ca297453e8a8914f22a145408a8d15222a5454c8aa1153a2a945568aa915622ad455c8ac1158a2b2455e8ad9159a2b545688ae115ba2b945748aed15e22be457a8afd160a2c045848b0d1637fff45888b25162a2cb3ff48b1d16422ca45988b4d16722d0459a8b4516922cf45a88b5916ba2d545b08b6516f22dc45b68b7516d22df45c08b85171a2e445ce8b89172a2ea45cc8ba117622e945da8bb9175a2f145e08bd117aa2ef45e48bd9179a2f8405c5f587ec079745ee3f1917cffff45f68bf117f22fa45fa8c0917fa30146008c0d182a30846088c25185a30646148c1d186a30f46188c41187231246288c4518aa319462e8c6918b231d46368c4d18e2318463e8c851902323463c8c891927fff464a8c9c7e3a32646528cad196232d46508cb9198232a465e8ce1198a33246688cd9199a335467a8cdd19ca33a46788d0119da33f46828cf91a1a34246888d151a32349468e8d211a5234b46988d351a7235046a48d4d1a8a354469e8d551aba35640605f607ec879846b48d611acffff46b68d711afa35e46ba8d811b1a36246c88d851b2a36646ce8da11b5a36946d48db51b6236e46e08dcd1b7a37146e48dd11baa37846ee8dd91be237946fa8de91c0a37b46fc8dfd1c1238047068e13fffa385470c8e291c3a38847168e391c4a38c471e8e351c8239547228e491cba39347288e591cc239a473a8e6d1cca39c473e8e811cf23a147448e8d1d323a4474a8eb11d423ad47528e9d1d7a3aa47568ed51d8a3ae47648ec11dd23b647668edd1dc23b440665f647ed879a47728eed1dea3bc4781fffd1e223be47828f091e1a3bf478e8f211e4a3c5478c8f291e623cd479c8f4d1e5a3cf47a08f491e8a3d547ae8f511ed23dc47b68f591efa3d847b28f751ef23e347c88f851f023e247ca8fa51f37fff47d08f9d1f623ea47d68fb91f6a3ef47e88fc11f8a3f247ee8fe11f9a3f547f28fed1fe23f647f48ff51ff23ff4804900d202240748009005202a409480c9029204240b481e9031206a40e4820905520924114826905120b241b482e906120f241c40645f5c7ef879948349067fffa421483e908920ea423484a9091210242a484c909d2142429485a90b1215a42e486090c9219a436485e90c521a2435486e90e921ea438487890e521da43e487e9105220244348849111222a446488e91392247fff4892913d226244d48ac9151225244b48a49141228a45548b0915d22ca45a48a6917522e245b48be9179230a46248c0918d232246548ce9199235246b48d891a1236a46e48e091bd238a46948e691d123ba47648ea91c923c247c48f291e923da47e40685f6c7f0079c48fe91f52402481fffe920924324854908921d241a48b491492312442489491e9249246a4904922925124724964926925d24aa4994936927524c249a493c927d24e24a54942928d25024a449449299253a4aa495092a7fffa4ae495892b5257a4ab496092c9259a4b1496a92d125ba4b6497292e125da4ba497e92f525f24c0498292f126124c349889315263a4c8498c9339264a4ca49a0932d26624cd49a6933d26b24d849a2934926a24d949aa935d26da4dc49b4937d26ea4e1406c5f687f0879d1fbbfffd271a4de49c09391272a4e249d2939d275a4ea49cc93b527724e849d893c5277a4f449e493cd27824f649f293d527c24fa49ee93f527f24fb49f893fd28025014a089415281a5024a0e942928425064a12942ffffa50d1fc89439286250f4a249441288a5134a28945928da5174a32945528e251f4a34946128f251d4a409489290a5264a46949129425274a589495297a5294a5494b9295a5304a5a94d5298a5334a6494dd29a25364a7294e12a0253a4a7694f929e254140705f707f1879e4a7bfffd29f87a24a84950d2a325444a8a951d2a425494a9695352a7254c4aa295292a7a5504aa4954d2ad25544aae95552ab25584aba95652af255b4ac095712afa5614aca95892b1a5644acc95a52b4256a4ace95b03cfffff4ad695bd2b8a5734ada95c92bba5764adc95c12bda5754af295d12bea5814af495f12bf25784afe96092c025834b0c96112c2a5884b0e96312c4a58a4b1696352c8a58f4b1c96512cc25904b2c96492c9a5974b2a96652ce259b4b3e96692cf259d406a5f7c7f387a0fffe969501ba5a12fd896812d1a5a44b4c96892d4a5a74b5696a12d525ac4b5c96b52d9a5b04b5e96c52da25b54b6e96d92d925ba4b7096ed2dea5c04b7896f92dca5c14b7e97112e125c64b86971d2e2a5ca4b92972ffffa5cc2fcc972101d25cd4ba097392e7a5d24ba297512e9a5d54bac975d2eca5da4bb097712eea5de4bb6977d2f225e04bc497952f0a5e34bce97992f425eb4bd297a92f625ed4bde97c12f925f44be297e12f725f94be697d92faa5f74bf497f530025fb40725f847f287a51fcc97f3fff97dd4bfe980530125fe4c0c980d302a6044c0e9821305260b4c129835306260f4c1c9841309a6114c2a985130926164c34986130ba61d4c36986530fa6264c389879310a6244c44988d312a6204c4e98a5316262e1fd5fffcbf4262b4c5e98a1315262d4c6498c131c26314c6898cd31aa63d4c7498d931da63c4c7c990531ca6404c7e98dd32126434c8a991132326494c989921325a6474c9c9941326a6544ca4993d32526574cac994532aa6584cb89969329a65940765fa47f407a64cbffffd32da65e4cc0998932ea6614cc69991332a6684ccc99a5333a66a4cda99ad337266c4cde99c133a26714cee99d933926754cf499e133ca6734cf899f933ea67f4d009a1d33da6814d049a0d34226854d109a193467fff4d129a2d346a68a4d1e9a5134726904d229a4d34aa6974d309a6534d269b4d249a5934ea69c4d3c9a81350a6a54d4e9a99351269f4d469aa1354a6a44d549aad35726ac4d649abd358a6b04d689ab5359a6b54d6c9ae535ba6b84d7a9ae935e26bf407c5f9c7f107a1fffe9b0135f26c14d769b15361a6c24d929b1936226ca4d909b3136726cf4da09b2d366a6d14d8e9b51369a6d24db09b5d36b26d94db69b7136aa6da4dba9b8536fa6de4dc09b8937326e34dc89b9d37626e54dd29ba9376ffff4dd09bad378a6f04ddc9bbd37b26f24de89bed37aa6f34dee9be137f26f94df49bf137ea7014dfe9c0938027054e0c9c1d381a7044e129c21385270c4e169c39387a7104e1a9c45389a7124e2a9c5138b27174e349c6538da7184e389c7d38f272240785fa87f607a3fffe9c813920feb4e469c9538ea7214e509c99394a7274e549cb1397a72b4e5c9cc539827324e669cb539b27344e6a9ced39ba7384e729cf539d273c4e7c9cfd3a027414e849d113a327484e8e9d0d3a2a74a4e969d353a87fff1fda9d313a4a74e4e9e9d493a8a7534eac9d513aaa7574eb29d6d3ac275a4eb89d753af27614ed09d7d3b027624ece9d8d3b327644eca9dad3b4a76a4ed89dbd3b727724ee09db53ba27714ee69dd53bd27764eee9df13bc27794ef69df53bfa780407a5fac7f707a4fffe9df901fa7814f089e0d3c3a7824f0a9e193c527884f129e2d3c6278f4f1a9e393c927904f269e513c8a7954f2c9e613cda7974f349e653ce279d4f3c9e7d3d027a44f429e8d3d3a7a24f4c9e953d427a94f549ec13d5a0414f5bfffd3d627af4f6c9ee53d727b14f669ed53dd27b74f709ef13dda7be4f7a9f053e027bf4f849f0d3e227c54f8c9f1d3e427ca4f969f313e4a7ce4f9e9f353e927d04fa29f4d3eb27d54fb29f613ea27d74fb49f6d3ee27df4fc29f893f2a7dd40805fb87f807aa4fc89fa3fffa7e74fcc9fa53f527ec4fd69fc53f7a7ed4fdc9fc13f927f44ff09fdd3f9a7f64ff2a0013faa7fb4ffca0093fe27fa4ffe9ff540328015006a011402a8075014a021408a80b5018a035407280f5012a043fffa8125026a06140a2816502ea05540ca81a5036a07140fa820503ca08540ea8235048a09d4112826504aa0ad414a82c5050a0a9416a82e505ea0c54182833506ca0d54192834506ea10141d28425072a0e141ea844507ca10d420a8455090a11d426a84640865fbc7f487a7fffea12542517ed5096a131427285050a2a149429a854509ea15942c285550aea16542e285a50b6a175430286150bca17d431286350c8a1954ab286652a8a1b9438295850d0a55d4ad295b52aaa5794aca95c52baa5814afa962fffea584bf8296352cca5914b4296752d2a5a94b6296552d6a5b94b6a96f52e4a5c54b9a97452eea5c14baa97952eca5f14bc297b52faa6094bf297f5306a5e94c22980530ea6154c329885314a62d4c4a98d5318a63d4c82997531ca6454c9286b40845fc87f907a85328a64d4caffff532ca6614cca99a533ea66d4cea99e5346a6714d029a15348a6894d329a8534aa69d4d4a9ac5354a6b54d729b05370a6ad4d9a9b2536aa6c54dca9b4536ea6f54de29b65376a7014dd29be537ea7054e229c25386a71bfffa9c75394a7214e2a9cb5398a7354e729cf53a0a7514e9a9c953a4a7594ec29d153aaa7694eca9d753b6a7714ef29e353c0a77d4f0a9e253caa79d4f329e453dea7a14f629e953d4a7c14f5a9ee53e2a7d94fa29ed53e4a7d54f9a871408a5fcc7e50786fffea7ed4fba04a53f8a7e54fc29fd53fea7e95002a0153fca8095022a03540ca821502aa075412a8315072a0a541ea835508aa105424a859509aa14542aa85d50caa1a5436a87150f2a18543ea875510aa225440a88d0222a24fffea8955132a275452a8a15162a2a5456a8b5517aa32545ca8c1518aa355466a8dd51eaa34546ca8e951e2a3b547ca8fd5202a445470a90d5232a455482a9095242a475494a925525aa4e549aa931527aa5054a2a949529aa5554a8a95d52b286f408c5fd47f787ad50f2a963fffaa5954b8a97552d2a5e54c0a985531aa6254bea96d5332a6954c8a9a9535aa6d54d8a9955372a6854dea9c1538aa7354e8a9dd53aaa7654e4a9e153d2a7954f6a9f153f2a7f5500a9f5540aa825508aa15541ffff50e4aa255442a86550eaa31547aa8b5514aa495482a8e5522aa3554a2a965526aa7154d2a97553aaa6154caa9b553caa7d5502aa85544aa8d5522aa55542aaad5532ab0554eaab5554aaaa5558aac55572aaf5566aad155b2ab55564aae955c2874408e5f787f987abfffeaaf555f2ab755721ea555daabc557eab055612ac65580ab1d562aacb5590ab11564aacc5594ab355672ad155a6ab3d5682ad455a4ab5556baad955acab7956d2ad855b6ab7d5712adc55baab8d570aae055c8ab943d67fff55ccab9d5742ae955d4abad5772aec55deabb5579aaf055e8abdd57c2afa55e4abd557caaf655f6abf157eaaff5602abf95812b065600ac11581ab05560eac255852b0b5610ac31586ab0e5620ac3d589ab155622ac4958a2b165630ac6558d2873409a5fc47f887affffeac6d58bab1c563aac795902b21564aac89591ab24564cac9d595ab285658aca9594ab2d565cacbd5982b325662acd159aab33566eace159cab365678ace959dab3e5682ad0159eab425686ad1d59fab445694ad1bfffab4b568aad215a4ab4e5698ad3d5a92b5056a2ad4d5aa2b5556aead595ac2b5956b6ad695af2b5c56baad7d5b0ab6256c6ad815b2ab6956d0adad5b32b6456deada95b3ab7056d8adb55b8ab7256e6adb95bb2b7c56eaaddd5bc2b7956e8ade95bea87740b25fd080007bbfffe5fd902c2b7e40b4adfd5c02b815704ae115c4ab87570cae0d5c62b855716ae415c72b8d5714ae215c8ab8f5726ae495ca2b95572cae655ceab9b5734ae715cc2ba2572eae795d02ba15746ae7d5d22ba6574aae9cbfbffff5756812d0242baa5750aeb15daabad575eaeb95d92bb05766aec55dbabb65768aee15ddabba5772aef15deabc0578eaef95e0abbf5784af115e1abc9578aaf295e42bd05796af315e6abce579eaf195eb2bd557a2af515ec2bd957a6af495eea87640b65fe07ff07ae50f1fffd43eabdb57b4af715efabe257c0af855ef2be757c6af915f2abe657d8afa15f4abef57d6afa95f6abee57e4afd55f82bf157e6afd15fb2bf757f0afe55fdabfc57f4aff95feabff5806b001600ac025808b01d43affff50f6b0196062c085812b029608ac0e5816b035607ac135824b04160bac14582ab05960c2c195834b06d60eac1e5842b08960e2c1f5846b091612ac205858b099613ac285852b0a9616ac2f5856b0c9618ac2e5868b0c161aac37586cb0e161d288140925fe47fa87b10f7dfffc800ac39587ab0ed61f2c3f5882b0f1621ac405890b111623ac455884b1296232c4b589cb1256262c53589ab13d628ac5258a8b15d62aac5858acb16562d2c5e58a0b16d62e2c5f58c0b175631ac6258ccb197fff8ff60f78b191633ac6858d2b1a9635ac7358d8b1b9636ac7058deb1c56392c7458eab1dd63c2c7658f2b1f163d2c7b58fcb1fd6412c8558fab2056402c845906b2256432c8b590eb229646ac885918b241648ac92591cb24d64a2c95592cb26164ca87c40b85fec7ff87ba0f7ffffd02eac9c593cb25d64d2ca45940b2756512c9f5936b285652aca75946b299654aca85956b2b56552cac5962b2b9657acb05964b2cd65aacb85968b2d965dacb9596eb2f165d2cbe597eb3056602cc25988b3143e32cc3fffe81816632cc85992b32d6662ccf599cb31d66aaccd5994b341669acd659a2b34966a2cd959aeb36d66c2cda59b8b37966eace059c2b37d6712ce459cab38d6772ce659d2b39d6742cec59deb3a9678aced59e6b3c967bacf059e8b3d967aa87e40c25ff880207c1fffeb3e167cacfb59f4b3f167ead0259fcb4056822cff5a00b41d682ad035a10b419684ad0a5a16b4316872d125a1eb4556882d115a1ab459689ad145a2eb46d68d2d1c5a3cb47568c2d225a3eb48d6922d275a4cb481692ad215a56b4a3fffad295a54b4b9696ad2f5a58b4c56992d335a68b4c169c2d355a72b4d969bad3a5a7cb4f169dad3d5a86b4fd6a02d415a84b5156a32d485a94b5256a62d445a96b5396a82d4d5aa2b53d6a9ad545aaeb5496aaad585ab2b5596ada87a40985ff07e48785409cb577fffad5a5abeb5796b02d615ab8b5916b12d685ac6b5b56b32d655ad2b5a96b3ad715ad6b5b96b7ad6c5af0b5cd6b82d765ae8b5c96bbad795af8b5f96bdad7d5af4b5fd6c02d815b0ab60d6c12d865b0eb627fffad885b14b611028ad8b5b18b6496c6ad8e5b20b63d6caad935b28b6456cb2d985b34b65d6ccad9d5b3cb66d6ce2d9f5b40b6a16d0ada45b4eb6956d5ada65b44b6a56d62dad5b54b6bd6d72db25b62b6cd6db2db05b6ab6e16dbadb95b80b6e96da287f40ca600080107bdfffeb6f0bfd205e5b7cb6ed6dfadc15b84b70d6e3adc65b7ab7116e2adc85b98b7256e5adca5ba0b7356e72dcf5ba4b7516eb2dd55baeb74d6ecadd85bb4b7716f22de05bbab7956edadde5bbeb7896f32de15bc6b79d02fffff5bd4600d6f42de95bd6b7b56f82dee5bdeb7b16f92df15be6b7d16fb2df55bf0b7dd6fd2dfd5bf2b7ed6ff2dfc5c00b8057012e035c0cb8157042e095c08b81d707ae0a5c16b835708ae0c5c20b8497072e135c2eb85170aae165c30b87570ca88040cc5ff480187c35c35fffd70fae1c5c3cb88170dae215c46b8957132e275c44b8a1715ae295c48b8a97162e2e5c5eb8c1718ae345c6ab8c971b2e335c74b8dd71e2e3d5c72b8ed7202e385c7cb8fd7212e435c88b915723ae415c92b92ffffae485c8cb9297272e4c5c9ab93d7282e515ca4b94d72a2e555cacb96972bae585cbeb97172cae635cbcb99172eae605ccab999733ae685cc2b989737ae6a5cd6b9c5734ae6c5cdab9d97372e705ce4b9cd73aae775cf6b9e573d2e7d5ce8b9e173e288340c8600880307ca40c4b9f97407fff5cfeba0d740ae855d10ba197422e825d18ba1d7452e8e5d1aba2d7492e975d1eba457482e945d2aba59749ae985d32ba7174dae9d5d40ba9574d2ea25d3cba7d750aea35d4cbaa17522ea75d52baabfffaeac5d5abab9758aeab3ff0bac1757aeb65d74bae57592ebc5d6abacd75a2ebb5d7cbae17612ebd5d7ebb19761aec55d80bb1d764aec15d88bb217652ecb5d98bb357672ed05d9ebb51769aed25da2bb5976aaed75db0bb6976e2ed95dbabb7976da88540c65ffc80487c05108bb87fffaedf5dc4bb917742ee65dd2bb81775aee35dcebbb97752eec5de2bbcd776aef05ddebbc977a2ef65deabbe577d2ef75dfabbed77c2efe5e04bbf177faf005e06bc11783af015e12bc29786af055e0cbc21785ffff5104bc397882f165e18bc457892f0f5e32bc5178baf155e34bc7178c2f1b5e3cbc7d7902f1d5e46bc857912f265e50bca57922f2a5e4ebc957972f2b5e58bcb57982f2f5e62bcd17992f335e6cbce579aaf385e74bced79baf3c5e7abcfd7a2288740d2601080287c4fffebd08c00af3e5e80bd0d7a2af485e92bd197a5af475e98bd297a72f515e9ebd517a82f525e9abd4d7ab2f555eb0bd6d7ad2f595eaebd717aeaf625ebcbd857afaf635ec0bd917b2af695ecebd997b5af685edcbda97b81805fffebdb57b8af6c5ee6bdd17b92f775eeabdd97bc2f795ef6bdf17bd2f7e5efabe157bfaf835f00be057c32f845f10be257c3af825f18be297c5af8d5f1ebe397c82f935f2abe617c8af945f24be697cb2f995f38be7d7cdaf9e5f2ebe817d0a88640ce602480407cbfffebe897d22fa55f46be997d52fa75f52beb17d42fab5f5cbeb57d8afb05f5ebec97daafb35f68bed97dbafb95f70bef57ddafbc5f74bef97dfafc05f82bf0d7e22fc65f84bf1d7e2afca5f98bf217e4afcd5f9cbf497e7afd15faebf417e9afd4fffebf597edafd95faabf617ee2fda5fbcbf757efafe65fc4bf857f3afe05fc6bf917f2afe85fd2bfa97f5afec5fdabfb97f8aff05fe4bfcd7f7aff45ff0bfd57fd2ff75ff6bff57ff30016004c0017ffb0035ff8c011802a83c3fec5ed07b9872f40d0c019803b00a6019fffd804b00e6016c045807b0106010c035809b0126028c05980ab01a602ec06180eb0196036c079814301c6042c0a9814b02c605ac0ad81ab02f6062c0c181930336068c0b981b30376074c0e7fffb03b607081a981eb03f6078c101820b042607cc10d82230486330c6758ccb1a36336c6698ce319e6342c67d8d031a76344c6958d231a66350c6a58d5b1af6354c6b58d631ae6360c6c98d9b1b46362c6dd8db31b56372c6e18ddb1bc6380c6f5823288940d6601c80387c96375fffd013b047637cc6fd8e0b1c2638ac70d8e331ce6390c7298e231c9638ec72d8e631cf639ac7458e931d463aec7558e831d363acc7698eeb1d863b6c7658ee31de63c0c77d8f0b1e263c6c7918f2b1e763d8c799822b1e8fffec7a98f6a02863e2c7a58f731ef63e6c7ad8f831f463eac7d98fd31f263eec7e58fc31fb63f8c80d8feb20063fcc7fd900b2026408c819902b2076412c821905320d641cc82d907b20c6420c84d908b2156428c84990b3218642ec871824a88840d8605080607c26098c86590f321a643ac86d90fffff6446c88191232256442c88991332276450c8a5915322b6458c8b591732326462c8c1917b233646ac8d191b323c6472c8ed91bb23a647ac8e191fb240647cc9119213241648cc91ffffb04a6490c92d921b2456494c945929b2496498c935927324f64a4c955928325464aec97192b325864bac96592d325b64bec979930326164c8c99d931b26264d2c995934326664d4c9ad936327064dac9c9937b26e64e2c9d993bb27864e6c9e9825a88b40da606880507c840dc402d93cffff609cc9d193ab27c64f6c9f5940b27e64feca09942b2806508ca199443283650eca25945b28d6518ca39947b28a6520ca4d948b2926528ca5994bb2956534ca6194cb2a06538ca7d94eb29b6548ca948097fff60a081c594f32a1654cca8d953b2a86544caa5955b2ac6554cabd956b2b1655ccac995a32b0656acad995bb2b36570cae995cb2bb657ccaf595e32c1657ecb0196132c56586cb25963b2c86588cb1996532cb659ecb3196832d2659acb45826a89c40de605880807c5fffecb38806b2d365aacb5196b32d765b2cb6196d32dc65b6cb7d96f32dd65c0cb8597132e665cecba997632e565d0cb91971b2eb65d2cbb5978b2f065dccbc997a32ef65eecbcd97c32f565eccbfd97db2f965f4cbf3fffb300201ccbf5980b2fe6604cc0d9823305660ccc25984330a660ecc3d985b30e6620cc31988b312661acc4d98d3314662acc5998bb318663ccc7198db31f6632cc75990b3206644cc8d992b326665acca599233286654ccb1993b32b665cccc582b289e40e4606480987cefffea235998207460a2a27d82c332f6666ccc999db3356670ccd199e3336666ecce599f333d667ecce99a033416686cd099a333456690cd119a3b34a6696cd319a4b34d66a0cd3d9a9b351669ccd499ab335766a8cd63fffa070609ea28982bb35566b4cd653f1b35e66c0cd6d9ae336366bacd899b0b35f66c8cd999b5336566dacda59b4336766d6cdb19b7337066e2cdd19b9b37566f6cdbd9b9337666eecde59bd337d6700cde19bfb38266fccdf19c23381670cce1582ca8a040ea605480a87d2670ece23fffb05a6706ce2982db3896720ce2d9c6338d671ece399c8b3936724ce519cab3976732ce599cc339a6736ce759d0b39c673ece899d0339e674cce8d9d2b3a76750ce919d4b3ab675aceb19d533b0675ccebffffb05e6764c1759d8b3b46766ced59dc33b66778cee59dbb3ba6776cefd9deb3be6780cf0d9e0b3c26788cf159e533c6678ecf2d9e4b3cc67a0cf359e733c867a8cf3d9e933d667a2cf4d9eab3d767b2cf619ed33dd67b6cf719efb3e267c0cf7982e28a340ee605c80787cd3030821ffffb05f67c8cf859f2b3e367cccf9d9f433e967d4cfad9f633ee67dacfbd9f8b3f067e6cfc99fa33f567f2cfdd9fb33f867f6cff59ffb3fc67f4d0099ff3400680ad005a023403680cd021a0634076812d037fffa07660c4d028c04340f6816d049a0734116828d041a09b417682ad059a0c34196834d075a0e34216836d079a0fb4226840d091a13342c6852d095a11b4276854d0a1a15b42d685cd0bda19b4306862d0c9a1a3436686ad0dda1e34386876d0f5831a8a5410c607080b07d7fffe8221a1cb43a60c8d0fda20343e6884d10da20b446688ad111a24b4476890d135a25344f689cd149a28344b6898d145a2a345668a6d15da2ab45a68b6d165a2c345c68bed179a2eb46068c4d185a33b46368cad1a3fffb46a4112c185a32346668d2d1ada36346d68ded1d9a37347068ead1c5a3bb47868f2d1c9a39b47468f6d1f5a3d347c68fed1f9a40b4846900d215a41b4866914d209a43b4896910d22da46348e691ad23da483491692ad259a49b4926930d25d830289d4114606c80887c75148d265a4a7fff6934c199a4db49c693ed279a4eb4a06942d295a5234a36944d2a1a5334a9694ed2a9a57b4b06958d2b9a55b4b16964d2b5a5ab4b6696ed2d1a59b4b96978d2f5a5c34be6976d301a5d34c46982d2fffffb4c260cad30d44534c6698ed325a62b4ca6990d339a65b4cc699ed335a6834d169a4d359a6a34d569aed34da6c34da69b2d36da6e34e369bad379a7034df69c2d399a7134e469d0d3a5a72b4e769d4d3ada7734ed69ded3b1a7934f469e6d3c583428a64118608080d07ccfffec19da7834f669ead3dda7c34fa69f2d3f1a7f34fd69f6d3fda81b5016a04d401a8235086a0ad41da8535066a18d42da86b50e6a12d441a87b5126a26d451a8c35156a22d465a8b35176a36d469a8eb5226a38d479834b51f6a46d483fffb5216a48d499a93b5256a52d4a1a95352e6a60d4c9a96352f6a5ad4ada98b5336a6ad4d9a9bb5346a76d4e1a9cb53a6a78d4f9a9fb53d6a80d505aa235456a8ed50daa135466a92d52daa4354a6a98d539aa6b5506a9ed5518352892409e60187e40784fffe8235433b0540fa0a29daa8b5536aa4d55daaab5566ab2d561aae355b6abad585aad355e6abed589ab2b5606ac6d59dab4b5706accd5a9ab235686ad6d5b5ab8b56c6adcd5bdaba35726aead5cdabb35796af6d5dffffa08b0f9ea2a5abe28a16af0c1b1abd357d6b00d605abf35826b06d611abfb5856b12d619ac3b58b6b10d629aca358c6b1cd635ac8b5906b1ed655ac935936b2cd65dacc35996b34d675acdb59f6b38d689ad1b5a06b42d691acf35a56b50d6a9836a8ac411c607480b87d36b4cd69cc1135a96b60d6b7fffb5af6b56d6b1ad8b5b36b5cd6d1ad935b86b6ad6d9adbb5ba6b78d6e5addb5be6b80d6fdadeb5c26b86d705ae235c66b90d715ae4b5cc6b8ed72dae535cd6b9cd741ae8b5cf6ba4d753fff981e6baad74daeb35d96bb4d75daedb5d86bb8d781aefb5dd6bcad779af0b5e26bc8d799af3b5e36bd2d7a9af435eb6bdcd7b1af9b5ef6be0d7b5afa35f16be4d7d9afab5f86bf4d7ddafdb5f96bfad7fdaff36006bf8d809b00b6036c0cd811835a8aa411e608480c87e85119fffdb0428a86c14d81db04a8ad515cd82db02b60c6c1ad839b0836136c2cd845b07b6126c28d855b0c36176c34d871b0db61d6c3ed879b10b6196c40d88db13b6246c4cd889b14362a6c52d895b15b62c6c5ad8bbfffa8ab5160d8bd447b6306c64d8c5b1b27b46c68d8ddb1c36336c72d8edb1ab63e6c7ed8e9b1eb63c6c80d909b22b6466c82d90db22364b6c92d91db24364a6c98d935b28364f6c9cd945b2936536cacd951b2cb6576caad969b2c365b6cbed975837a8af4120607c80c07d43046d97983736606cb9fffdb30b6636cc8d999b32b6626cd4d99db3436696cd6d9b1b37366d6ce6d9c1b38b6726ce8d9e1b37b6766cead9ddb3cb67a6cf8d9fdb3db67d6d00da0db3f36846d02da19b44b6826d0eda23fffb68b3048da15b47b68c60e0da29b47368d6d20da55b4b36916d32da4db49369b6d2eda61b4a369a6d38da7db4eb69e6d40da8db50b6a26d4ada91b5336a96d4edaa9b55b6a86d58dab5b5736af6d60dad5b58b6b26d68dacdb5d36b76d6cdae1838a8b24122609480a07d85167fffd83936b96d78daf9b5db6bd6d7edb05b6136c36d80db11b62b6c66d8edb21b64b6cb6d94db31b66b6cf6da4db45b6736d46daedb41b69b6d56db0db71b6cb6da6dacdb6db6f36dd6dc0db7db70b6e46dc4db97fffb0746dcca2e1b7436e36dcedba5b7636ea6ddcdbc1b77b6ed6dd6dbc9b7a36f56de2dbcdb7b36f86df2dbddb7d36fc6dfadbedb80b6fe6e10dc01b7fb7026e08dc0db82b7066e0edc2db8537096e18dc3db86b70e6e26dc51b88b7166e20dc4983aa8b14126609880d87d16e2adc61b8bffff60f0dc65b8d371b6e38dc75b90371e6e48dc7db9137216e4adc8db93b7296e4cdcb1b95372e6e50dcadb98b72f6e60dcb5b9bb7326e6adccdb9a373a6e70dcd9b9e373b6e7adcf9ba0b7396e7edd01ba130766e8cdd0ffffb74a6e8edd15ba6b7446e9cdd21ba837496e96dd31ba8b7526e9edd51bab37576ea6dd55bacb7586eb4dd6dbaeb75e6eb8dd81bafb7666ec6ddadbb0b7626ed0dd9dbb237656ed2dda9bb6b76e6ed8ddbdbb837756ee2ddd983ba88e40a460287e6078860f6ddc9bba7fff6ef8ddddbb9b7786ef2ddedbbd377d6efcde01bc0b77f6f08de0dbc2b7876f04de2dbc3378c6f14de21bc8b7896f20de39bc6b7946f24de3dbc9b7956f2cde5dbcc37996f34de71bcdb7a06f3cde95bceb0736f42de89bcfffff6f46de91bd337a76f50dea9bd637ad6f52deadbd837b26f5cdecdbd8b7b46f5ededdbdcb7ba6f78ded9bddb7b56f7cdef5bdc37c66f96defdbe037c16f84df15be237c36f9edf21be4b7c76f9adf41be637ce6f94df5d83ca86a404c5f887cf075afffe60a145ab7d16fa4df4dbeab7d66fa8df61bed37db6fb2df79bee37dd6fbedf81bf137e16fcadf8dbf3b7e66fc8dfa5bf437ef6fd4dfadbf637ed6fe4dfb9bf8b7f06fe6dfddbfd37f46feadfd9bfc37f96ffadff8c13ffff5168dff1bfdb8017004dffdc01b8007008e025c03b805700ce021c06380a7016e055c07b80e7020e049c06b8117026e061c0b3814702ee069c0cb81c7036e075c0f38207042e07dc11b8247044e095c13382a704ee0a5c14382c7056e0b583d28b6412460a480e07d5fffe8251466307d5174e0b9c1a3832705ee0c1c18b833706ae0e1c1b38377072e0f1c1db83d707ce0fdc2138437080e119c23b8417088e121c25384b7098e115c27b84970a2e135c27385070aae161c29385370b4e153fffa095516ea2e5c2b307c70aee171c2cb85b70c6e175c2fb85e70c0e189c30b86d70dce191c36386670e2e1bdc38387270e6e1d1c3b387570eee1e5c3e387a70f0e1f5c40387b70fce215c40b87f710ee209c44b8847106e219c45b88a711ae23984328ca412c60ac80e87ebfffee2318423888711ee241c4938957122e24dc4a389760fce261c4db89a713ce275c4e389f7142e281c5138a47146e295c5438a6714ee2adc5938aa715ce2b1cef38b3715ae2a5cee38af7160e775cf1b9df73c0e785842ffff7162e2d1cf139e86102e79dcf339e473d2e7adcf539e573d8e7b5cf739f173eae7bdcf939f073e8e7d9cfdb9f373f2e7ddcfc39fa73fce7f5cfe39ff7400e809d00ba04740ce80dd03ba057410e82dd06ba0c7414e839d07ba127422e2d984628ce413460b081607ea5196e841d0aba133055fffd04bba14742ce85dd0c3a1a743ae871d0dba22743ee865d12ba21743ce88dd103a24744ce89dd153a2c7450e8add16ba29745ce8c9d17ba307466e8d9d1a3a317478e8d5d1cba3a7476e8e3fffba3e308681e1d1ea8cd7480e905d1fba437484e915d233a477490e92dd223a4a749ae925d263a4f749ce941d293a5174a8e94dd2aba5674aee961d2e3a5974b4e96dd2eba6174bce989d2fba6074c6e999d343a6474d2e99dd353a6c74d6e2e1843a8d0413260b481707eefffee9bdc5aba6e7172c229d36ba7174e0e2e9d39ba7474f0e9c9d3aba7774ece9e5d3d3a7e74f8e9f5d403a7b7504ea0dd3fba84750aea05d43ba88750cea25d453a8b751aea39d47ba917518ea49d4aba907528ea5bfffb8bc752ee2dd845b8bd7532ea71d4c3a9a7540ea75d4dba9e7546ea85d4fbaa57548eaa1d53baaa755aea99d513aab7552eab1d57baae7562eac1d593ab37568ead5d5c3ab6756eeb01d5cbaba7576eaf1d5ebac8757ceafdd61baca7584e2ed84428cf4136611081687ec40e7fffd45e308f7588eb25d65b8bf758ae325d663ac6758eeb35d69bacf75a4eb39d6a3ad075a2eb5dd6abad975aceb75d6d3adb75b8eb61d6f3ae175c0eb7dd713ae975caeb8dd73bae675d4eb91d75baec75d0ebd5468b090fffe81e9c603aee7184ebb5d78baf075e4ebcdd7b3af775e8ebe5d7e3afa75f0ebedd7fbafd7600ec05d7f3b027606ec11d83bb0a7616ec35d82bb08760cec25d863b0e7620ec3dd88bb127626ec59d8bbb147630ec55d8d3b197636e305844a8d5413e611480f07da717cec8104e3b1e6123fffdd8e3b227646ec7dd90bb24764eec95d943b267654eca5d973b2b7658ecb5d983b2f7662ecc9d9a3b387672ecd9d9bbb3a7666ecedd9ebb3e7678ed01d9abb3f7686ed05da2bb48768ced0bfffb08e768881f9c62bb477694ed25da73b507698ed45daa3b4f76a4ed4ddaabb56769aed5ddac3b5d76b2ed69dae3b5b76bced81dafbb6276c2ed8ddb3bb6476d0ed95db53b6976d8ed99db5bb6e76e2edbddb83b7476e4edd5dbb3b6d76f0e321846a8d34130610881887edfffeedf984930936128eddddbd3b7b76f8edf5db9bb7f7702ee01dc13b867708ee1ddc4bb837714ee2ddc2bb8f7710ee31dc6bb8e7726ee41dc93b917728ee5ddcb3b957732ee61dcd3b9b7738ee75dcf3ba0773eee87fffb0957744ee9984c3ba46100eea1dd2bbab7746eea9dd4bbad775eeec1dd73bb27766eeb1dda3bba7762eed5ddbbbb87772eed9ddf3bbb7778ef05ddfbbc2777aef11de03bc3778cef15de43bc77792ef29de63bcb779aef41de7bbce77a2e31984ba8d4413a611c81907e9fffee33984cbbd751aee329c65bbd377a4ef51deb3bd877b2ef69def3bdd77b6ef7ddf03be177b8ef89df1bbe677caef91df3bbe877d2efaddf53bed77deefc5df63bf577eeefc1df73bf277e8efcddfb3bf877f2efed4697fff7198e33dc66b09b77f4eff1dff3bfd7800f009e00bc04780eeffde02bc067810f025e07bc0c7814f02de073c0d7820f045e0abc137824f051e0c3c1a782ef059e0dbc19783cf07de11bc1c7842f089e0ebc24784af081e133c287852e34184b28d6413c602c81787f071a4e351c6bffff71aae345c6b3c2b71b0f0a9e163c27785af0b9e17bc307864f0cde1abc3b786cf0dde1a3c38787ef0e5e1ebc3a7880f0f9e1e3c427882f111e21bc45788cf121e253c47789cf12de24bc4c789af149c6dffff71b8e375c6d3c547188e259c32bc5178a6f141e27bc5678aaf15de2cbc5878b4f179e2dbc5c78c2f175e323c6078c4f199e33bc6578c6f1a1e353c6978d6f1b5e37bc6c78e8f1b9e39bc7178e0f1d9e3abc7778f2f1c9e3c3c7a78f6e34d84d28d84140612481807f26139fffdc6cbc7d78fca2f5e3e3c8178fef20de423c80790af225e43bc867904f22de453c8c7920f221e47bc91791cf249e4b3c937932f26de4a3c97792af271e4c3c9d793cf269e4fbca17940f289e51bca4794af2a546e38df613ffffde533ca7795cf2a1e553caf7958f2ade56bcb07966f2c9e58bcb4796af2e1e5b3cb77974f2e5e5e3cbe797af311e62bcc0797ef319e60bcc27986f31de643cc97994f32de66bcce7998f33de68bcd079a4f34de6a3cd579ace38d84f28be40f260b87fb87b3fffe828984ebcda71c2f35de6c3cd979b8f36de6ebcde79c2f381e71bce479bef3a1e733ce579c4f39de78bcea79d8f3ade773ced79e0f3bde79bcf279e8f3e1e7abcfb79eef3e5e7e3cfd79fef3d9e813cfa7a02f4118507fff4142f40de8038de79fcf419e83bd057a10f429e84bd0d7a1cf42de87bd107a24f431e88bd137a2af451e8c3d167a34f465e8dbd1e7a3ef485e913d1c7a4cf475e903d237a48f4ade93bd257a52f4a1e963d2d7a5cf4a9e97bd307a62e389850a8db414660bc81987effffee381c7230a371ccf4cde9a3d357a6cf4dde993d387a72f4e9e9dbd3c7a7cf4f5e9fbd407a84f505ea1bd477a88f519ea63d4b7a9ef525ea53d4d7a90f541eaabd4e7aa6f559ea8bd587aa4f55deaa3d597ab6f56bfffbd5d614ef579c73b8e57abef571c33bd607ac2f591eb3bd667ac6f5a1eb2bd627ad2f5a9eb63d6b7adaf5c1eb73d717adef5c9eba3d757aecf5e1ebdbd777af8f5e5ebd3d7e7afaf5fdec03d847b04f60dec33d817b0af621ec3bd8a7b12e3a985328da414e611881b07f3fffe81edc7730b471d6f631ec7bd8d7b1cf62dec93d917b26f641ecb3d977b32f651ecc3d957b34f675ecfbd9b7b46f671ecf3da27b40f691ed2bda77b4cf6a1ed5bdac7b5af6a5ed93db17b5cf6bded83daa7b66f6d105ab8e86149fffdedab8ec7b6cf6ddedd3db97b7af6ededfbdbc7b70f6f9ee1bdc17b80f711ee13dc57b92f719ee43dcb7b8ef735ee53dcc7ba0f739ee93dd37baaf751ee8bdd77bacf761eecbdda7bb8f76deef3ddf7bbaf781ef0bde27bc8e3bd859a8bb40f860c87fa07b0616bfffdc7bbde37bcaf799ef3bde87bd8f7a5ef5bdea7bdaf7b9ef93df17be6f7bdef83df57becf7d1efc3df97bfef7ddefd3dfb7bf8f801f013dfe7c02f80df023e057c0cf81df05be087c1af825f053e0c7c1cf84bfffb8e96150f845f083e1b7c26f865f07be147c2cf85df0abe1c7c30f869f0ebe1e7c3ef89df103e217c46f891f12be287c44f8a5f153e267c58f8b5f173e307c5ef8c5f19be347c6cf8ddf193e397c76f8f1f1abe387c74f8fdf1ebe447c7ce3d985ba8d94148612881a87f1616cc289c7cffff7c84f905c63b8f07c8cf90df203e477c8af931f24be487c9cf929f26be4f7c96f945f2abe527ca8f95df283e567cb0f969f2ebe5b7cb8f979f29be607cbef985f313e637cc8f995f333e6a7ccef9ad8597fff71f4e3e185c3e6871f6f9b9f34be6d7ce0f9b1f39be747ce2f9bdf393e757cecf9ddf3c3e7a7cf6f9e5f3e3e7e7cfafa01f3fbe817d04fa19f443e857d06fa29f423e897d16fa39f463e967d1afa45f493e907d1efa51f4abe937d34e3f185ea8dd4168612081c87f4414dfffdc7ebe987d2efa65c8038ff7d36fa75f4e3ea07d3cfa85f513e9f7d46fa91f53bea57d50fa99f54beaa7d5afab1f573eb27d56facdf57beb17d60fad1f5b3eb77d70faedf5cbeba7d78faf9f5fbec27d7afb1bfffb90171fce40d0283ec37d80fb05f62bec47d8efb21f65beca7d98fb35f64bed07da2fb39f67bed27da8fb4df6b3ed57db0fb69f6bbed97db6fb71f6ebede7dbefb89f70bee07dc8fba1f733ee97dcafb9df75beec7ddefbc1f753eed7ddce40985ca8e041c8613482e08187de5fffdf78bef46178fbd5f7bbef87de6fbd9f7d3efc7df6fbe5f813efe7dfefbf5f803f037e08fc15f80bf067e0efc21f84bf0a7e16fc3df863f127e2cfc35f873f157e26fc51f883f197e2efc69f8c3f1c7e36fc7bfffbf1d617efc89f8fbf217e40fc95f923f267e46fca9f94bf277e50fcb1f95bf2e7e5efcc5f99bf327e6cfcb5f983f357e6efce5f9a3f3c7e70fcf5fa03f3b7e7cfd11f9d3f437e84fd15fa0bf467e92fd1dfa5bf4a7e98fd41fa43f517e9ee41185f28df4172613082d0816fffec301c833f4d7e9cfd49faa39057ea6e495faabf5d7eb0fd59fabbf5a7eb6fd65fb03f637ec2fd71faf3f5f7ec4fd95fb23f667ed2fd9dfb5bf687ed8fda9fb73f707edefdc5fb9bf757ee8fdc9fbbbf797eecfde9c83b0ba7211fffdc84bf787ef6fdf1fbebf7f7f00fdf9fc13f817f0afe11fc33f837f10fe29fc3bf8b7f1efe25fc73f8d7f20fe45fc93f937f28fe31fccbf957f2cfe71fcd3f987f3afe79fcbbfa17f44fe91fd03f9f7f4cfea5fd2bfa37f50e43185da8bf40fe60c07fc07b4fffec305fd507b27132a311862bfa77f58feb5fd7b90b7f5cfec1fd5bfb17f64fecdfda3fb57f70fed9fdbbfb97f74feedfdfbfbd7f7cfef1fe0bfc07f8aff0dfe13fc47f90ff1dfe33fca7f98ff2dfe6bfd27f9cff3d46f30c2618ffffdc853fd17fa6e49c369bfd07faaff51feb3fd77fb0ff65fed3fdb7fbaff71fefbfde7fc0ff89ff23fe77fcaff99ff0bfe97fd0ffa9ff1bfeb7fdcffb1ff6bfef7fe2ffd1ffd3ff27ff2ffc1ffc3ff67ff6fff1ffabffd7ffce439861a8c040fa60cc7fe07b8fffefffd470b9128003001200040068007000a003c008721b0026005400b80190042008c00f801b003a002c0138029004a00ac016802f006a00cc0188037007200fc01d8043009e00f4020804900a6014402d804d00abfffa8f8721ee492015c02c805f00ba0194030806900c6019c035806d00de0204039807500e201ec03c807f00ee0214041807d010e0224045808d011e024c04a809f012202a404e8097016a026404d80ab015e02cc05c80ad016e02c405d80c0e44187028f9416c613c82d8817fffe1f5a011184e80bd008e110a0a5844701861134222844b08821124228845708a61154227845908b61174231845f08ca119c235846908da11bc230847308e211d423b847b090211f42418487091211fc23c8491090bfffa0b70fb3093a129424b80bf018a127972c84a1094e128c25684a9095612c425784b3096a12e425b84bd0976131426184bf0982131c26784c9099a135c26584d309a2135426d84d909ba137c27084ed09fa138c27284ff0a0613e427980c6e4a5870a8fc41ce628c82f881b603ec08a032ffff70d29f7a032427d85070a02141386a85090a16143428785110a2a144c28b85190a3a146c292851f0a521484293852d0a4614cc295852f0a6214d429d85370a7214f429f85550a82155c2a4854f0ab147130e461c4e499c88c2ad80cd0abbfffc069855f0ac2159c2b185650ad215bc2b8856d0af215ac2bb85730af615f42ba85810b0a15fc2c185870b1216442c5858d0b2a165c2c785930b32166c2ce85a50b6616e42d885ab0b7616d42db80d8e1a1811a7e03f385d6078a06d07250c397fffc2de85bf01ae17042e185c501a2171c06785c90b96173c2e985cd0baa17642e885db0bbe175c2f085dd0bc617942f585e90bda17bc2f385f90be218342fb86130be617d430386010c1e185c30886150c33fffc06a618901b6037392e861b0c3e188430e86230c4a189c314862b0c5a18bc31b86390c6218cc31d863d0c6a18fc32186450c921904323864b0c9a194c32786510caa197433186690cde19ac33886730cee19d4336867d0cf61a0434180e8e4a987328e941cc614082f081afffee3d2037c343867901c21a2c342867f01c61a24349868d0d221a3c34a869d0d3e1a5c34d86a50d421a6435386af0d5a1a8c35486ab0d621afc35c86cf0d8a1b2436586c70d9a1b4436c86d30dae1b7436d86e10daa039c072ffff01d61b9b8ed86e90dbe1b8c37586e50dda1bbc37a86f10dee1bcc37c86fb0dfe1c0438487030e0a1bf4383870b0e421c6c38687230e4e1cac39687250e521cbc38a87310e6e1ccc39a87390e761cfc3a0873d0e8a1d0c3a380ece4ad871a8e54150614881007dbfffee4be03dc077874d01e204143a7874b0e921d543ab87530ea21d8c3ac87610eb61d9c3ae875f0eca1df43bb87710efe1e0c3b487810f0a1e1c3c4878b0f221e743cb878d0f321e3c3c987950f361e7c3d187a50f51c967fff87a1021e03d408381110f661ebc3d387ab0f5a1ec43da87b70f821ee43dd87bd0f7e1f0c3e287cd0fa61f643ed87dd0fc21f8c3f287df0fce1fa43f787ed0fe21fdc3f987f50fd61ff43fd87f910061ffc40088051012201c405810ae4b5874a8fb4170612c81a07f5fffea3f5841189f51f5021185544066153021a203c0898815103620644088829022a204c40e881f102e208441a8837105e20e441f883d108620ec422884b108221344238849109e2144429885b10ae216442a885d10cffff983951c8c39d47f408c61d0c3aa046c42f811710c20484431886510da21a4435887510e221cc43c886f10ee21ec44b887d110a226444588911136224c44e889f112a22b445088a7114622a445588b1114a22cc45d88af117222d445b811ce4c18562926417a6278830081cfffee4c5c99445f88c1023e231445e88c3118e233446488cb119e234c46a88d111de235c46c88e711c223b447b88f311fa23c447c88f5120623ec4808907120a23fc484890b121e24344898919122a244448b891d1235c99ffff72690246248448f8923124e24ac4948925127a24d4496892f1262250c4998953129225344a58951129e25544af895d12b2255c4b0895b12ca258c4b5896712da25a44b8896f12ea25cc4bf897712f625e44be89811306261c4c28124e549875a901417660c481c07f6206ffffe262c09581271311c9bb0208129131a26444cf8999135626944c789a7135a26bc4d489b1136a26dc4de89b3137226ec4df89c1138a270c4e389c91396275c4e689d113a627544e789e113b6278c4ec89dd13cffff903a604913d5c8a40978131025a27944ef89f5140227b44fd89e91406281c5028a111416284c5068a09141e285c50d8a1d142a286450f89f1132a24e446e8881104a1f243b687110d6a19642fe85a10a8a13a42468a2114462894514813ee4d5877292a41d26280830881dfffe82e9876c5138133026a04e409e71e4e4e228bc5158a2d146228e451a8a33147a28ec51b8a41147e29245218a45149a291c52b8a5114ba298c52f8a6114de299c5348a7314ca29d45358a7914da29c453d8a7714fbfffa0bc8160c32a052b93a8a7ee4da050c5408a831509ff9c5468a89150e2a2c54a8a8f15222a4c54c8a9b152e2a7c54e8aa115462a9455d8aad157a2acc55f8aa915722b0c5608ac5158e2b245658acd15aa2b445678ad715a62b6456f8162e4f5876292941c4628482e8819518502a22b9c56efffe820204dc09d8adb15c22ba45768ae315d62bd45778af115f22b9457b8af315f62bfc5808b09161e2c1457e8b1516362c5c58e8b1f16522c645938b23165a2c945908b2b165e2cc459c8b33167905f40b2816dfffe059a9278b35166e2cfc5a08b3b168e2d0c5a28b5316962d345aa8b57169e2d645b28b4916a22d6c5b58b7516ba2dc45bb8b7316c22e0c5bd8b7917022e145be8b8716fe2e245c58b8f171a2e545cb8b9117262e845cd816ee4e587a28c5410260d07fc87b5727cc321c9dffff816b173a2e940ba8b9f17322e9c5d58ba317522ebc5d68bb1176a2ecc5de8bb7179e2ee45e08bc7179a2f445e98bd717aa2f6c5ef8bd917ba2f8c5f38beb17ca2f845f48bef17da2fcc5fb8bf117fbfffb93c61e717f205a39408bfb02ee2fd46028c0117fe301c6048c19182a302c6068c231806304460e8c0f1856304c6148c2d185e30d46188c3b186e30cc61c8c3d188230fc6218c451892311c6268c4f189631646288c5318aa317c62d817ce4fd867a92b41c66294831081efffea3fe315c62e817b02e187846318c6118ca31a46368c6b18e231bc63c8c7f18ce31d46468c93190a321c6448c8b192e32546488c8f193e32646518c9b193a32846538ca5195632a46568cb1195e32dc6598cb51973fffa90261e5197605cc0bc8cbd197e33046628cc91986332c6688cc719aa33346708ce319b6339c6728ce919d633d46768cef19e233cc67d8cf719fa33fc67c8d011a0634246828d071a1634346888d0f1a2a346468b8d1b1a3e34a4689817ee54d87ba92e41ca62a483288218181fffe060c6908d1d1a4634946938d3d1a7e34b46988d371a82350c6a28d491a8e353c6a68d4b1aa2355c6ac8d531ac235546ad8d651aba357c6b18d671ae235a46b78d6b1aea35b46bc8d731af635fc6be8d831b0a06146bbffff031636246c08d8d1b2636746cc8d9b1b3e368c6d08da51b4e36a46d68dab1b5e36c46db8db31b6a36e46dd8dbd1b7e370c6e08dcb1b8a37246e38dcd1b9e37546eb8dd32992532c6e894cf299a5354a6894d329ba535c6ef8188e55187b28e34152614481087ddfffee55947440c6818f1bb237746f08de91bde37d46ed94db29be5364a7094e329d253aca7394e529e253b4a7794f529e653dca7c94fd29fe5424a8194fb2a0a541ca8795012a265464a8b951b2a1a5444a93952b2a2bfffb95551cf1bca061c0c98df71bf254946fd8dfd1bfe54a4a96953b2a6254bca9995352a7254dca9f953d2aae5504aa195452a8e552caa495512aa65534aaa954f2ac2556caac95692aca5574aaf956f2ad655c4ab1956d2aea56047008194e56d877a92f41d06288831881f61e3fffdcabc7018199033e06440cb71e71c0a38247038e0b1c1e384cabb95832b0a55ccac8958d2b16564cac495872b1e5654acb959f2b32566cad395a92b42568cace95af2b625694ad595ad2c7256d4ad995dd2b7bfffb0c681a0e50a066b95a8e15034a06747068e191c22385c70d8e1f2b7656e4ae595b72b82571cae495bf2b8a5734ae795d12bc2574caf295df2bc6579caf495eb2bda57c4af795f72bea57ccb2095fb2bfa57e4aff96032c02582c71081a8e56587c292c417e62ac8338823ffff034d075c70e61f30379cae40a28e231c4a38ac71496051c4e38b4b04960f2c225834b0a96072c36589cb0b96132c325884b1196252c3a58a4b1d963f2c5658f4b1796472c8a590cb27964b2c9258b4b2696532cabfffb0f572b1028102a40df8e2f1c62070471a8e391c6638dcb288e3b2cae5964b2d965d2cc25994b2f96692cd6598cb3796672cda59c4b3a96732cf259dcb3e967f2d325a5cb40969f2d0e5a6cb4196852d125a8cb4596952d3a5a9471e81c2e57d887a92841d462908330822621ce577fffc72072bd0389cb047288e4b2d425aa472a96ad2d563964b5796a72d665ac4b5a96b92d7a5adcb6096bb2d7e5b14b6196c72d9e5b24b6596d12da65b34b6d96d92dbe5b54b6e96e52dc25b9cb7196f12de9864ffff72c2e50dc8cc7298e570392398cb7b8e5b2e025c0cb7c8e5f2df65bccb7f97052e125c1cb85970d2dfa5c44b8b97132e2a5c3cb9197192e5e5c6cb8e971f2e425c94b9397292e565cb4b9b97392e6a5cecb98973d2e7e5d0473281cae589888a9034180603881e07f8fffec331060c0ea8e5ce45a39847348e6b1cce39b4737974f2e865d44baa975b2ea65d34bac97572ebe5dacbb097672eba5d8cbb297692eda5dbcbbb97732ee25dd4bbc977b2efa5e04bc297832efe5e1cbc5a5554aa1076ffff8e76e505865c73981d11ce239e473d8e751cfe5e24bc697932f2a5e44bcc97972f365e7cbd5979d2f5a5ea4bd797b12f6a5f14bdc97bb2f6e5ef4bdf97c72f665f24be597c14b625f452a997d54aae96cd2ad97c34b5e5f3c73e81cee58d88929054184615081d87f7fffe5ed8bf1980c2fc860e0c1a983b301a60e8c1b9836307a614cc20185530c06158c2c185c30bc615cc2d185930b66174c30986230be6200c31987e30fa6190c3d987a30f261e0c3b987630ea61d0c39987230e261c0c53ffff30ca60f0c0817e02f6e5e24bad97292dfe5b44b5196752c8e5864af595bd2b1e5584a99950529ae52a4a3d944d283e4fc49e1939526ce4ce498592dd255e4a04929922523ee47248cd916d227e444487190b597d74b6e5f4c74481c6e5a18882904418c620881f07faffff039a5f64bf072c91d02075c7418e871d165f34bee97db2fc65f7cbf397e92fde5fc4bf697f32fca5fd4bfc97f72ff6601cc02980930166044c0698133032603cc0aa563303696b4c11a5bb303a98252dfa60b4c1ffffb96681d303b23abc7468ead1d1e605cc14981f30566084c12982d3062609cc19982f307660fcc1b9839309e60f4c219841306a6124c22984b30aa6134c28985730a6618530d98634c1a999533398654c2a96e52ae986d4c26619c74281dce601889a93041d862988320820ffff1d6661a4c3781db1d6dcb2cc388ebf1d7261acc39988130ea61dcc3c987b310661f4c3f988531166234c44988f3122621cc4a98973126626cc4f989931426274c53a6173152957d335a669314a9b05363a66f4d87fffc0ef72cf1d6a3aec75e8eb1315e62acc5898bd315a630cc5998c1318a62fcc6398cf31926344c6698d331aa635cc6c98cb31ba636cc7198df31c26394c7498eb31ce63b536598f14d8a9b3cc79a6714c3296f52b098f54da263e476081e0e60588b292d41dc62a88348825fffea24203e3913722ee47207947628ec71d863b24c7798f71d9e3b54c8298fb31fa6434c809909321e640cc8c990b320e6474c90991b323e648cc92992b324e64a4c969933325e64c4c9c993d326a64dcc9d993f3283fffb98372d6e51d449c76981e31d963b440f68ecd1dae3b64ca19947328a652cca49951329e6534ca9995932aa657ccab996132ca658ccae996732d265d4cb5997732f665f4cbf99793302660ccc399853312662ccc699914da6664c76d81e6e6bd88aa93541e262b48358827ffff03d1cb4c76e730903e63b7c0fa8ee11dca665ccc799991dce3bbccca999b333a667ccd399a5334266bccd199a9335a66accd899b5336666e4cde99bb338266fcce199c733a26714ce999d733aa676ccee99d933be07dffff72d503e1c8d40f58ee31dd23bac77999e11de23bb4cf399e333d26794cf599f133e667b4cf799f533ee6814cfc99fd33f667fcd039a093406682cd009a11341a683cd0c9a15342e686cd109a1d3446687cd1a9a2d4d9a68cc78481eee61588ba906419061f082087fdffff040268bcd1850d303f23c2cd1b8ef5347268ecd209a3d348668fcd229a47349a693cd2c9a4934a6695cd259a5134aa6974d2d9a6134c66994d339a5f34e269a4d35a6734e4e9c7538fa72335129cad390a72d4e5ffffc0ff82191e0669b286c8f0d34ea69ccd3b9a7934fe6a2cd3d9a7d351e6a34d489a95352e6a64d499a9b353e6a84d529aa3353a6a9cd549aab356a6ab4d579ab135726aed3bda77f4ef29c95364a66d4c2296d52ac9ab34efa6af478981fae61988a293441de62a08340824ffff0441473478772891e3a3c5410e8f11358a6afc78c9ac935826adcd619ac735a26b3cd699acd35ae6b54d729ae935b66b64d739aeb35de6bb4d789af335fa6be4d7aa6774cea9f5d394a7854f029e0d3c4a7874fb2089a900fffee5163a4410d8f171e363c84d7d9b0535ee6c04d7f8f1f36066c2cd839b0d36126c3cd889b1336366c54d8b9b21363e6c74d919b1936566ca4d929b33365a9f553eda7dd4f1a9cc536aa6794c3a97052b29b314fbe6cbc792821ee5b188c28ed4156619c80f87dc627b045bfffc791822b1e4e3cac1128f291e5e6cdcd9a9b4536823cb4da19b5136926d2cda39b4d36b66d3cda99b5736aa6d64db09b5d36be6d8cdb39b6536d66da4db69b7336de6dd4db89b7736fa6de4dbd9b8136fe088ffff8f31045d868c1198f371e663cec79c9b851e6a6e1cdc49b8d37166e74dd09b9f37266e44dd19ba7371e6ebcdd29ba937566eb4dda9bbf37766eccddb9bb1377a6ee4de09bc937966f14de69bc3378e6f4cde79bd14fce6f5479f82d0e61d88f2907418e61fc81f87fbfffec46a6f64ded82451e826f8cdeb8f4337ce6f74df29beb37c26fa4dfe9bef37f26fece009c0337fe7014e049c17380e702ce089c0f381a7054e0c9c13383e70853f0a78b4fcaa0c53f1a8375066a0d541ca843508987dffff82311e7a7074e0d8f693846709ce149c25385670b4e179c39386670c4e1a9c373882710ce1f9c47387a7114e249c4b38aa717ce2b9c594ace716d3c7a83f4cf6a10541da7e96bb29ccd36bb5db4c3e970daf0b5dd512271847bb82d2e62189fa90b4186621082007fcfffee47a3a9c11482371c89c8ac74e82391d263a5c74a8f471e8a3a647a48f4d1eca3d9c7b68f6b1ee63dbc7bc8f711eea3df47bf8f7b1f023e147c58f871f063e247c68f8f1f223e5c7ca8f931f3a3e6c7cf8fa71f45cd939898f991f43fffc11a81fd04ea3e947d68fab1f863f147e08fa91e963bec74f8e431bce362c6978cd318ee306c5df8b63160e2aac52789f3132e24ec46f8883104e1f2c3b787130d6e196c2ff85a30a8e13ac247b695512671747e38276e46d866a89140a6603c7e58787fffec2c1856b0ae61a8c349855b0fe61acc3e986730fc614ac3f5869b1016200c3fd88cb11b6238c47d88eb1206248c4858913123624ac49d894312b6282c4f18953142627cc5018a1b1466288c5218b6b16c62d6c5abfffb145624cc40986830af6106c14d812aff95f96be757b7af415e26bb9575bae895cb6b8b56ffadd15b46b5d56a3ad1959d6b2f5647ac615866b0155ebaba956f6ad3558faaf15586aa55533aa395416a7754d7a981b5e5511a71947d882d6e6b98b7293241e062b083508265128a42982affff61b3014205247e461b1028e3bf40d58ef91f663f54e319bed38e271a4e359c6738da71cce379c7538f271dce3e9c7b6bf271fce409c8339167214e469c893932726db1b9c876c7a7245b20b6356c718b7ffff51d4c40d44ac13d8282c14a05347e782d51f96724c7e69c9f391e3f447ee9ca1392a7274e589ca5394e72cce619cb9396e72d4e5f9cc1397672f4e639ccb398a7334e679cd36d2295a5b4cb6556d2ed8edaefb693512e73247e9823ae6298a4a9084198620c82187ff5267fffd8ba413c82811fae09f39b18fdb39a23f647ef9cd939ae736ce6a9cdd39be739ce709ce539c673ace749ced39de73d5447a8476d3aa25544ca89d5136a3cd474a8eb51e2a3b5b58a89f6ddadbbdb79b6f56e1bfffb14751dee6320a1413f8fe105b63f947f18fed3a1e73c4e7b9cfd39f673e4e809d133a1a73fce8a9d113a2e98a4e8ea5713a367465342a8a34b9a9b853cca8ef51eadbc541ea7f56df29cf5ba4b6f76d36d8fdaf1b74b51f274947f382dee6c18b8293141ec62b8837082afffe200186ab10781a3050e0a2c7a862971e9e3d641469d1f1eaa3d7ce919d293a5674bce999d213a4e74ece969d373a6274f4e9c9d3f6e9e74d4ea09d4b3a867514ea39d573a927535ba8b74d6f4adeadbd4b7a76f5d8b9ffff0fbec41586d40d6829105b2054c7f48feb1fde754c7f89d513aba756c7f99d593ade757ceb49d553ae675aceb69d753b0675c4ebb9d793af675f4ec09d7f4ad6deb52b9a56d6f8adec5ba9b6fd6d42d915af4b7b551fa76147fd8298e6098a6a9094188620481e87f951d7fffe08f312972dd1fea08fc7fb8ff93b12762cec39d8d3b2a4074ec89d973b1e7664ec99d9d3b4a766ced09da73b3e76a4ed19daf6eaa76b4ed8a5c53b6676d4edba6217002988dc01b8057012e01dc05b85f70b98bbffff51d8e6ce0b8481082891ffe408cee29dbb203e7724ee39dcb3b9e7744ee69dd53ba6775ceed9ddd3bc27764ef19ddf3bca77a4ef39ded3bd677bd2baa6254c5ae085c30a5c9701adecdbabb6fb6d3ed90daf3b86551fe77cc8128246e6398a5290d418a621482107fefffec5c63ed416e828f1d423d5c80182e31ffa40048139009205240c481a902d205e40cc822902b207640e48239041207a40dc821903f209a4124828904b209e414c82a905720b2417482d90632102417c830907920f7fffb14c908520fa0a54841820505ca41fc844908b210e41948028faf1ea63bdc74d8e3f1bc6361c6958ccf18e6305c5dd8b5f16062a9c52589ef132624dc46d887f10461f1c3b5870f0d66195c2fd859f0a86139c245b80f528e77c484682e6e6d58b9293741e462c08360828fffe83cd8bc4174820305d6423c84b9df921224254efb9df53bfa7804efd9dff3c127884f119e273c527894f159e2d3c6a78c52e8a5cf515a790539ca62b4e6a9fad450a8f751f6a4254a2a94b5292a53d4aaa95352a3fffb14e909282120a4c104909f213678e4f1782ed213a78dcf199e3b3c7e790cf229e3d3c8e792cf289e4f3c9a7924f2aa56f4c4e797d2e5a67d4e6ea55d36fa9595202a295424a7ed4f229d2536ca67f4c6a971d2beb8635346794c84c82eee6e18bb293641e862c483688297325fffe090414b7317214e795c14d90a13a0642948519e593cb67994f309e5d3cd2799cf3f9e7d3cd6a1454ada95d534aa6854d9a9a770d2a6d54d4a9ad53faa6c5501a9ff70dae1adc3eb8677172e2fdc5db8bd7229cda7fff72df05e2093c85490ad05f67a1485590b93d027a2cf449e833d1a7a3cf439e933d2295dcf4ba5d34c5e9d0d36da6814e769e4d425a8a74fdea8054d7a94d5206e30dc60b86f7026deddbadb6ff6d46d91daf5b8c553567a5485782a8e63d8a9a90f419262188228801fffee6e9cdbc85d83e5216642f4f4c90b13d427a74f519e9b3d3e42d4f529eaf3d627aa4f559ea73db27b7cf569eb33db67b9cf5ca5d96ed27b75343a73f4fee9a0d3f8b8c77022e45dc8cb8d9723ee46dc64b91d72effffb98d90d8e5260a7485b90db21c24354f019ebb3dc27b94f5e9eed3dde7b8cf759ee93de27bd4f799ef73df27becf7f9efd3e0698c52eaa6894af29b753fca74172e2e485c65b879703adf05bb2b7096d5ad945afab97354b67c2c86b83e8e6d98baa93a41ee62c8837882b829ffffe090c86f832d054a4394f8090dd3e0a7c1c8719f113e2e7c34f849f0f3e6a7c74f9b9f393e767cf53489f414d169b8d3cea79b54129e5d3a2a9b7540ea815505aa0f5422a965531aa5d54c2a97d538ab1354ca0f9c124ffff3e860a84873900d035e44c4f9f9f453e8e7d24fa591353e9a9a3cfa79f513ea67d5cfaa9f594af69d1d2eba7a14c667d853fda6e554cea8554dca9675216a2bd429a7fd4f469d3d374a68d4c76977d2c1b92556227d6c89c82f2e5cd89628ee4154619881107de2089fffd86dc899723b3eba44f4fb291373f227d7c89f9f673ed67e4cfb49f633ee27de4fb6a6e73ede7e5548aa6eb4f2aa43d3f9aa0d542ea41d482a9bb54e6a9b553caac7558aab0d560aabf557aaaed55caab75569cdcffff20473ee586bc89d900f2286451cfcb9ca33f367e64fce9f9f3f429a5cff79fed3f467fcd2c29ff14bc29d4531ea7ab50129bb558ba91154d2a84d4dea95f522ea2a5426a8014f3e9d2d377a6934c6e976d2bfb97555927fe48a082f4e6418a8290c419a62308240804fffec4b60a8c17b90eb22927ea394891453f4e452cfd59faf52ca7e94ffa9ffb3ffaa9ad4e0aa6f5596ab3553daacf562aab4558cab1b72f2ac7dc6aab1d585aac85612b97b6eb2e48dcbfb9817306e645d15ba2d745e0fbb14ffffee64e0abc87491513f5a7ec48a6914f3f6a7eed024a04f3ffe96052eea6394de29a5534ca7a74e9a9ffd486a8555162a70d591aad954eaa865d19a9617326e4c5c6db87f7046df1dbb5b70f6d66d95dafdba31585682948a982f8e5c1897a8f2415c61a881307e22e5b01f603fffff915522b24559f71915d22b6457c8b09e0522ca782cf089e133c1e785cf069e153f669e9537aa7a93f6ea58cfdcb937726aa00dcc6a96952d6a5b54b7b92773bae76dcecb9d773aae74dce8b9cf7398c57a0ca830120ce43048b483f321e24637fff9163232680048b59fbd3f867fdd054a04d4096a5dd058aad554faac955bcac3157aab2356a2ace95cb2ea35d14adfd72fae4adc67b873702edeedbafb7036d4ed92daf7b9df5b4286f48b380f2e0e97fb27b23edc5ca877306a2ffff22d98bcc8b79e6f3b7279c4f369ec73d8a7b0cf60918f3d927b2cfe09eb73d6a7b34fe29f133d9e7efcfe39fc93f967f3cfe8a00740068015005a009401e804d02ba05b402a82cd028a05340c282ad057a103414ffffc8ca625d23224664fe6a05f40aa805d02ea05940c682b5032a00d3fb67decf8f9ed33cee786cedf9d633a0e72ace279bf3372e6cecd6f9a83344e672ccb79913316e616cbff97a32e8e5bacb4796332bae55eca8fba855d6a84048cb83f0e6f58bd293841ea62cc839082efffea32148740d8820b036641b4839620d20d27c541259f1920d67c9cf909f253e467cbd05d9f29500aa2d5455a6f3416aa2e505bb9ef73c6a2cdd1aa8b75176ea1d460ba37752aea4dd48ba8f7542ea2dd44baa5752d49dffff6262a3060ac417e90fb07ea053c953935b254a81a5033a06d3faa82e5082a0bf40de961d05ea63f4dee978d34da7535016a2f5489a9714f5aea6dd1cb9e5730ee4b5c68b8757032def5bb0b7056d52d935af8bae1564e842c950824ce6518aa291041a06224825080682a725568315038ffff254681ad060a1074212830d2f2a10f543aa87d5b8a5e75652adb55b9ab755656adbd599ab7756f6ae0d5c2ba3f7476adf5cf4ab87753aeb8d5bfbae575cee915d75baf375d2ebbdd76bb3f767a466ffff8331418e804508892a942be887d0dfa9c74226833d4baaa2154feab6d42bab35571aae055c4ab8f584eb0bd5e5adf35906b37d69dad9775e2ea65d1eb9e1730ae4a5c66b871702adee5baeb7016d4ad925af6bb415c9e859c95782aae6558aaa911419e621c823880390eec5effffc15b90ece6fa834c879910340e684352c4a58b5726b0a561aaad75876b0dd61cac895902b0cd642ac8f5916b21d64abaa773dab245d7eac9b7312e905d7abaf775f2ec05d81bb45768eed25da1bb4d7697fffb15192ace66e0ab495991a141929d549aea11b422e833534ea6414f5ea01d427a6f95232a3154dfa91b55a6a86d53bac3d52e6ae2d596bb5175f6ea7dd21b9e77316e4bdc69b8777036defdbb1b7076d56d93daf9bbf5592e86ec9da83eae6ed8bea93941f262d4838882d8251fffdccbc07e935926be4d849b19fd9276e7f5d065a0d141ba835d070a64350d2a19d432a86350c2a17d42ea85b50b2acbd5f6abeb57d2af9d5f2abe357c2af7d5eeabdb57b2af5d7e4abd357a2af3d5e6af075793fffb991832f26ca467c08093673fbe847d09090f5256284550aea16143829a7d10aa6fb501ea1ad3aba91f4f62a2fd649ac4352f2ae6d59baae3550ea8ad4e2a97b5246a31d436a8114f669d6537ea6a14c8a97a52c6bb5357de87249b583f6e6f18bf293c41f062d0838082c738107da0fe49dcffff41b27f7500c93c541d2847487ba16942ca858d492a97f5242a88d4bea981545aacc5514aa27544ab12d5c8ac47588ab27561faca55932b53d6a6ad4b5a92b51d788ad435a82b4fd69eaeab5a73fffc0ab8333403e86e38f1919d256a4ef5094a16b42e6870d0e3afbf442eb5457b0af055d52b9356f8ad955aaab375650ac4d57e2ae5559caadd5502a8bd4e4a985523aa30d438a8154f729d75380a6a54c9297b52c8bb575ec6886c9dd83fae7058bfa93f41f662d8839882f527dfffe094c95b92b92576807495ea01b257e808d010a025519a809d464a9cf5462a4a551baa8b5512aa35542aa835882b29d654acff59fab3ed657acf759eab3cd678acef59dab3ad7b6ace759cab38d670afbd60ebfffa91393c326d2469c12a9173438a85c50ea90fd44e28875840b0774442b54d7b2af095d5ab9456faad995ab6b405651ac4957e6ae5d59daadf5522a8e54e5a983524ea32d437a8134f6e9d6d37fa6a34c8e97ad2c7bbf763128b349df83fee6fd8c1a94041f862dc83a0830ffff05663eea89841972022440480b900b21f2401c861910521fe4424883910b222245ec8b8917522ee45e48d191a5235246cc8d891af235646dc8d691bd237246d4960930f23764c2c9849307238e4c0c98092ff25fa51bffff93c126d944bc9613ff70572470c8bf910d217e41c480a8fb91eba3c047528e491bda364469a8cd918fa30845e28b69161a2ac452a89f9133a25044728889105a1f443ba87190d7a198430285a90a9a13c424aba4960f289f49828334e6658a92912419c622882308028305fffe4c3419e931526e280c396da02b567e80a567caa335aaeafdd6acac9f5abab6756d1ad5f5b4ab69d6cdadab5b5ab67d6dbba4b76aab6bddfcbbfd77f6f005dffbc037c5af8adf14be277c4af88df10be1f7c3a1017fff72e905fe4c4ca3692c542daa8d5091a9cd57328735570ab3d57eab13d656ad615a06b94d6fbaf0b5b52babd7b3afc360f6f01d868bb4f75feea8dd23b9eb731ee4cdc6bb87b703edf0dbb3b70b6d5ed94dafbbe2f631e88649b98338e6718ab291441a262348248805fffec55dccec98891bf424e836d0bb931b42ea81d50b7a1cb53c2a77d4eea9db501aa75d4eaa9d353a2b415628ad075aceb85d70aae135c22b83d706ae0b5c12b81d702ae035c02b7fd869adfb5bf2c35d7e0b0d56481ce37fff62674232889496591c944524f2d196a179631689dd870b08544eabf357b8af155d72b97570dadb15acab425658ac5557f2ae755a0aae5552ea8ed4f1a9875256a33d439a8174f769d7d381a6a74c9697bd2c9bc05648a873c98b8336e6618ac291541a462208260808840128ebfffca3893c74456888ca39a0d528ee837d113aa9b547aaa3d3daaa9353b2aa555a2ab435a1ab14d6d9ae775b6ab9cd6dfae6f5b7ab9ad734ae675ccab98d730ae5f627ab96d89cae575caac4cd898b12f625bfffc1a093cd26de4c74963a1d3446e8ca5921911363228e1586cb07d44f6bf157b4af0d5d62b9b570cadbb5ad2b42d659ac5757f6ae7d5a3aae7553aa9054f2a989525aa34543aa8194f7a9d85382a6a94c9a97c52cabc0d626a8b4ca3d8406e71d8be294841f462e083e0838ffff27a28b650eb93cf45ae8a05139a2cf5ad6b6e570eadc35b8ab9c573fae755c3ebdbd7b9af6b5eeebdd57bcaf7d5f02bded7c1bbbb76b2eeddddabbb37762eebddd6bbab7752ee9ddd2bba37742ee7ddcebb9b773251e5097ffff452685fd0ed91c54696aa65168aaeb5746b16d65babff5c42b43d84bad635b82b9ed765be315fbebc9d8a7af8561baf0258c6bb5f761aeac5d2ab9f9733ae505c72b889705adf45bbab7196d7ad985b02bbc564c68e249e4833ae5c589928f0415861a081207e0ffff068948b486792cd25924b3cf9592d341c684ad01ba125406686150bda12d4306a8fd576a17d55d2abcddadaaf155f2abbd57abc177816f045e36bc6b781ef19de32bc6378c2f17de2ebc5b78b2f15de2abc5378a251f7fffa034a30e0aec88791cb25a24c7d03ba135430283b4fbea1d144f288b56e3a38745b6bacd787be335f8ec64d89bb24961b6f055ddebb5d760aeaa5d26b9f1732ae4e5c6eb881704adf25bb6b7116d6ad965afebc6960fe8cac9bb833ee6798ad291741a662388258807fffea259c9030dc82c7056a4c8c99082c3264a80e5016a03d263283c5072ab4941d6ad2d62ca0f558bead3ddb4ab4d58d2ad45e3abc7378def32de64bcc7798af30de60bcbf797af2ede5cbcb7796af2cde58bcaf795949ec1817387068ffffc205911527a58c0c9c1948344fe88bcf39a1d940f28b757bfa3375d6ec20d789be355f96c37d89db19778e2f04dddcbb61760eeaadd27b9f3732ee4edc6fb883704edf2dbb7b7136d6ed96daffbccf649e8e2c99482bce46186ea89940aa60447e68789820dfffe461c86383432302473c86291d723a24704916922b2452489c91292232442487c90e921b2432485c90a92132422483c906920b2412481c9029203240247fc8fe91fb23f247dc8fa91f323e247bc8f691eb23d25207fff93df26fa4c9c96a8207036a47348c49119219241d480c8fbd1ec23c147548e4d1be2365469c8cdd190230945e48b6d16222ad452c89fd13422514474888d10621f543bc871d0d82199430485ad0aa213d424cbcd161e68e4c918834ce6598ada91841a8623c8268809a2d5fffe8e451708349471e8e556b7a3975c4eb9e573eaebb5c46baf5741aec35d92bafd760aecd5d8ebb15e3baecf5da2f06de0cbd877b0af60dec0bd7f7afaf5edebcbd777aeaf5cdeb8bd6f7adaf5adeb4bd677acbfffd09883534462862d173abfd4506ae85198ac635a22b2ad6e4ae255da6be2d844ad6d5d02c3957e8be415e32c675925bccd78f6f07dddfbb677616eabdd29b9f77336e4fdc71b8877056df3dbb9b7176d76d97db01bd8f62828e34a4383fce7158c2294141fa62e483a8831507f21a2445c866ffff223e446c8909185223a449489191d3246e4754917927f24fa49ec93c927724ea49cc938926f24da49ac934926724ca498c930925f24ba496c92c925724aa494c928924f249a492c9249247248a51fa91993d526f24cac96effff246a47648be9127219641bc8098fb71eb63bfc7518e471bd6363c6998cd718f6307c5e18b6716162abc52989f7133624fc471888710561f3c3b987170d76197c30185a70a9613bc249be3763328bbc940820ee30d83fa83b3fee5ecc7b7872b738508058c14206ffff46668cbca42a1e1446a88cd5aaaaf756a6b01d602ac035802b44d6e5aedb5e6abb5576baf2f5dbabcad794b1ab5e4abc8d790af1f5e3abc6d923af17655acaad8cab24d654aca8d950b29f653bfffc12c932cc411c8fd1a1a1dd44728a2d92883096342c515874b08d45d6bf557c4af2d5db2ba1d715adcf5ae6b45d65dac655812ae9d5acaafd5542a9154f4a98d5262a35543ca81d4f829d95384a6ad4ca297d52ccbc2165528e8ca44840ee7358c4a945420262f483c8835ffff26ea7f8399aa08540f681fd03ea03b427283bd09d7341410286250c6a187432e877d0f2a1e943c688f5120a23b448a8935142a40345128cd5174a39f45ca8b8d1cca2df45da8fbd1f6a3eb47d28f9d1f2a3e347c1ce4ffff93d6e51a8e6d19ca2f1450e89450f8a18f426683dd044a0413fca7dfcf969ed13cea7864ede9d613a0a72a4e269bf1372a6ce4d6e9a81344a6724cb69911316a6164bfe97a12e8a5ba4b4696312baa55e4a8ebcd764aa8fc49c2834ae67d8af291a41aa6248827080a604ffffdc35c0aa815902b647748ed918323c67e0cfc09f753f0e7e2cfc4ac0b5822b2f565a9f8558dab2e5e3ebcd9597eed8de96bd2b79a6f49de92bd237a42f47de8ebd1b7a32f45de8abd137a22f43de86bd0b7a13fffc12b72e5061687ac1a7928925c581349c093d943268a35043a33b45e69005843af33627ec38d7e7be4364a6f6258cdbcdb78fef08dde1bb6b761eeacdd2bb9fb733ee50dc73b88b705edf4dbbbb71b6d7ed98db03bd29655e8e94a478412e7218c3294241fc62e883b0832932ee543fffc1839331266abb8d798a1955982be3d79baf915e72bf6d7e9afd75fb2bf757f1afe15fceef1de99bd8b5fcaf79def2bde37b22f77deeebddb7bb2f75deeabdd37ba2f73dee6bdcb7b92f71dee2bdc37b821027fff93dae52e4b6ca46ac0d4692aead68dadd35aeeb8bd79fb0955d16bb7d7c3b0f1629ac6a57f8be3d64c2f635e98bcd578f2f075de0bb657612eab5d28b9f57332e4f5c70b8857052df35bb8b7156d72d975b00bde1657a8a449998350e6898aea92041ac622c82a0810ffff22520b1315c73512256084d0c8a1e743de87fd0fea1ed43e687dd0faac5d58c2b19d661add95bbaf4dde9abde97c8af4bdef6be3f7d32f8edef5be397d22f925f23be4b7d12fa1df42be837d02f9fdf3ebe7b7cf18c07fffa03ee7120c3c96b8411266e890d09fa19b452e8815845a33d45f68e757c6b0e76286c67d953be517beaf64de9ebce1790af0a5de6bb71762aeae5d2eba01734ae525c76b891706adf65bbeb7216d8ad9a5b06be8b64ae8fcc9bf8356e68d8afa91b41ae624c827880ba345467e8d351a0ffff5f2abe4d7a1a3475f2ebfa57f6b0ed5fd6bfcd875b0f561dec3ddf46b0fb61f2fa3df80be937d36fbedf7cbef77deafbcdf78beef7ddafbadf74bee77dcafb8df70bedf7dbafb6df6cbed77dabfffd1d0a23f47eab48517bae35451eaec5662afa55ddaba457a4b08f5afabfbd8a3b0fd64b2c68df4abe4d7be2f655e9cbcdd7902f095de4bb6d7622ead5d2cb9fd7342e515c74b88d7062df55bbcb71d6d82d995b04befd65628d3ca488414e7298c2a94341fe62ec83b8833ffff0371ce5c20c91e124724a34941923343328675046a08341f2b3250d1ad155a32b475eccad1f7d3af7bdf81bf057d42fa5dfaabf537ea2fa8dfa6bf4b7e92fd1dfa2bf437e82fcfdf9ebf3b7e72fcddf9abf337e63fffc0db72eb247e891c970835b25224f749c5a095452a8be57fba353474ec695848b14964bafbfdf4fbe4f7be6f65de9dbcdf7906f09dde5bb6f7626eaddd2db9ff7346e51dc75b88f7066df5dbbdb71f6d86d99db05bf5b65668ff4a4b841ae7318c42944420062f083c0834825ffffe4b7c13092d95f3ebb9d849b0995e76c27585cb09f6142c29d852b09b6152c28df84beab7e0efd5df52bf4f7f6afecdfaebfaf7f5afeadfd4bfa77f4afe8dfd0bf9f7f3afe6dfccbf977f2afe4dfc8bf8f7f1a1077fff8355270eb5e4a45ae315dd2aeb5746add55f36bd1587faffd656ac6bd8a9b25b7ebefc35f53be557bf2f675ea0bce57912f0b5de8bb757632eaf5d30ba057352e535c78b8957072df75bc0b7256d92d9b5b08bfb961568fe49f1825ae6858aca91c41b06250828080c62c9fffcc4c41318315247648f509b92413fce852509ead75428ab5ed0a3ad717d62b605facbf637d52fd85fdbbfb17f7b003e006c00b8013001e002c0038002fffdffebffb7ff2ffddffabff37fe2ffbdff6bfeb7fd0c607fff626106b28bfc20b92872712524d047a3f7453a880d880a355635ac9958a8bfbf7ecefc2df57be537beef66de9fbce3790ef0adde7bb73762eeaedd2fba03734ee52dc77b893706edf6dbbfb7236d8ed9adb07c01165828ebc9f08312e6998b0291e41b46240829080effff042a4b941b0929327ca868507993e7434e8c1d17aaba9434aaebd5d2abb57ed2feedf56c0137ecb0056038c06f803301ae034c06780cb018e030c05f80bb016e02cc05780ab014e028c04f809b012e024c047808a1084108ffff271e8c04976928b4086526d048a40747528a7d8d3b14b6206c97e00bbfc37edafc45f5abe597bfaf685ea2bce9791af0c5deabb79763aeb05d32ba09735ae545c7ab899707adf85bc2b7296d9ad9c5b0ac06d65728d449f4835ee5d989a28f1415a61a481287e1fffec58a097413293eb3fc685350a7a1515de2852d800add75f42bfed6e6b0535dc2c13d826b04b6092c11d822b0436082c0fd81eb03b6072c0dd81ab0336062c0bd816b02b6052c09d812b0236042c07d80eb01b60328ec7fff9338c4320b251aba2fd449ecb0d934826b6362c555882b0ad480abfd57ccaf3d5dd6ba15714add15afeb48d663ac6b581eaecd5abaafb553ea90d4f3a98b525ea34d43ba81b4f7e9d8d383a6ab4c9e97cd2cbc07360a285049f9830ce6a58b2a92141b8625882a88117299252a0c47fff8317250a824d04ca0974136827504faddb5c5ab8cdfe0ae398037007e00ec07780f3033e040c07b8193031e062c0c3818302fe05ec0bb817302de05ac0b3816302be056c0ab8153029e052c0a38143fffc1b3a200e5360c6499da35926f6892d14ca303475ac4258abb1b364d701d6010bfc57edefc4df5bbe5b7bfef68dea3bceb791ef0cddebbb7b763eeb0dd33ba0b735ee54dc7bb89b707edf8dbc3b72b6d9ed9cdb0bc0d7656e8feca508424e7398c52946420462f883d083691e5fffe0da582e938d60aec41d88ab10f615ec5858adb15962bb009e012b15f80fb063e0c6c18b819b061e0c2c183830305fe0bec17b82f305de0bac17382e305be0b6c16b82d3059e0b2c16382c3057e0aec15b82b2108ffff93ef292abe75744aff95dcabd058b1b2bf60aac2c5885b1bb81a701fe011bfc77ed6fc3df59be577bf6f67dea1bce77916f0bdde9bb777636eafdd31ba077356e53dc79b8977076df7dbc1b7276d96d9bdb09c19364ce902c9c88362e6918b0a91d41b26254828880dffff253a4a6c947929725d24b9c99e92f126824d149ce933f26864d24a26944b272a4fc4a229443288250fca1e943b287250dca1a9433286250bca16942b2852509ca1294232842507ca0e941b2832505ca0a941328225277fff93ed27264d1c97592992486477c8c5912d21a641dc80d8fbf1ec63c1c7558e4f1be6365c69d8cdf1906309c5e58b6f16262adc52d89ff1346251c475888f10661f5c3bd871f0d86199c30585af0aa613dc24dc0cb659e8eaca27836ce6958b1a91f41b6625c829880f62132733fffc191a253269a892514da2a144b68a8d71bad255e8f020dfe4c0db81a3036606ac12f825b04ae094c127824b048e090c11f823b046e08cc117822b044e088c10f821b042e084c107820b040e080c0ff81fbfffc1aea208c4224d2d0aaa2a5272e8965207b2cb4766c1660c4b1b781bb0216014bfcd7ee2fc55f5cbe5d7c02f695ea4bced7922f0d5decbb7d7642eb15d34ba0d7362e555c7cb89d7082df95bc4b72d6da2d9d5b0cc13164de8d74a4f8428e7498c7294a4208630883f083a313328a686b5106a1534416881d12fa26744ba8ab5153ffff43f28985157a2ab45528c1515aa3114612931d1ffa313481292fd25ea4bb497292dd25aa4b3496292bd256a4ab4952929d252a4a34942927d24ea49b4933fff989193f7481a8ed51afa30f4566895d0fda19f4286839d045a02f3fa67ddcf8d9ebf3cc6781ced59d4f39e6725ce1d9bdf37066c9cd659a6f342666dccad98ff3146611cbf5978f2e665b5cb3d961f2b86559ca85c1336576930ca52841ee73d8c3a947420662fc83d8837ffff26a5c90c15fa3b747728eed1b0a3bd5d2aba4d8b2ae8f616ac2cd886b1c36222c59d8b4b2736372d0ed8dab437686ad0cda18b42f685ad0ada14b427684ad08da10b41f683ad06da0cb417682ad04da08b40f681a883ca23a410e52bfffd1ada3174982cb15936831b637ac5ad889b0b760b6bffd7d1af4f5ddeba5d71daddf5b06b49d665ac6f5826aedd5adaaff5546a91d4f5a98f5266a35d43da81f4f869d9d385a6af4ca697dd2cdc0df68728efc9a782cce48986f289a40ac60487e7078affff293283ed0aba31544ca8add15da30d479a8c2d1b1a3c7478a8f0d1e0a4c5499294ad294a5274a4a948d290a51f4a3a946d28ca5174a2a944d288a50f4a1a942d284a5074a0a940d280a4ff49fa93ed27ca4f749ebfffd26593fb48268f251b7a31b457e898d108a1a942b283f5050a0453fd27e34f989ed53cf27874ee09d653a1272b4e289bf537326cf4d709a8534526734cb8991531726174c0097a52e925bb4b4896352bb255f4a90c0e1687e94b4a51842ce7418c8a94d420c6314840883dfffec632c7058df939b62dac715938b1c764eac72593bb27f8322ff2e0cac1978493091e122c243848308fe11ec23b847308de11ac233846308be116c22b8453089e112c2238443087e10ec21b8433085e10ac2138423fffd7d3626b273ebd2d85db00360bec45d8b8b1cb64f6cb1e0ccc13b81cb0226016bfd17eeafc65f5ebe617c0af6a5ea6bcf1792af0e5deebb81764aeb25d36ba11736ae565c7eb8a1708adfa5bc6b7316daad9e5b0ec24b687a94bca538426e7458c5a949420a630483e8839ffff45728b1d162a2c345828c6515ea48746ca8ddd1b6a36b4562906d20aa47748ea91cd238a46f48da91ad234a46748ca918d230a45f48ba916d22ca45748aa914d228a44f489a912d224a447488a910d220a43f487a94cd266ffff483a8f3d1b3a31d45928955109a1ab42b683fd051a0473fd67e3cf999ed73cf6787cee19d673a1672bce299bf737366cfcd719a873456673ccb999173176617cc0197a72e965bbcb4996372bb655fca91c24d659291e49fa8364e5dd89ba8f3415e61ac81387e3631bfffe0c7c8f3826d25de89a5137a26b5de689b609bafa9827b07ce0cec1ef826b07ae0f4c1e783cb078e0f0c1df83bb076e0ecc1d783ab074e0e8c1cf839b072e0e4c1c7838b070e0e0c1bf837b06ee0dcc1b7836bfffca28626d06fa8f2c134a41f48fa4e85269b2d784a6c5ce0cdc13981c7021e015bfcf7ee6fc5df5dbe5f7c06f69dea5bcef7926f0dddedbb7f7646eb1dd35ba0f7366e55dc7db89f7086df9dbc5b72f6da6d9ddb0dc1f5688e94c4a54842ee74d8c7a94b420e630c83f883bffff25e5cbc49d1832146f28da51b8a3735f56bd360a0c13f83db093e0f8c30384ab0bfe0fbc2fb85f30bde17ac2f385e30bbe176c2eb85d30b9e172c2e385c30b7e16ec2db85b30b5e16ac2d385a30b3e166c2cb8593fffca2472f306de8f4c9fca41746f6933da21b2cd84b307f60d0c14581d30236018bfd57ef2fc75f60be657c12f6b5ea8bcf57932f0f5df0bb857652eb35d38ba157372e575c80b8a57092dfb5bc8b7356db2d9f5b10c2fd64f294dca578430e7518c8294c42106310840083c94abfffec5bd8e6b27d639eca0d942b281856acb46158c2af855b0aae154c2a7854b0a8e150c29f853b0a6e14cc297852b0a4e148c28f851b0a2e144c287850b0a0e140c27f84fb09ee13cc27784eb09ce138c26f84dbfffd85f93fd600ec46d8bbb1d36516d126182b06384a307fe0d1c14781d7023e019bfd77ef6fc7df61be677c16f6bdea9bcf77936f0fddf1bb877656eb3dd39ba177376e57dc81b8a77096dfbdbc9b7376db6d9fdb11c2b765a694eca56842ae7558c9294e42146318841083effff28be5165190a4d149aa935d26cb2d5600aca1d970b2d96672cb6d99ab3336662ccbd996b32b6652cc9d992b3236642cc7d98eb31b6632cc5d98ab3136622cc3d986b30b6612cc1d982b3036602cbfd97eb2fb65f294e7fffa47f274ad1051c0a3254596cb8d947912f63aec5ed88fb0c360cec02d7d7af535deeba6d71fade35b0eb4ad667ac73582eaeed5afab03554ea92d4f7a993526ea36d43fa8234f8e9dad387a6b34cae97ed2cfc30b666e936ca2a836ae6a98b3292241ba626882b0812fffee5ea4bdca0093ff463ecb75191b34360c2ccfd9a3b33b672ace4d9c8b38f671ace2d9c4b387670ace0d9c0b37f66facded9bcb37766eacdcd9b8b36f66dacdad9b4b36766cacd8d9b0b35f66bacd6d9acb35766a9ceb4a2bffff4846d13c97a929f667acb95944a1b163a2c5d588cb0bd60d2c0357d8af555df2ba75720ade55b12b4b5668ac755832aef55b0ab055552a9354f8a9955272a375440a8254f929db5388a6b54cb297f52d0c1f9672e9204a028370e5ed89c28f4416061b081407e4ffff27628f5210994b948329085212c30d8622c4861e2c3c386130efe1dec3bb86030ede1dac3b387630ebe1d6c3ab87530e9e1d2c3a387430e7e1cec39b87330e5e1cac39387230e3e1c6c38b87130e1e1c2c3838703fffa0de9403274e8f45213a4dd48f6d12e183c2b984bb08060d2c14981db024601abfd97efafc85f62be697c1af6c5eaabcf9793af105df2bb89765aeb45d3aba19737ae585c82b8a9709adfc5bcab7396dbada05b12c3c965be94f4a588434e75d8c9a94f4216631c841883f80a5436bfffd0d9a1af646ac8cd0dbb22f645ac8ad914b227644ac88d910b21f643ac86d90cb217642ac84d908b20f641ac82d904b207640ac80d900b1ff63fac7ed8fcb1f763eac7cd8f8b1ef63dac7ad8f4b1e763ca9505270a485fffed1151bfb39b6682cbc594a80a363bac605892b0c960dac0457daaf595dfaba85722ade95b1ab4c566aac79583aaf055b2ab09555aa9454faa999527aa385442a8294f9a9dc538aa6b94cba98052d2c3b9647290ac9d48324e53988528c6410460f87fd07b6ffff26aa0b2c9a8a3d746fa8f661b8c25b86dac3161b4c36786cb0d8e1b0c35f86bb0d6e1acc35786ab0d4e1a8c34f869b0d2e1a4c347868b0d0e1a0c33f867b0cee19cc337866b0cce198c32f865b0cae194c327864a52cca2da48b063bfffd272a5358782ce66189c2bb84bf080e0d3c14b81df024e01bbfdb7efefc8df63be6b7c1ef6cdeabbcfb793ef10ddf3bb8b765eeb4dd3bba1b737ee58dc83b8ab709edfcdbcbb73b6dbeda0db13c373689a8f749ab82c0e48d86fa89b40ae604c7e7878bffff49be51741b9a4e347b710ae214c3cb884ac5f6210c41f883b106e20cc417882b104e208c40f881b102e204c407880b100e200c3ff87fb0fee1fcc3f787eb0fce1f8c3ef87db0fae1f4c3e787cb0f8e1f0c3df87bbfffc1bca491275a93a59a6a327879b0dd618ac2bd84c308160d4c14d81e3025601cbfdd7f02fc95f64be6d7c22f6d5eacbcfd7942f115df4bb8d7662eb55d3cba1d7382e595c84b8ad70a2dfd5bccb73d6dc2da15b14c42768a294fca5e8432e7618ca2950421863208420840ffff280e8f7d246837586330c5e1e7c4df89bac76626cc4d789ab134e268c4cf899b132e264c4c7898b130e260c4bf897b12ee25cc4b7896b12ce258c4af895b12ae254c4a7894b128e250c49f893b126e24cc497892a10dca30ffff48629515a29c423878f0dae187c2b384af07ee0cfc14381cf022e017bfd37eeefc6df5fbe637c0ef6adea7bcf3792ef0eddefbb83764eeb2dd37ba13736ee56dc7fb8a3708edfadbc7b7336daed9edb0fc4db673e920ca048376e5f189d28f6416461b881507e6ffff02b9cd3d9d4946365dacbad273b2e7673ad59dab2b5636ac2d57daaeb55b6ab2d55daaab5536aa2d53daa6b54b6a92d51daa2b5436a82d4fda9eb53b6a72d4dda9ab5336a62d4bda96b52b6a52d49da92b5236a4252d7fff72fd4852d154133b3a36692cbbd948b23763b6c5fd891b0c760d6c03d7d9af575df6ba7d721ade75b16b4bd669ac775836aefd5b1ab075556a93d4f9a9975276a37d441a8274f969dbd389a6b74cb697fd2d1c36f6ad293aca33837ae6ad8b3a92341be626c82b8813ffff296e52edab7b2936b9ad72d2a1b56b6b8ad70dae0b5bf6b7ad6edadcb5b76b6ad6cdad8b5af6b5ad6adad4b5a76b4ad68dad0b59f6b3ad66daccb5976b2ad64dac8b58f6b1ad62dac4b5876b0ad60dac0b57f6afbfffdab8940d485ed16c97cb3ad66a2cbd594cb23d63c2c615894b0cd60e2c0557dcaf5d5e02ba95724aded5b22b4d566cac7d5842af155b4ab0d5562a9554fca99d5282a395444a82d4fa29dd538ca6bd4cc298152d4c4e16ba2951ca5f843ae7658caa951421a63248428841ffff68cad175a30b45787a3121e216c483890311fe23ec47b88f311de23ac47388e311be236c46b88d3119e232c46388c3117e22ec45b88b3115e22ac45388a3113e226c44b8893111e222c443888310fe21ec43b8872d73dab9ffff674b13959a5c42f87a70dde18dc2bf84c7081e0d5c14f81e7025e01dbfdf7f06fc9df65be6f7c26f6ddeadbcff7946f11ddf5bb8f7666eb5dd3dba1f7386e59dc85b8af70a6dfddbcdb73f6dc6da1db15c48968be923ca07837ee5fd89da8f7416661bc81587e7ffff28ca93bd276c4e38bf317de2fac5f38be317be2f6c5eb8bd3179e2f2c5e38bc3177e2eec5db8bb3175e2eac5d38ba3173e2e6c5cb8b93171e2e2c5c38b8316fe2dec5bb8b7316de2dac5b38b6316be2d6c5ab8b525307fffa549486b13a6246c43187ab0de618ec2c184cb08260d6c15181eb026601ebfe17f0afca5f66be717c2af6e5eaebd01794af125df6bb91766aeb65d3eba21738ae5a5c86b8b170aadfe5bceb7416dcada25b16c5fb6aea93c4a348380e6b18b4292441c0627082c0814ffff698290cda5eb3a76972d2dd216b4b36962d2bda56b4ab6952d29da52b4a36942d27da4eb49b6932d25da4ab4936922d23da46b48b6912d21da42b4836902d1fda3eb47b68f2d1dda3ab47368e2d1bda36b46b68d2d725ab6a489fffed1651bab3a1668acba5946b23163aac5e588eb0c160cac0257d6af515deaba6571eade15b0ab4a5666ac71582aaee55aeab01554aa9254f6a991526aa36543ea8214f8a9da5386a6b14caa97e52cec485696a90e49d58328e545886a8c9410a61047fe87b9ffff07c20f7c1ee83db07b20f5c1ea83d307a20f3c1e683cb07920f1c1e283c307820efc1de83bb07720edc1da83b307620ebc1d683ab07520e9c1d283a307420e7c1ce839b07320e5c1ca839307220e3c1c6838b071210e7fff838506560b3c13882170376057c08180a70095ffbbfc97f36fdb5f9fbf117dc6fad5f43be597c56f7f5ee7bda17ae6f515e8bbce97976f235e2fbc317806ef55dd3bb797696ec75d77bac17526e995d1bba09c5fd6af293cca3583e2e6b58b4a92541c2627482c8815ffff681209bda02b4036802cffd9feb3fb67f2cfdd9fab3f367e2cfbd9f6b3eb67d2cf9d9f2b3e367c2cf7d9eeb3db67b2cf5d9eab3d367a2cf3d9e6b3cb6792cf1d9e2b3c36782cefd9deb3bb6772cedd9dab3b36762d71dabd83876986d19ffffb3af66a6cbdd94db23f63c6c61d895b0cf60e6c05d7ddaf5f5e06ba9d725adef5b26b4dd66dac7f5846af1d5b5ab0f5566a95d4fda99f5286a39d445a82f4fa69ddd38da6bf4cc6981d2d5c48b68168e0c97d8272e3d5858a86d40525f947d0875dffff492a952e2d0c4e78b3b166e2ccc5978b2b164e2c8c58f8b1b162e2c4c5878b0b160e2c0c57f8afb15ee2bcc5778aeb15ce2b8c56f8adb15ae2b4c5678acb158e2b0c55f8abb156e2acc5578aab154e2a8c54f8a9bfffe300a497487713b6248c43587b30df6190c2c584d308360d8c15581f30276020bfe57f12fcb5f68be757c32f6f5eb0bd057952f135df8bb957672eb75d40ba257392e5b5c88b8b570b2dff5bd0b7456dd2da35b18c5a56baa9534a62843ce7698cb2952421c63288430842ffff8cba530e32cc6578cab194e328c64f8c9b192e324c6478c8b190e320c63f8c7b18ee31cc6378c6b18ce318c62f8c5b18ae314c6278c4b188e310c61f8c3b186e30cc6178c2b184e308c60f8c1b182e304c6078c0bfffe301c5a7276713be249c43787b70dfe191c2c784d7083e0d9c15781f7027e021bfe77f16fcbdf69be777c36f6fdeb1bd077956f13ddf9bb977676eb7dd41ba277396e5bdc89b8b770b6dffdbd1b7476dd6da3db19c65f6bae953ca63843ee76d8cba953421e632c8438843b51f6a3bfffda8cb5176a2ad44da88b50f6a1ad42da84b5076a0ad40da80b4ff69fad3eda7cb4f769ead3cda78b4ef69dad3ada74b4e769cad38da70b4df69bad36da6cb4d769aad34da68b4cf699ad32da64b4c7698ad74dabbffff6976d18da03b3ab669ecbcd94bb23b63bec60d893b0cb60dec04d7dbaf5b5dfeba8d723adeb5b1eb4cd66bac7b583eaf0d5b3ab0b555ea94d4fba99b527ea38d443a82b4f9e9dcd38ba6bb4cbe980d2d3c59f6a36924ca058382e5f589ca8f5416261b481487e5c54b8a93fffe2a2c5438a8314fe29ec53b8a7314de29ac5338a6314be296c52b8a53149e292c5238a43147e28ec51b8a33145e28ac5138a23143e286c50b8a13141e282c5038a0313fe27ec4fb89f313de27ac4f389e3196e2ffc5a3ffff13ae247c43387af0dee18fc2c384cf082e0d7c15381ef026e01fbfe37f0efcadf67be737c2ef6edeafbd03794ef12ddf7bb93766eeb6dd3fba23738ee5adc87b8b370aedfedbcfb7436dceda2db17c547697e90dc9d78326e53d885a8c7410660fc7fd87b7
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 25392 25896)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 25392 25896 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n101 := eval% (catRows 25392 (row 12 46 46 P) 101 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n101eq : catRows 25392 (row 12 46 46 P) 101 0 = block0n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block101n101 := eval% (catRows 25392 (row 12 46 46 P) 101 101)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block101n101eq : catRows 25392 (row 12 46 46 P) 101 101 = block101n101 := by decide +kernel
def block0n202 := block0n101 + (block101n101 <<< 2564592)
theorem block0n202eq : catRows 25392 (row 12 46 46 P) 202 0 = block0n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 0 block0n101 block101n101 block0n101eq block101n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block202n101 := eval% (catRows 25392 (row 12 46 46 P) 101 202)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block202n101eq : catRows 25392 (row 12 46 46 P) 101 202 = block202n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block303n101 := eval% (catRows 25392 (row 12 46 46 P) 101 303)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block303n101eq : catRows 25392 (row 12 46 46 P) 101 303 = block303n101 := by decide +kernel
def block202n202 := block202n101 + (block303n101 <<< 2564592)
theorem block202n202eq : catRows 25392 (row 12 46 46 P) 202 202 = block202n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 202 block202n101 block303n101 block202n101eq block303n101eq
def block0n404 := block0n202 + (block202n202 <<< 5129184)
theorem block0n404eq : catRows 25392 (row 12 46 46 P) 404 0 = block0n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 0 block0n202 block202n202 block0n202eq block202n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block404n101 := eval% (catRows 25392 (row 12 46 46 P) 101 404)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block404n101eq : catRows 25392 (row 12 46 46 P) 101 404 = block404n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block505n101 := eval% (catRows 25392 (row 12 46 46 P) 101 505)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block505n101eq : catRows 25392 (row 12 46 46 P) 101 505 = block505n101 := by decide +kernel
def block404n202 := block404n101 + (block505n101 <<< 2564592)
theorem block404n202eq : catRows 25392 (row 12 46 46 P) 202 404 = block404n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 404 block404n101 block505n101 block404n101eq block505n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block606n101 := eval% (catRows 25392 (row 12 46 46 P) 101 606)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block606n101eq : catRows 25392 (row 12 46 46 P) 101 606 = block606n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block707n102 := eval% (catRows 25392 (row 12 46 46 P) 102 707)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block707n102eq : catRows 25392 (row 12 46 46 P) 102 707 = block707n102 := by decide +kernel
def block606n203 := block606n101 + (block707n102 <<< 2564592)
theorem block606n203eq : catRows 25392 (row 12 46 46 P) 203 606 = block606n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 606 block606n101 block707n102 block606n101eq block707n102eq
def block404n405 := block404n202 + (block606n203 <<< 5129184)
theorem block404n405eq : catRows 25392 (row 12 46 46 P) 405 404 = block404n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 404 block404n202 block606n203 block404n202eq block606n203eq
def block0n809 := block0n404 + (block404n405 <<< 10258368)
theorem block0n809eq : catRows 25392 (row 12 46 46 P) 809 0 = block0n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 0 block0n404 block404n405 block0n404eq block404n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block809n101 := eval% (catRows 25392 (row 12 46 46 P) 101 809)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block809n101eq : catRows 25392 (row 12 46 46 P) 101 809 = block809n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block910n101 := eval% (catRows 25392 (row 12 46 46 P) 101 910)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block910n101eq : catRows 25392 (row 12 46 46 P) 101 910 = block910n101 := by decide +kernel
def block809n202 := block809n101 + (block910n101 <<< 2564592)
theorem block809n202eq : catRows 25392 (row 12 46 46 P) 202 809 = block809n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 809 block809n101 block910n101 block809n101eq block910n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1011n101 := eval% (catRows 25392 (row 12 46 46 P) 101 1011)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1011n101eq : catRows 25392 (row 12 46 46 P) 101 1011 = block1011n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1112n101 := eval% (catRows 25392 (row 12 46 46 P) 101 1112)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1112n101eq : catRows 25392 (row 12 46 46 P) 101 1112 = block1112n101 := by decide +kernel
def block1011n202 := block1011n101 + (block1112n101 <<< 2564592)
theorem block1011n202eq : catRows 25392 (row 12 46 46 P) 202 1011 = block1011n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 1011 block1011n101 block1112n101 block1011n101eq block1112n101eq
def block809n404 := block809n202 + (block1011n202 <<< 5129184)
theorem block809n404eq : catRows 25392 (row 12 46 46 P) 404 809 = block809n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 809 block809n202 block1011n202 block809n202eq block1011n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1213n101 := eval% (catRows 25392 (row 12 46 46 P) 101 1213)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1213n101eq : catRows 25392 (row 12 46 46 P) 101 1213 = block1213n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1314n101 := eval% (catRows 25392 (row 12 46 46 P) 101 1314)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1314n101eq : catRows 25392 (row 12 46 46 P) 101 1314 = block1314n101 := by decide +kernel
def block1213n202 := block1213n101 + (block1314n101 <<< 2564592)
theorem block1213n202eq : catRows 25392 (row 12 46 46 P) 202 1213 = block1213n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 1213 block1213n101 block1314n101 block1213n101eq block1314n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1415n101 := eval% (catRows 25392 (row 12 46 46 P) 101 1415)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1415n101eq : catRows 25392 (row 12 46 46 P) 101 1415 = block1415n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1516n102 := eval% (catRows 25392 (row 12 46 46 P) 102 1516)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1516n102eq : catRows 25392 (row 12 46 46 P) 102 1516 = block1516n102 := by decide +kernel
def block1415n203 := block1415n101 + (block1516n102 <<< 2564592)
theorem block1415n203eq : catRows 25392 (row 12 46 46 P) 203 1415 = block1415n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 1415 block1415n101 block1516n102 block1415n101eq block1516n102eq
def block1213n405 := block1213n202 + (block1415n203 <<< 5129184)
theorem block1213n405eq : catRows 25392 (row 12 46 46 P) 405 1213 = block1213n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 1213 block1213n202 block1415n203 block1213n202eq block1415n203eq
def block809n809 := block809n404 + (block1213n405 <<< 10258368)
theorem block809n809eq : catRows 25392 (row 12 46 46 P) 809 809 = block809n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 809 block809n404 block1213n405 block809n404eq block1213n405eq
def block0n1618 := block0n809 + (block809n809 <<< 20542128)
theorem block0n1618eq : catRows 25392 (row 12 46 46 P) 1618 0 = block0n1618 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 809 0 block0n809 block809n809 block0n809eq block809n809eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1618n101 := eval% (catRows 25392 (row 12 46 46 P) 101 1618)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1618n101eq : catRows 25392 (row 12 46 46 P) 101 1618 = block1618n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1719n101 := eval% (catRows 25392 (row 12 46 46 P) 101 1719)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1719n101eq : catRows 25392 (row 12 46 46 P) 101 1719 = block1719n101 := by decide +kernel
def block1618n202 := block1618n101 + (block1719n101 <<< 2564592)
theorem block1618n202eq : catRows 25392 (row 12 46 46 P) 202 1618 = block1618n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 1618 block1618n101 block1719n101 block1618n101eq block1719n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1820n101 := eval% (catRows 25392 (row 12 46 46 P) 101 1820)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1820n101eq : catRows 25392 (row 12 46 46 P) 101 1820 = block1820n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1921n101 := eval% (catRows 25392 (row 12 46 46 P) 101 1921)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1921n101eq : catRows 25392 (row 12 46 46 P) 101 1921 = block1921n101 := by decide +kernel
def block1820n202 := block1820n101 + (block1921n101 <<< 2564592)
theorem block1820n202eq : catRows 25392 (row 12 46 46 P) 202 1820 = block1820n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 1820 block1820n101 block1921n101 block1820n101eq block1921n101eq
def block1618n404 := block1618n202 + (block1820n202 <<< 5129184)
theorem block1618n404eq : catRows 25392 (row 12 46 46 P) 404 1618 = block1618n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 1618 block1618n202 block1820n202 block1618n202eq block1820n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2022n101 := eval% (catRows 25392 (row 12 46 46 P) 101 2022)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2022n101eq : catRows 25392 (row 12 46 46 P) 101 2022 = block2022n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2123n101 := eval% (catRows 25392 (row 12 46 46 P) 101 2123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2123n101eq : catRows 25392 (row 12 46 46 P) 101 2123 = block2123n101 := by decide +kernel
def block2022n202 := block2022n101 + (block2123n101 <<< 2564592)
theorem block2022n202eq : catRows 25392 (row 12 46 46 P) 202 2022 = block2022n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 2022 block2022n101 block2123n101 block2022n101eq block2123n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2224n101 := eval% (catRows 25392 (row 12 46 46 P) 101 2224)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2224n101eq : catRows 25392 (row 12 46 46 P) 101 2224 = block2224n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2325n102 := eval% (catRows 25392 (row 12 46 46 P) 102 2325)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2325n102eq : catRows 25392 (row 12 46 46 P) 102 2325 = block2325n102 := by decide +kernel
def block2224n203 := block2224n101 + (block2325n102 <<< 2564592)
theorem block2224n203eq : catRows 25392 (row 12 46 46 P) 203 2224 = block2224n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 2224 block2224n101 block2325n102 block2224n101eq block2325n102eq
def block2022n405 := block2022n202 + (block2224n203 <<< 5129184)
theorem block2022n405eq : catRows 25392 (row 12 46 46 P) 405 2022 = block2022n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 2022 block2022n202 block2224n203 block2022n202eq block2224n203eq
def block1618n809 := block1618n404 + (block2022n405 <<< 10258368)
theorem block1618n809eq : catRows 25392 (row 12 46 46 P) 809 1618 = block1618n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 1618 block1618n404 block2022n405 block1618n404eq block2022n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2427n101 := eval% (catRows 25392 (row 12 46 46 P) 101 2427)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2427n101eq : catRows 25392 (row 12 46 46 P) 101 2427 = block2427n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2528n101 := eval% (catRows 25392 (row 12 46 46 P) 101 2528)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2528n101eq : catRows 25392 (row 12 46 46 P) 101 2528 = block2528n101 := by decide +kernel
def block2427n202 := block2427n101 + (block2528n101 <<< 2564592)
theorem block2427n202eq : catRows 25392 (row 12 46 46 P) 202 2427 = block2427n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 2427 block2427n101 block2528n101 block2427n101eq block2528n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2629n101 := eval% (catRows 25392 (row 12 46 46 P) 101 2629)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2629n101eq : catRows 25392 (row 12 46 46 P) 101 2629 = block2629n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2730n102 := eval% (catRows 25392 (row 12 46 46 P) 102 2730)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2730n102eq : catRows 25392 (row 12 46 46 P) 102 2730 = block2730n102 := by decide +kernel
def block2629n203 := block2629n101 + (block2730n102 <<< 2564592)
theorem block2629n203eq : catRows 25392 (row 12 46 46 P) 203 2629 = block2629n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 2629 block2629n101 block2730n102 block2629n101eq block2730n102eq
def block2427n405 := block2427n202 + (block2629n203 <<< 5129184)
theorem block2427n405eq : catRows 25392 (row 12 46 46 P) 405 2427 = block2427n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 2427 block2427n202 block2629n203 block2427n202eq block2629n203eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2832n101 := eval% (catRows 25392 (row 12 46 46 P) 101 2832)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2832n101eq : catRows 25392 (row 12 46 46 P) 101 2832 = block2832n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2933n101 := eval% (catRows 25392 (row 12 46 46 P) 101 2933)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2933n101eq : catRows 25392 (row 12 46 46 P) 101 2933 = block2933n101 := by decide +kernel
def block2832n202 := block2832n101 + (block2933n101 <<< 2564592)
theorem block2832n202eq : catRows 25392 (row 12 46 46 P) 202 2832 = block2832n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 2832 block2832n101 block2933n101 block2832n101eq block2933n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3034n101 := eval% (catRows 25392 (row 12 46 46 P) 101 3034)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3034n101eq : catRows 25392 (row 12 46 46 P) 101 3034 = block3034n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3135n102 := eval% (catRows 25392 (row 12 46 46 P) 102 3135)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3135n102eq : catRows 25392 (row 12 46 46 P) 102 3135 = block3135n102 := by decide +kernel
def block3034n203 := block3034n101 + (block3135n102 <<< 2564592)
theorem block3034n203eq : catRows 25392 (row 12 46 46 P) 203 3034 = block3034n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 3034 block3034n101 block3135n102 block3034n101eq block3135n102eq
def block2832n405 := block2832n202 + (block3034n203 <<< 5129184)
theorem block2832n405eq : catRows 25392 (row 12 46 46 P) 405 2832 = block2832n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 2832 block2832n202 block3034n203 block2832n202eq block3034n203eq
def block2427n810 := block2427n405 + (block2832n405 <<< 10283760)
theorem block2427n810eq : catRows 25392 (row 12 46 46 P) 810 2427 = block2427n810 :=
  PivotSteps.join 25392 (row 12 46 46 P) 405 405 2427 block2427n405 block2832n405 block2427n405eq block2832n405eq
def block1618n1619 := block1618n809 + (block2427n810 <<< 20542128)
theorem block1618n1619eq : catRows 25392 (row 12 46 46 P) 1619 1618 = block1618n1619 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 810 1618 block1618n809 block2427n810 block1618n809eq block2427n810eq
def block0n3237 := block0n1618 + (block1618n1619 <<< 41084256)
theorem block0n3237eq : catRows 25392 (row 12 46 46 P) 3237 0 = block0n3237 :=
  PivotSteps.join 25392 (row 12 46 46 P) 1618 1619 0 block0n1618 block1618n1619 block0n1618eq block1618n1619eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3237n101 := eval% (catRows 25392 (row 12 46 46 P) 101 3237)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3237n101eq : catRows 25392 (row 12 46 46 P) 101 3237 = block3237n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3338n101 := eval% (catRows 25392 (row 12 46 46 P) 101 3338)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3338n101eq : catRows 25392 (row 12 46 46 P) 101 3338 = block3338n101 := by decide +kernel
def block3237n202 := block3237n101 + (block3338n101 <<< 2564592)
theorem block3237n202eq : catRows 25392 (row 12 46 46 P) 202 3237 = block3237n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 3237 block3237n101 block3338n101 block3237n101eq block3338n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3439n101 := eval% (catRows 25392 (row 12 46 46 P) 101 3439)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3439n101eq : catRows 25392 (row 12 46 46 P) 101 3439 = block3439n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3540n101 := eval% (catRows 25392 (row 12 46 46 P) 101 3540)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3540n101eq : catRows 25392 (row 12 46 46 P) 101 3540 = block3540n101 := by decide +kernel
def block3439n202 := block3439n101 + (block3540n101 <<< 2564592)
theorem block3439n202eq : catRows 25392 (row 12 46 46 P) 202 3439 = block3439n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 3439 block3439n101 block3540n101 block3439n101eq block3540n101eq
def block3237n404 := block3237n202 + (block3439n202 <<< 5129184)
theorem block3237n404eq : catRows 25392 (row 12 46 46 P) 404 3237 = block3237n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 3237 block3237n202 block3439n202 block3237n202eq block3439n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3641n101 := eval% (catRows 25392 (row 12 46 46 P) 101 3641)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3641n101eq : catRows 25392 (row 12 46 46 P) 101 3641 = block3641n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3742n101 := eval% (catRows 25392 (row 12 46 46 P) 101 3742)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3742n101eq : catRows 25392 (row 12 46 46 P) 101 3742 = block3742n101 := by decide +kernel
def block3641n202 := block3641n101 + (block3742n101 <<< 2564592)
theorem block3641n202eq : catRows 25392 (row 12 46 46 P) 202 3641 = block3641n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 3641 block3641n101 block3742n101 block3641n101eq block3742n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3843n101 := eval% (catRows 25392 (row 12 46 46 P) 101 3843)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3843n101eq : catRows 25392 (row 12 46 46 P) 101 3843 = block3843n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3944n102 := eval% (catRows 25392 (row 12 46 46 P) 102 3944)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3944n102eq : catRows 25392 (row 12 46 46 P) 102 3944 = block3944n102 := by decide +kernel
def block3843n203 := block3843n101 + (block3944n102 <<< 2564592)
theorem block3843n203eq : catRows 25392 (row 12 46 46 P) 203 3843 = block3843n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 3843 block3843n101 block3944n102 block3843n101eq block3944n102eq
def block3641n405 := block3641n202 + (block3843n203 <<< 5129184)
theorem block3641n405eq : catRows 25392 (row 12 46 46 P) 405 3641 = block3641n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 3641 block3641n202 block3843n203 block3641n202eq block3843n203eq
def block3237n809 := block3237n404 + (block3641n405 <<< 10258368)
theorem block3237n809eq : catRows 25392 (row 12 46 46 P) 809 3237 = block3237n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 3237 block3237n404 block3641n405 block3237n404eq block3641n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4046n101 := eval% (catRows 25392 (row 12 46 46 P) 101 4046)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4046n101eq : catRows 25392 (row 12 46 46 P) 101 4046 = block4046n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4147n101 := eval% (catRows 25392 (row 12 46 46 P) 101 4147)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4147n101eq : catRows 25392 (row 12 46 46 P) 101 4147 = block4147n101 := by decide +kernel
def block4046n202 := block4046n101 + (block4147n101 <<< 2564592)
theorem block4046n202eq : catRows 25392 (row 12 46 46 P) 202 4046 = block4046n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 4046 block4046n101 block4147n101 block4046n101eq block4147n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4248n101 := eval% (catRows 25392 (row 12 46 46 P) 101 4248)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4248n101eq : catRows 25392 (row 12 46 46 P) 101 4248 = block4248n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4349n101 := eval% (catRows 25392 (row 12 46 46 P) 101 4349)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4349n101eq : catRows 25392 (row 12 46 46 P) 101 4349 = block4349n101 := by decide +kernel
def block4248n202 := block4248n101 + (block4349n101 <<< 2564592)
theorem block4248n202eq : catRows 25392 (row 12 46 46 P) 202 4248 = block4248n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 4248 block4248n101 block4349n101 block4248n101eq block4349n101eq
def block4046n404 := block4046n202 + (block4248n202 <<< 5129184)
theorem block4046n404eq : catRows 25392 (row 12 46 46 P) 404 4046 = block4046n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 4046 block4046n202 block4248n202 block4046n202eq block4248n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4450n101 := eval% (catRows 25392 (row 12 46 46 P) 101 4450)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4450n101eq : catRows 25392 (row 12 46 46 P) 101 4450 = block4450n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4551n101 := eval% (catRows 25392 (row 12 46 46 P) 101 4551)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4551n101eq : catRows 25392 (row 12 46 46 P) 101 4551 = block4551n101 := by decide +kernel
def block4450n202 := block4450n101 + (block4551n101 <<< 2564592)
theorem block4450n202eq : catRows 25392 (row 12 46 46 P) 202 4450 = block4450n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 4450 block4450n101 block4551n101 block4450n101eq block4551n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4652n101 := eval% (catRows 25392 (row 12 46 46 P) 101 4652)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4652n101eq : catRows 25392 (row 12 46 46 P) 101 4652 = block4652n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4753n102 := eval% (catRows 25392 (row 12 46 46 P) 102 4753)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4753n102eq : catRows 25392 (row 12 46 46 P) 102 4753 = block4753n102 := by decide +kernel
def block4652n203 := block4652n101 + (block4753n102 <<< 2564592)
theorem block4652n203eq : catRows 25392 (row 12 46 46 P) 203 4652 = block4652n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 4652 block4652n101 block4753n102 block4652n101eq block4753n102eq
def block4450n405 := block4450n202 + (block4652n203 <<< 5129184)
theorem block4450n405eq : catRows 25392 (row 12 46 46 P) 405 4450 = block4450n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 4450 block4450n202 block4652n203 block4450n202eq block4652n203eq
def block4046n809 := block4046n404 + (block4450n405 <<< 10258368)
theorem block4046n809eq : catRows 25392 (row 12 46 46 P) 809 4046 = block4046n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 4046 block4046n404 block4450n405 block4046n404eq block4450n405eq
def block3237n1618 := block3237n809 + (block4046n809 <<< 20542128)
theorem block3237n1618eq : catRows 25392 (row 12 46 46 P) 1618 3237 = block3237n1618 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 809 3237 block3237n809 block4046n809 block3237n809eq block4046n809eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4855n101 := eval% (catRows 25392 (row 12 46 46 P) 101 4855)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4855n101eq : catRows 25392 (row 12 46 46 P) 101 4855 = block4855n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4956n101 := eval% (catRows 25392 (row 12 46 46 P) 101 4956)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4956n101eq : catRows 25392 (row 12 46 46 P) 101 4956 = block4956n101 := by decide +kernel
def block4855n202 := block4855n101 + (block4956n101 <<< 2564592)
theorem block4855n202eq : catRows 25392 (row 12 46 46 P) 202 4855 = block4855n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 4855 block4855n101 block4956n101 block4855n101eq block4956n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5057n101 := eval% (catRows 25392 (row 12 46 46 P) 101 5057)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5057n101eq : catRows 25392 (row 12 46 46 P) 101 5057 = block5057n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5158n101 := eval% (catRows 25392 (row 12 46 46 P) 101 5158)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5158n101eq : catRows 25392 (row 12 46 46 P) 101 5158 = block5158n101 := by decide +kernel
def block5057n202 := block5057n101 + (block5158n101 <<< 2564592)
theorem block5057n202eq : catRows 25392 (row 12 46 46 P) 202 5057 = block5057n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 5057 block5057n101 block5158n101 block5057n101eq block5158n101eq
def block4855n404 := block4855n202 + (block5057n202 <<< 5129184)
theorem block4855n404eq : catRows 25392 (row 12 46 46 P) 404 4855 = block4855n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 4855 block4855n202 block5057n202 block4855n202eq block5057n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5259n101 := eval% (catRows 25392 (row 12 46 46 P) 101 5259)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5259n101eq : catRows 25392 (row 12 46 46 P) 101 5259 = block5259n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5360n101 := eval% (catRows 25392 (row 12 46 46 P) 101 5360)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5360n101eq : catRows 25392 (row 12 46 46 P) 101 5360 = block5360n101 := by decide +kernel
def block5259n202 := block5259n101 + (block5360n101 <<< 2564592)
theorem block5259n202eq : catRows 25392 (row 12 46 46 P) 202 5259 = block5259n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 5259 block5259n101 block5360n101 block5259n101eq block5360n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5461n101 := eval% (catRows 25392 (row 12 46 46 P) 101 5461)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5461n101eq : catRows 25392 (row 12 46 46 P) 101 5461 = block5461n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5562n102 := eval% (catRows 25392 (row 12 46 46 P) 102 5562)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5562n102eq : catRows 25392 (row 12 46 46 P) 102 5562 = block5562n102 := by decide +kernel
def block5461n203 := block5461n101 + (block5562n102 <<< 2564592)
theorem block5461n203eq : catRows 25392 (row 12 46 46 P) 203 5461 = block5461n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 5461 block5461n101 block5562n102 block5461n101eq block5562n102eq
def block5259n405 := block5259n202 + (block5461n203 <<< 5129184)
theorem block5259n405eq : catRows 25392 (row 12 46 46 P) 405 5259 = block5259n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 5259 block5259n202 block5461n203 block5259n202eq block5461n203eq
def block4855n809 := block4855n404 + (block5259n405 <<< 10258368)
theorem block4855n809eq : catRows 25392 (row 12 46 46 P) 809 4855 = block4855n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 4855 block4855n404 block5259n405 block4855n404eq block5259n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5664n101 := eval% (catRows 25392 (row 12 46 46 P) 101 5664)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5664n101eq : catRows 25392 (row 12 46 46 P) 101 5664 = block5664n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5765n101 := eval% (catRows 25392 (row 12 46 46 P) 101 5765)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5765n101eq : catRows 25392 (row 12 46 46 P) 101 5765 = block5765n101 := by decide +kernel
def block5664n202 := block5664n101 + (block5765n101 <<< 2564592)
theorem block5664n202eq : catRows 25392 (row 12 46 46 P) 202 5664 = block5664n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 5664 block5664n101 block5765n101 block5664n101eq block5765n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5866n101 := eval% (catRows 25392 (row 12 46 46 P) 101 5866)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5866n101eq : catRows 25392 (row 12 46 46 P) 101 5866 = block5866n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5967n102 := eval% (catRows 25392 (row 12 46 46 P) 102 5967)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5967n102eq : catRows 25392 (row 12 46 46 P) 102 5967 = block5967n102 := by decide +kernel
def block5866n203 := block5866n101 + (block5967n102 <<< 2564592)
theorem block5866n203eq : catRows 25392 (row 12 46 46 P) 203 5866 = block5866n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 5866 block5866n101 block5967n102 block5866n101eq block5967n102eq
def block5664n405 := block5664n202 + (block5866n203 <<< 5129184)
theorem block5664n405eq : catRows 25392 (row 12 46 46 P) 405 5664 = block5664n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 5664 block5664n202 block5866n203 block5664n202eq block5866n203eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6069n101 := eval% (catRows 25392 (row 12 46 46 P) 101 6069)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6069n101eq : catRows 25392 (row 12 46 46 P) 101 6069 = block6069n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6170n101 := eval% (catRows 25392 (row 12 46 46 P) 101 6170)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6170n101eq : catRows 25392 (row 12 46 46 P) 101 6170 = block6170n101 := by decide +kernel
def block6069n202 := block6069n101 + (block6170n101 <<< 2564592)
theorem block6069n202eq : catRows 25392 (row 12 46 46 P) 202 6069 = block6069n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 6069 block6069n101 block6170n101 block6069n101eq block6170n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6271n101 := eval% (catRows 25392 (row 12 46 46 P) 101 6271)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6271n101eq : catRows 25392 (row 12 46 46 P) 101 6271 = block6271n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6372n102 := eval% (catRows 25392 (row 12 46 46 P) 102 6372)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6372n102eq : catRows 25392 (row 12 46 46 P) 102 6372 = block6372n102 := by decide +kernel
def block6271n203 := block6271n101 + (block6372n102 <<< 2564592)
theorem block6271n203eq : catRows 25392 (row 12 46 46 P) 203 6271 = block6271n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 6271 block6271n101 block6372n102 block6271n101eq block6372n102eq
def block6069n405 := block6069n202 + (block6271n203 <<< 5129184)
theorem block6069n405eq : catRows 25392 (row 12 46 46 P) 405 6069 = block6069n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 6069 block6069n202 block6271n203 block6069n202eq block6271n203eq
def block5664n810 := block5664n405 + (block6069n405 <<< 10283760)
theorem block5664n810eq : catRows 25392 (row 12 46 46 P) 810 5664 = block5664n810 :=
  PivotSteps.join 25392 (row 12 46 46 P) 405 405 5664 block5664n405 block6069n405 block5664n405eq block6069n405eq
def block4855n1619 := block4855n809 + (block5664n810 <<< 20542128)
theorem block4855n1619eq : catRows 25392 (row 12 46 46 P) 1619 4855 = block4855n1619 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 810 4855 block4855n809 block5664n810 block4855n809eq block5664n810eq
def block3237n3237 := block3237n1618 + (block4855n1619 <<< 41084256)
theorem block3237n3237eq : catRows 25392 (row 12 46 46 P) 3237 3237 = block3237n3237 :=
  PivotSteps.join 25392 (row 12 46 46 P) 1618 1619 3237 block3237n1618 block4855n1619 block3237n1618eq block4855n1619eq
def block0n6474 := block0n3237 + (block3237n3237 <<< 82193904)
theorem block0n6474eq : catRows 25392 (row 12 46 46 P) 6474 0 = block0n6474 :=
  PivotSteps.join 25392 (row 12 46 46 P) 3237 3237 0 block0n3237 block3237n3237 block0n3237eq block3237n3237eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6474n101 := eval% (catRows 25392 (row 12 46 46 P) 101 6474)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6474n101eq : catRows 25392 (row 12 46 46 P) 101 6474 = block6474n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6575n101 := eval% (catRows 25392 (row 12 46 46 P) 101 6575)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6575n101eq : catRows 25392 (row 12 46 46 P) 101 6575 = block6575n101 := by decide +kernel
def block6474n202 := block6474n101 + (block6575n101 <<< 2564592)
theorem block6474n202eq : catRows 25392 (row 12 46 46 P) 202 6474 = block6474n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 6474 block6474n101 block6575n101 block6474n101eq block6575n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6676n101 := eval% (catRows 25392 (row 12 46 46 P) 101 6676)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6676n101eq : catRows 25392 (row 12 46 46 P) 101 6676 = block6676n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6777n101 := eval% (catRows 25392 (row 12 46 46 P) 101 6777)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6777n101eq : catRows 25392 (row 12 46 46 P) 101 6777 = block6777n101 := by decide +kernel
def block6676n202 := block6676n101 + (block6777n101 <<< 2564592)
theorem block6676n202eq : catRows 25392 (row 12 46 46 P) 202 6676 = block6676n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 6676 block6676n101 block6777n101 block6676n101eq block6777n101eq
def block6474n404 := block6474n202 + (block6676n202 <<< 5129184)
theorem block6474n404eq : catRows 25392 (row 12 46 46 P) 404 6474 = block6474n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 6474 block6474n202 block6676n202 block6474n202eq block6676n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6878n101 := eval% (catRows 25392 (row 12 46 46 P) 101 6878)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6878n101eq : catRows 25392 (row 12 46 46 P) 101 6878 = block6878n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6979n101 := eval% (catRows 25392 (row 12 46 46 P) 101 6979)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6979n101eq : catRows 25392 (row 12 46 46 P) 101 6979 = block6979n101 := by decide +kernel
def block6878n202 := block6878n101 + (block6979n101 <<< 2564592)
theorem block6878n202eq : catRows 25392 (row 12 46 46 P) 202 6878 = block6878n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 6878 block6878n101 block6979n101 block6878n101eq block6979n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7080n101 := eval% (catRows 25392 (row 12 46 46 P) 101 7080)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7080n101eq : catRows 25392 (row 12 46 46 P) 101 7080 = block7080n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7181n102 := eval% (catRows 25392 (row 12 46 46 P) 102 7181)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7181n102eq : catRows 25392 (row 12 46 46 P) 102 7181 = block7181n102 := by decide +kernel
def block7080n203 := block7080n101 + (block7181n102 <<< 2564592)
theorem block7080n203eq : catRows 25392 (row 12 46 46 P) 203 7080 = block7080n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 7080 block7080n101 block7181n102 block7080n101eq block7181n102eq
def block6878n405 := block6878n202 + (block7080n203 <<< 5129184)
theorem block6878n405eq : catRows 25392 (row 12 46 46 P) 405 6878 = block6878n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 6878 block6878n202 block7080n203 block6878n202eq block7080n203eq
def block6474n809 := block6474n404 + (block6878n405 <<< 10258368)
theorem block6474n809eq : catRows 25392 (row 12 46 46 P) 809 6474 = block6474n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 6474 block6474n404 block6878n405 block6474n404eq block6878n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7283n101 := eval% (catRows 25392 (row 12 46 46 P) 101 7283)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7283n101eq : catRows 25392 (row 12 46 46 P) 101 7283 = block7283n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7384n101 := eval% (catRows 25392 (row 12 46 46 P) 101 7384)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7384n101eq : catRows 25392 (row 12 46 46 P) 101 7384 = block7384n101 := by decide +kernel
def block7283n202 := block7283n101 + (block7384n101 <<< 2564592)
theorem block7283n202eq : catRows 25392 (row 12 46 46 P) 202 7283 = block7283n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 7283 block7283n101 block7384n101 block7283n101eq block7384n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7485n101 := eval% (catRows 25392 (row 12 46 46 P) 101 7485)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7485n101eq : catRows 25392 (row 12 46 46 P) 101 7485 = block7485n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7586n101 := eval% (catRows 25392 (row 12 46 46 P) 101 7586)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7586n101eq : catRows 25392 (row 12 46 46 P) 101 7586 = block7586n101 := by decide +kernel
def block7485n202 := block7485n101 + (block7586n101 <<< 2564592)
theorem block7485n202eq : catRows 25392 (row 12 46 46 P) 202 7485 = block7485n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 7485 block7485n101 block7586n101 block7485n101eq block7586n101eq
def block7283n404 := block7283n202 + (block7485n202 <<< 5129184)
theorem block7283n404eq : catRows 25392 (row 12 46 46 P) 404 7283 = block7283n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 7283 block7283n202 block7485n202 block7283n202eq block7485n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7687n101 := eval% (catRows 25392 (row 12 46 46 P) 101 7687)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7687n101eq : catRows 25392 (row 12 46 46 P) 101 7687 = block7687n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7788n101 := eval% (catRows 25392 (row 12 46 46 P) 101 7788)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7788n101eq : catRows 25392 (row 12 46 46 P) 101 7788 = block7788n101 := by decide +kernel
def block7687n202 := block7687n101 + (block7788n101 <<< 2564592)
theorem block7687n202eq : catRows 25392 (row 12 46 46 P) 202 7687 = block7687n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 7687 block7687n101 block7788n101 block7687n101eq block7788n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7889n101 := eval% (catRows 25392 (row 12 46 46 P) 101 7889)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7889n101eq : catRows 25392 (row 12 46 46 P) 101 7889 = block7889n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7990n102 := eval% (catRows 25392 (row 12 46 46 P) 102 7990)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7990n102eq : catRows 25392 (row 12 46 46 P) 102 7990 = block7990n102 := by decide +kernel
def block7889n203 := block7889n101 + (block7990n102 <<< 2564592)
theorem block7889n203eq : catRows 25392 (row 12 46 46 P) 203 7889 = block7889n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 7889 block7889n101 block7990n102 block7889n101eq block7990n102eq
def block7687n405 := block7687n202 + (block7889n203 <<< 5129184)
theorem block7687n405eq : catRows 25392 (row 12 46 46 P) 405 7687 = block7687n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 7687 block7687n202 block7889n203 block7687n202eq block7889n203eq
def block7283n809 := block7283n404 + (block7687n405 <<< 10258368)
theorem block7283n809eq : catRows 25392 (row 12 46 46 P) 809 7283 = block7283n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 7283 block7283n404 block7687n405 block7283n404eq block7687n405eq
def block6474n1618 := block6474n809 + (block7283n809 <<< 20542128)
theorem block6474n1618eq : catRows 25392 (row 12 46 46 P) 1618 6474 = block6474n1618 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 809 6474 block6474n809 block7283n809 block6474n809eq block7283n809eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8092n101 := eval% (catRows 25392 (row 12 46 46 P) 101 8092)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8092n101eq : catRows 25392 (row 12 46 46 P) 101 8092 = block8092n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8193n101 := eval% (catRows 25392 (row 12 46 46 P) 101 8193)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8193n101eq : catRows 25392 (row 12 46 46 P) 101 8193 = block8193n101 := by decide +kernel
def block8092n202 := block8092n101 + (block8193n101 <<< 2564592)
theorem block8092n202eq : catRows 25392 (row 12 46 46 P) 202 8092 = block8092n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 8092 block8092n101 block8193n101 block8092n101eq block8193n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8294n101 := eval% (catRows 25392 (row 12 46 46 P) 101 8294)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8294n101eq : catRows 25392 (row 12 46 46 P) 101 8294 = block8294n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8395n101 := eval% (catRows 25392 (row 12 46 46 P) 101 8395)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8395n101eq : catRows 25392 (row 12 46 46 P) 101 8395 = block8395n101 := by decide +kernel
def block8294n202 := block8294n101 + (block8395n101 <<< 2564592)
theorem block8294n202eq : catRows 25392 (row 12 46 46 P) 202 8294 = block8294n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 8294 block8294n101 block8395n101 block8294n101eq block8395n101eq
def block8092n404 := block8092n202 + (block8294n202 <<< 5129184)
theorem block8092n404eq : catRows 25392 (row 12 46 46 P) 404 8092 = block8092n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 8092 block8092n202 block8294n202 block8092n202eq block8294n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8496n101 := eval% (catRows 25392 (row 12 46 46 P) 101 8496)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8496n101eq : catRows 25392 (row 12 46 46 P) 101 8496 = block8496n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8597n101 := eval% (catRows 25392 (row 12 46 46 P) 101 8597)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8597n101eq : catRows 25392 (row 12 46 46 P) 101 8597 = block8597n101 := by decide +kernel
def block8496n202 := block8496n101 + (block8597n101 <<< 2564592)
theorem block8496n202eq : catRows 25392 (row 12 46 46 P) 202 8496 = block8496n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 8496 block8496n101 block8597n101 block8496n101eq block8597n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8698n101 := eval% (catRows 25392 (row 12 46 46 P) 101 8698)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8698n101eq : catRows 25392 (row 12 46 46 P) 101 8698 = block8698n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8799n102 := eval% (catRows 25392 (row 12 46 46 P) 102 8799)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8799n102eq : catRows 25392 (row 12 46 46 P) 102 8799 = block8799n102 := by decide +kernel
def block8698n203 := block8698n101 + (block8799n102 <<< 2564592)
theorem block8698n203eq : catRows 25392 (row 12 46 46 P) 203 8698 = block8698n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 8698 block8698n101 block8799n102 block8698n101eq block8799n102eq
def block8496n405 := block8496n202 + (block8698n203 <<< 5129184)
theorem block8496n405eq : catRows 25392 (row 12 46 46 P) 405 8496 = block8496n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 8496 block8496n202 block8698n203 block8496n202eq block8698n203eq
def block8092n809 := block8092n404 + (block8496n405 <<< 10258368)
theorem block8092n809eq : catRows 25392 (row 12 46 46 P) 809 8092 = block8092n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 8092 block8092n404 block8496n405 block8092n404eq block8496n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8901n101 := eval% (catRows 25392 (row 12 46 46 P) 101 8901)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8901n101eq : catRows 25392 (row 12 46 46 P) 101 8901 = block8901n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9002n101 := eval% (catRows 25392 (row 12 46 46 P) 101 9002)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9002n101eq : catRows 25392 (row 12 46 46 P) 101 9002 = block9002n101 := by decide +kernel
def block8901n202 := block8901n101 + (block9002n101 <<< 2564592)
theorem block8901n202eq : catRows 25392 (row 12 46 46 P) 202 8901 = block8901n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 8901 block8901n101 block9002n101 block8901n101eq block9002n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9103n101 := eval% (catRows 25392 (row 12 46 46 P) 101 9103)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9103n101eq : catRows 25392 (row 12 46 46 P) 101 9103 = block9103n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9204n102 := eval% (catRows 25392 (row 12 46 46 P) 102 9204)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9204n102eq : catRows 25392 (row 12 46 46 P) 102 9204 = block9204n102 := by decide +kernel
def block9103n203 := block9103n101 + (block9204n102 <<< 2564592)
theorem block9103n203eq : catRows 25392 (row 12 46 46 P) 203 9103 = block9103n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 9103 block9103n101 block9204n102 block9103n101eq block9204n102eq
def block8901n405 := block8901n202 + (block9103n203 <<< 5129184)
theorem block8901n405eq : catRows 25392 (row 12 46 46 P) 405 8901 = block8901n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 8901 block8901n202 block9103n203 block8901n202eq block9103n203eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9306n101 := eval% (catRows 25392 (row 12 46 46 P) 101 9306)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9306n101eq : catRows 25392 (row 12 46 46 P) 101 9306 = block9306n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9407n101 := eval% (catRows 25392 (row 12 46 46 P) 101 9407)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9407n101eq : catRows 25392 (row 12 46 46 P) 101 9407 = block9407n101 := by decide +kernel
def block9306n202 := block9306n101 + (block9407n101 <<< 2564592)
theorem block9306n202eq : catRows 25392 (row 12 46 46 P) 202 9306 = block9306n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 9306 block9306n101 block9407n101 block9306n101eq block9407n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9508n101 := eval% (catRows 25392 (row 12 46 46 P) 101 9508)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9508n101eq : catRows 25392 (row 12 46 46 P) 101 9508 = block9508n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9609n102 := eval% (catRows 25392 (row 12 46 46 P) 102 9609)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9609n102eq : catRows 25392 (row 12 46 46 P) 102 9609 = block9609n102 := by decide +kernel
def block9508n203 := block9508n101 + (block9609n102 <<< 2564592)
theorem block9508n203eq : catRows 25392 (row 12 46 46 P) 203 9508 = block9508n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 9508 block9508n101 block9609n102 block9508n101eq block9609n102eq
def block9306n405 := block9306n202 + (block9508n203 <<< 5129184)
theorem block9306n405eq : catRows 25392 (row 12 46 46 P) 405 9306 = block9306n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 9306 block9306n202 block9508n203 block9306n202eq block9508n203eq
def block8901n810 := block8901n405 + (block9306n405 <<< 10283760)
theorem block8901n810eq : catRows 25392 (row 12 46 46 P) 810 8901 = block8901n810 :=
  PivotSteps.join 25392 (row 12 46 46 P) 405 405 8901 block8901n405 block9306n405 block8901n405eq block9306n405eq
def block8092n1619 := block8092n809 + (block8901n810 <<< 20542128)
theorem block8092n1619eq : catRows 25392 (row 12 46 46 P) 1619 8092 = block8092n1619 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 810 8092 block8092n809 block8901n810 block8092n809eq block8901n810eq
def block6474n3237 := block6474n1618 + (block8092n1619 <<< 41084256)
theorem block6474n3237eq : catRows 25392 (row 12 46 46 P) 3237 6474 = block6474n3237 :=
  PivotSteps.join 25392 (row 12 46 46 P) 1618 1619 6474 block6474n1618 block8092n1619 block6474n1618eq block8092n1619eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9711n101 := eval% (catRows 25392 (row 12 46 46 P) 101 9711)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9711n101eq : catRows 25392 (row 12 46 46 P) 101 9711 = block9711n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9812n101 := eval% (catRows 25392 (row 12 46 46 P) 101 9812)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9812n101eq : catRows 25392 (row 12 46 46 P) 101 9812 = block9812n101 := by decide +kernel
def block9711n202 := block9711n101 + (block9812n101 <<< 2564592)
theorem block9711n202eq : catRows 25392 (row 12 46 46 P) 202 9711 = block9711n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 9711 block9711n101 block9812n101 block9711n101eq block9812n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9913n101 := eval% (catRows 25392 (row 12 46 46 P) 101 9913)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9913n101eq : catRows 25392 (row 12 46 46 P) 101 9913 = block9913n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10014n101 := eval% (catRows 25392 (row 12 46 46 P) 101 10014)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10014n101eq : catRows 25392 (row 12 46 46 P) 101 10014 = block10014n101 := by decide +kernel
def block9913n202 := block9913n101 + (block10014n101 <<< 2564592)
theorem block9913n202eq : catRows 25392 (row 12 46 46 P) 202 9913 = block9913n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 9913 block9913n101 block10014n101 block9913n101eq block10014n101eq
def block9711n404 := block9711n202 + (block9913n202 <<< 5129184)
theorem block9711n404eq : catRows 25392 (row 12 46 46 P) 404 9711 = block9711n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 9711 block9711n202 block9913n202 block9711n202eq block9913n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10115n101 := eval% (catRows 25392 (row 12 46 46 P) 101 10115)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10115n101eq : catRows 25392 (row 12 46 46 P) 101 10115 = block10115n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10216n101 := eval% (catRows 25392 (row 12 46 46 P) 101 10216)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10216n101eq : catRows 25392 (row 12 46 46 P) 101 10216 = block10216n101 := by decide +kernel
def block10115n202 := block10115n101 + (block10216n101 <<< 2564592)
theorem block10115n202eq : catRows 25392 (row 12 46 46 P) 202 10115 = block10115n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 10115 block10115n101 block10216n101 block10115n101eq block10216n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10317n101 := eval% (catRows 25392 (row 12 46 46 P) 101 10317)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10317n101eq : catRows 25392 (row 12 46 46 P) 101 10317 = block10317n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10418n102 := eval% (catRows 25392 (row 12 46 46 P) 102 10418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10418n102eq : catRows 25392 (row 12 46 46 P) 102 10418 = block10418n102 := by decide +kernel
def block10317n203 := block10317n101 + (block10418n102 <<< 2564592)
theorem block10317n203eq : catRows 25392 (row 12 46 46 P) 203 10317 = block10317n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 10317 block10317n101 block10418n102 block10317n101eq block10418n102eq
def block10115n405 := block10115n202 + (block10317n203 <<< 5129184)
theorem block10115n405eq : catRows 25392 (row 12 46 46 P) 405 10115 = block10115n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 10115 block10115n202 block10317n203 block10115n202eq block10317n203eq
def block9711n809 := block9711n404 + (block10115n405 <<< 10258368)
theorem block9711n809eq : catRows 25392 (row 12 46 46 P) 809 9711 = block9711n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 9711 block9711n404 block10115n405 block9711n404eq block10115n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10520n101 := eval% (catRows 25392 (row 12 46 46 P) 101 10520)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10520n101eq : catRows 25392 (row 12 46 46 P) 101 10520 = block10520n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10621n101 := eval% (catRows 25392 (row 12 46 46 P) 101 10621)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10621n101eq : catRows 25392 (row 12 46 46 P) 101 10621 = block10621n101 := by decide +kernel
def block10520n202 := block10520n101 + (block10621n101 <<< 2564592)
theorem block10520n202eq : catRows 25392 (row 12 46 46 P) 202 10520 = block10520n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 10520 block10520n101 block10621n101 block10520n101eq block10621n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10722n101 := eval% (catRows 25392 (row 12 46 46 P) 101 10722)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10722n101eq : catRows 25392 (row 12 46 46 P) 101 10722 = block10722n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10823n101 := eval% (catRows 25392 (row 12 46 46 P) 101 10823)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10823n101eq : catRows 25392 (row 12 46 46 P) 101 10823 = block10823n101 := by decide +kernel
def block10722n202 := block10722n101 + (block10823n101 <<< 2564592)
theorem block10722n202eq : catRows 25392 (row 12 46 46 P) 202 10722 = block10722n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 10722 block10722n101 block10823n101 block10722n101eq block10823n101eq
def block10520n404 := block10520n202 + (block10722n202 <<< 5129184)
theorem block10520n404eq : catRows 25392 (row 12 46 46 P) 404 10520 = block10520n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 10520 block10520n202 block10722n202 block10520n202eq block10722n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10924n101 := eval% (catRows 25392 (row 12 46 46 P) 101 10924)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10924n101eq : catRows 25392 (row 12 46 46 P) 101 10924 = block10924n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11025n101 := eval% (catRows 25392 (row 12 46 46 P) 101 11025)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11025n101eq : catRows 25392 (row 12 46 46 P) 101 11025 = block11025n101 := by decide +kernel
def block10924n202 := block10924n101 + (block11025n101 <<< 2564592)
theorem block10924n202eq : catRows 25392 (row 12 46 46 P) 202 10924 = block10924n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 10924 block10924n101 block11025n101 block10924n101eq block11025n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11126n101 := eval% (catRows 25392 (row 12 46 46 P) 101 11126)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11126n101eq : catRows 25392 (row 12 46 46 P) 101 11126 = block11126n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11227n102 := eval% (catRows 25392 (row 12 46 46 P) 102 11227)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11227n102eq : catRows 25392 (row 12 46 46 P) 102 11227 = block11227n102 := by decide +kernel
def block11126n203 := block11126n101 + (block11227n102 <<< 2564592)
theorem block11126n203eq : catRows 25392 (row 12 46 46 P) 203 11126 = block11126n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 11126 block11126n101 block11227n102 block11126n101eq block11227n102eq
def block10924n405 := block10924n202 + (block11126n203 <<< 5129184)
theorem block10924n405eq : catRows 25392 (row 12 46 46 P) 405 10924 = block10924n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 10924 block10924n202 block11126n203 block10924n202eq block11126n203eq
def block10520n809 := block10520n404 + (block10924n405 <<< 10258368)
theorem block10520n809eq : catRows 25392 (row 12 46 46 P) 809 10520 = block10520n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 10520 block10520n404 block10924n405 block10520n404eq block10924n405eq
def block9711n1618 := block9711n809 + (block10520n809 <<< 20542128)
theorem block9711n1618eq : catRows 25392 (row 12 46 46 P) 1618 9711 = block9711n1618 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 809 9711 block9711n809 block10520n809 block9711n809eq block10520n809eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11329n101 := eval% (catRows 25392 (row 12 46 46 P) 101 11329)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11329n101eq : catRows 25392 (row 12 46 46 P) 101 11329 = block11329n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11430n101 := eval% (catRows 25392 (row 12 46 46 P) 101 11430)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11430n101eq : catRows 25392 (row 12 46 46 P) 101 11430 = block11430n101 := by decide +kernel
def block11329n202 := block11329n101 + (block11430n101 <<< 2564592)
theorem block11329n202eq : catRows 25392 (row 12 46 46 P) 202 11329 = block11329n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 11329 block11329n101 block11430n101 block11329n101eq block11430n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11531n101 := eval% (catRows 25392 (row 12 46 46 P) 101 11531)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11531n101eq : catRows 25392 (row 12 46 46 P) 101 11531 = block11531n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11632n101 := eval% (catRows 25392 (row 12 46 46 P) 101 11632)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11632n101eq : catRows 25392 (row 12 46 46 P) 101 11632 = block11632n101 := by decide +kernel
def block11531n202 := block11531n101 + (block11632n101 <<< 2564592)
theorem block11531n202eq : catRows 25392 (row 12 46 46 P) 202 11531 = block11531n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 11531 block11531n101 block11632n101 block11531n101eq block11632n101eq
def block11329n404 := block11329n202 + (block11531n202 <<< 5129184)
theorem block11329n404eq : catRows 25392 (row 12 46 46 P) 404 11329 = block11329n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 11329 block11329n202 block11531n202 block11329n202eq block11531n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11733n101 := eval% (catRows 25392 (row 12 46 46 P) 101 11733)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11733n101eq : catRows 25392 (row 12 46 46 P) 101 11733 = block11733n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11834n101 := eval% (catRows 25392 (row 12 46 46 P) 101 11834)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11834n101eq : catRows 25392 (row 12 46 46 P) 101 11834 = block11834n101 := by decide +kernel
def block11733n202 := block11733n101 + (block11834n101 <<< 2564592)
theorem block11733n202eq : catRows 25392 (row 12 46 46 P) 202 11733 = block11733n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 11733 block11733n101 block11834n101 block11733n101eq block11834n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11935n101 := eval% (catRows 25392 (row 12 46 46 P) 101 11935)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11935n101eq : catRows 25392 (row 12 46 46 P) 101 11935 = block11935n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12036n102 := eval% (catRows 25392 (row 12 46 46 P) 102 12036)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12036n102eq : catRows 25392 (row 12 46 46 P) 102 12036 = block12036n102 := by decide +kernel
def block11935n203 := block11935n101 + (block12036n102 <<< 2564592)
theorem block11935n203eq : catRows 25392 (row 12 46 46 P) 203 11935 = block11935n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 11935 block11935n101 block12036n102 block11935n101eq block12036n102eq
def block11733n405 := block11733n202 + (block11935n203 <<< 5129184)
theorem block11733n405eq : catRows 25392 (row 12 46 46 P) 405 11733 = block11733n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 11733 block11733n202 block11935n203 block11733n202eq block11935n203eq
def block11329n809 := block11329n404 + (block11733n405 <<< 10258368)
theorem block11329n809eq : catRows 25392 (row 12 46 46 P) 809 11329 = block11329n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 11329 block11329n404 block11733n405 block11329n404eq block11733n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12138n101 := eval% (catRows 25392 (row 12 46 46 P) 101 12138)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12138n101eq : catRows 25392 (row 12 46 46 P) 101 12138 = block12138n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12239n101 := eval% (catRows 25392 (row 12 46 46 P) 101 12239)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12239n101eq : catRows 25392 (row 12 46 46 P) 101 12239 = block12239n101 := by decide +kernel
def block12138n202 := block12138n101 + (block12239n101 <<< 2564592)
theorem block12138n202eq : catRows 25392 (row 12 46 46 P) 202 12138 = block12138n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 12138 block12138n101 block12239n101 block12138n101eq block12239n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12340n101 := eval% (catRows 25392 (row 12 46 46 P) 101 12340)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12340n101eq : catRows 25392 (row 12 46 46 P) 101 12340 = block12340n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12441n102 := eval% (catRows 25392 (row 12 46 46 P) 102 12441)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12441n102eq : catRows 25392 (row 12 46 46 P) 102 12441 = block12441n102 := by decide +kernel
def block12340n203 := block12340n101 + (block12441n102 <<< 2564592)
theorem block12340n203eq : catRows 25392 (row 12 46 46 P) 203 12340 = block12340n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 12340 block12340n101 block12441n102 block12340n101eq block12441n102eq
def block12138n405 := block12138n202 + (block12340n203 <<< 5129184)
theorem block12138n405eq : catRows 25392 (row 12 46 46 P) 405 12138 = block12138n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 12138 block12138n202 block12340n203 block12138n202eq block12340n203eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12543n101 := eval% (catRows 25392 (row 12 46 46 P) 101 12543)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12543n101eq : catRows 25392 (row 12 46 46 P) 101 12543 = block12543n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12644n101 := eval% (catRows 25392 (row 12 46 46 P) 101 12644)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12644n101eq : catRows 25392 (row 12 46 46 P) 101 12644 = block12644n101 := by decide +kernel
def block12543n202 := block12543n101 + (block12644n101 <<< 2564592)
theorem block12543n202eq : catRows 25392 (row 12 46 46 P) 202 12543 = block12543n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 12543 block12543n101 block12644n101 block12543n101eq block12644n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12745n101 := eval% (catRows 25392 (row 12 46 46 P) 101 12745)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12745n101eq : catRows 25392 (row 12 46 46 P) 101 12745 = block12745n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12846n102 := eval% (catRows 25392 (row 12 46 46 P) 102 12846)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12846n102eq : catRows 25392 (row 12 46 46 P) 102 12846 = block12846n102 := by decide +kernel
def block12745n203 := block12745n101 + (block12846n102 <<< 2564592)
theorem block12745n203eq : catRows 25392 (row 12 46 46 P) 203 12745 = block12745n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 12745 block12745n101 block12846n102 block12745n101eq block12846n102eq
def block12543n405 := block12543n202 + (block12745n203 <<< 5129184)
theorem block12543n405eq : catRows 25392 (row 12 46 46 P) 405 12543 = block12543n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 12543 block12543n202 block12745n203 block12543n202eq block12745n203eq
def block12138n810 := block12138n405 + (block12543n405 <<< 10283760)
theorem block12138n810eq : catRows 25392 (row 12 46 46 P) 810 12138 = block12138n810 :=
  PivotSteps.join 25392 (row 12 46 46 P) 405 405 12138 block12138n405 block12543n405 block12138n405eq block12543n405eq
def block11329n1619 := block11329n809 + (block12138n810 <<< 20542128)
theorem block11329n1619eq : catRows 25392 (row 12 46 46 P) 1619 11329 = block11329n1619 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 810 11329 block11329n809 block12138n810 block11329n809eq block12138n810eq
def block9711n3237 := block9711n1618 + (block11329n1619 <<< 41084256)
theorem block9711n3237eq : catRows 25392 (row 12 46 46 P) 3237 9711 = block9711n3237 :=
  PivotSteps.join 25392 (row 12 46 46 P) 1618 1619 9711 block9711n1618 block11329n1619 block9711n1618eq block11329n1619eq
def block6474n6474 := block6474n3237 + (block9711n3237 <<< 82193904)
theorem block6474n6474eq : catRows 25392 (row 12 46 46 P) 6474 6474 = block6474n6474 :=
  PivotSteps.join 25392 (row 12 46 46 P) 3237 3237 6474 block6474n3237 block9711n3237 block6474n3237eq block9711n3237eq
def block0n12948 := block0n6474 + (block6474n6474 <<< 164387808)
theorem block0n12948eq : catRows 25392 (row 12 46 46 P) 12948 0 = block0n12948 :=
  PivotSteps.join 25392 (row 12 46 46 P) 6474 6474 0 block0n6474 block6474n6474 block0n6474eq block6474n6474eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12948n101 := eval% (catRows 25392 (row 12 46 46 P) 101 12948)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12948n101eq : catRows 25392 (row 12 46 46 P) 101 12948 = block12948n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13049n101 := eval% (catRows 25392 (row 12 46 46 P) 101 13049)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13049n101eq : catRows 25392 (row 12 46 46 P) 101 13049 = block13049n101 := by decide +kernel
def block12948n202 := block12948n101 + (block13049n101 <<< 2564592)
theorem block12948n202eq : catRows 25392 (row 12 46 46 P) 202 12948 = block12948n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 12948 block12948n101 block13049n101 block12948n101eq block13049n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13150n101 := eval% (catRows 25392 (row 12 46 46 P) 101 13150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13150n101eq : catRows 25392 (row 12 46 46 P) 101 13150 = block13150n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13251n101 := eval% (catRows 25392 (row 12 46 46 P) 101 13251)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13251n101eq : catRows 25392 (row 12 46 46 P) 101 13251 = block13251n101 := by decide +kernel
def block13150n202 := block13150n101 + (block13251n101 <<< 2564592)
theorem block13150n202eq : catRows 25392 (row 12 46 46 P) 202 13150 = block13150n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 13150 block13150n101 block13251n101 block13150n101eq block13251n101eq
def block12948n404 := block12948n202 + (block13150n202 <<< 5129184)
theorem block12948n404eq : catRows 25392 (row 12 46 46 P) 404 12948 = block12948n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 12948 block12948n202 block13150n202 block12948n202eq block13150n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13352n101 := eval% (catRows 25392 (row 12 46 46 P) 101 13352)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13352n101eq : catRows 25392 (row 12 46 46 P) 101 13352 = block13352n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13453n101 := eval% (catRows 25392 (row 12 46 46 P) 101 13453)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13453n101eq : catRows 25392 (row 12 46 46 P) 101 13453 = block13453n101 := by decide +kernel
def block13352n202 := block13352n101 + (block13453n101 <<< 2564592)
theorem block13352n202eq : catRows 25392 (row 12 46 46 P) 202 13352 = block13352n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 13352 block13352n101 block13453n101 block13352n101eq block13453n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13554n101 := eval% (catRows 25392 (row 12 46 46 P) 101 13554)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13554n101eq : catRows 25392 (row 12 46 46 P) 101 13554 = block13554n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13655n102 := eval% (catRows 25392 (row 12 46 46 P) 102 13655)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13655n102eq : catRows 25392 (row 12 46 46 P) 102 13655 = block13655n102 := by decide +kernel
def block13554n203 := block13554n101 + (block13655n102 <<< 2564592)
theorem block13554n203eq : catRows 25392 (row 12 46 46 P) 203 13554 = block13554n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 13554 block13554n101 block13655n102 block13554n101eq block13655n102eq
def block13352n405 := block13352n202 + (block13554n203 <<< 5129184)
theorem block13352n405eq : catRows 25392 (row 12 46 46 P) 405 13352 = block13352n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 13352 block13352n202 block13554n203 block13352n202eq block13554n203eq
def block12948n809 := block12948n404 + (block13352n405 <<< 10258368)
theorem block12948n809eq : catRows 25392 (row 12 46 46 P) 809 12948 = block12948n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 12948 block12948n404 block13352n405 block12948n404eq block13352n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13757n101 := eval% (catRows 25392 (row 12 46 46 P) 101 13757)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13757n101eq : catRows 25392 (row 12 46 46 P) 101 13757 = block13757n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13858n101 := eval% (catRows 25392 (row 12 46 46 P) 101 13858)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13858n101eq : catRows 25392 (row 12 46 46 P) 101 13858 = block13858n101 := by decide +kernel
def block13757n202 := block13757n101 + (block13858n101 <<< 2564592)
theorem block13757n202eq : catRows 25392 (row 12 46 46 P) 202 13757 = block13757n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 13757 block13757n101 block13858n101 block13757n101eq block13858n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13959n101 := eval% (catRows 25392 (row 12 46 46 P) 101 13959)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13959n101eq : catRows 25392 (row 12 46 46 P) 101 13959 = block13959n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14060n101 := eval% (catRows 25392 (row 12 46 46 P) 101 14060)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14060n101eq : catRows 25392 (row 12 46 46 P) 101 14060 = block14060n101 := by decide +kernel
def block13959n202 := block13959n101 + (block14060n101 <<< 2564592)
theorem block13959n202eq : catRows 25392 (row 12 46 46 P) 202 13959 = block13959n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 13959 block13959n101 block14060n101 block13959n101eq block14060n101eq
def block13757n404 := block13757n202 + (block13959n202 <<< 5129184)
theorem block13757n404eq : catRows 25392 (row 12 46 46 P) 404 13757 = block13757n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 13757 block13757n202 block13959n202 block13757n202eq block13959n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14161n101 := eval% (catRows 25392 (row 12 46 46 P) 101 14161)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14161n101eq : catRows 25392 (row 12 46 46 P) 101 14161 = block14161n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14262n101 := eval% (catRows 25392 (row 12 46 46 P) 101 14262)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14262n101eq : catRows 25392 (row 12 46 46 P) 101 14262 = block14262n101 := by decide +kernel
def block14161n202 := block14161n101 + (block14262n101 <<< 2564592)
theorem block14161n202eq : catRows 25392 (row 12 46 46 P) 202 14161 = block14161n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 14161 block14161n101 block14262n101 block14161n101eq block14262n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14363n101 := eval% (catRows 25392 (row 12 46 46 P) 101 14363)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14363n101eq : catRows 25392 (row 12 46 46 P) 101 14363 = block14363n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14464n102 := eval% (catRows 25392 (row 12 46 46 P) 102 14464)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14464n102eq : catRows 25392 (row 12 46 46 P) 102 14464 = block14464n102 := by decide +kernel
def block14363n203 := block14363n101 + (block14464n102 <<< 2564592)
theorem block14363n203eq : catRows 25392 (row 12 46 46 P) 203 14363 = block14363n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 14363 block14363n101 block14464n102 block14363n101eq block14464n102eq
def block14161n405 := block14161n202 + (block14363n203 <<< 5129184)
theorem block14161n405eq : catRows 25392 (row 12 46 46 P) 405 14161 = block14161n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 14161 block14161n202 block14363n203 block14161n202eq block14363n203eq
def block13757n809 := block13757n404 + (block14161n405 <<< 10258368)
theorem block13757n809eq : catRows 25392 (row 12 46 46 P) 809 13757 = block13757n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 13757 block13757n404 block14161n405 block13757n404eq block14161n405eq
def block12948n1618 := block12948n809 + (block13757n809 <<< 20542128)
theorem block12948n1618eq : catRows 25392 (row 12 46 46 P) 1618 12948 = block12948n1618 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 809 12948 block12948n809 block13757n809 block12948n809eq block13757n809eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14566n101 := eval% (catRows 25392 (row 12 46 46 P) 101 14566)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14566n101eq : catRows 25392 (row 12 46 46 P) 101 14566 = block14566n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14667n101 := eval% (catRows 25392 (row 12 46 46 P) 101 14667)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14667n101eq : catRows 25392 (row 12 46 46 P) 101 14667 = block14667n101 := by decide +kernel
def block14566n202 := block14566n101 + (block14667n101 <<< 2564592)
theorem block14566n202eq : catRows 25392 (row 12 46 46 P) 202 14566 = block14566n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 14566 block14566n101 block14667n101 block14566n101eq block14667n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14768n101 := eval% (catRows 25392 (row 12 46 46 P) 101 14768)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14768n101eq : catRows 25392 (row 12 46 46 P) 101 14768 = block14768n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14869n101 := eval% (catRows 25392 (row 12 46 46 P) 101 14869)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14869n101eq : catRows 25392 (row 12 46 46 P) 101 14869 = block14869n101 := by decide +kernel
def block14768n202 := block14768n101 + (block14869n101 <<< 2564592)
theorem block14768n202eq : catRows 25392 (row 12 46 46 P) 202 14768 = block14768n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 14768 block14768n101 block14869n101 block14768n101eq block14869n101eq
def block14566n404 := block14566n202 + (block14768n202 <<< 5129184)
theorem block14566n404eq : catRows 25392 (row 12 46 46 P) 404 14566 = block14566n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 14566 block14566n202 block14768n202 block14566n202eq block14768n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14970n101 := eval% (catRows 25392 (row 12 46 46 P) 101 14970)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14970n101eq : catRows 25392 (row 12 46 46 P) 101 14970 = block14970n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15071n101 := eval% (catRows 25392 (row 12 46 46 P) 101 15071)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15071n101eq : catRows 25392 (row 12 46 46 P) 101 15071 = block15071n101 := by decide +kernel
def block14970n202 := block14970n101 + (block15071n101 <<< 2564592)
theorem block14970n202eq : catRows 25392 (row 12 46 46 P) 202 14970 = block14970n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 14970 block14970n101 block15071n101 block14970n101eq block15071n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15172n101 := eval% (catRows 25392 (row 12 46 46 P) 101 15172)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15172n101eq : catRows 25392 (row 12 46 46 P) 101 15172 = block15172n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15273n102 := eval% (catRows 25392 (row 12 46 46 P) 102 15273)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15273n102eq : catRows 25392 (row 12 46 46 P) 102 15273 = block15273n102 := by decide +kernel
def block15172n203 := block15172n101 + (block15273n102 <<< 2564592)
theorem block15172n203eq : catRows 25392 (row 12 46 46 P) 203 15172 = block15172n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 15172 block15172n101 block15273n102 block15172n101eq block15273n102eq
def block14970n405 := block14970n202 + (block15172n203 <<< 5129184)
theorem block14970n405eq : catRows 25392 (row 12 46 46 P) 405 14970 = block14970n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 14970 block14970n202 block15172n203 block14970n202eq block15172n203eq
def block14566n809 := block14566n404 + (block14970n405 <<< 10258368)
theorem block14566n809eq : catRows 25392 (row 12 46 46 P) 809 14566 = block14566n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 14566 block14566n404 block14970n405 block14566n404eq block14970n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15375n101 := eval% (catRows 25392 (row 12 46 46 P) 101 15375)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15375n101eq : catRows 25392 (row 12 46 46 P) 101 15375 = block15375n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15476n101 := eval% (catRows 25392 (row 12 46 46 P) 101 15476)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15476n101eq : catRows 25392 (row 12 46 46 P) 101 15476 = block15476n101 := by decide +kernel
def block15375n202 := block15375n101 + (block15476n101 <<< 2564592)
theorem block15375n202eq : catRows 25392 (row 12 46 46 P) 202 15375 = block15375n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 15375 block15375n101 block15476n101 block15375n101eq block15476n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15577n101 := eval% (catRows 25392 (row 12 46 46 P) 101 15577)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15577n101eq : catRows 25392 (row 12 46 46 P) 101 15577 = block15577n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15678n102 := eval% (catRows 25392 (row 12 46 46 P) 102 15678)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15678n102eq : catRows 25392 (row 12 46 46 P) 102 15678 = block15678n102 := by decide +kernel
def block15577n203 := block15577n101 + (block15678n102 <<< 2564592)
theorem block15577n203eq : catRows 25392 (row 12 46 46 P) 203 15577 = block15577n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 15577 block15577n101 block15678n102 block15577n101eq block15678n102eq
def block15375n405 := block15375n202 + (block15577n203 <<< 5129184)
theorem block15375n405eq : catRows 25392 (row 12 46 46 P) 405 15375 = block15375n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 15375 block15375n202 block15577n203 block15375n202eq block15577n203eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15780n101 := eval% (catRows 25392 (row 12 46 46 P) 101 15780)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15780n101eq : catRows 25392 (row 12 46 46 P) 101 15780 = block15780n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15881n101 := eval% (catRows 25392 (row 12 46 46 P) 101 15881)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15881n101eq : catRows 25392 (row 12 46 46 P) 101 15881 = block15881n101 := by decide +kernel
def block15780n202 := block15780n101 + (block15881n101 <<< 2564592)
theorem block15780n202eq : catRows 25392 (row 12 46 46 P) 202 15780 = block15780n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 15780 block15780n101 block15881n101 block15780n101eq block15881n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15982n101 := eval% (catRows 25392 (row 12 46 46 P) 101 15982)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15982n101eq : catRows 25392 (row 12 46 46 P) 101 15982 = block15982n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16083n102 := eval% (catRows 25392 (row 12 46 46 P) 102 16083)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16083n102eq : catRows 25392 (row 12 46 46 P) 102 16083 = block16083n102 := by decide +kernel
def block15982n203 := block15982n101 + (block16083n102 <<< 2564592)
theorem block15982n203eq : catRows 25392 (row 12 46 46 P) 203 15982 = block15982n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 15982 block15982n101 block16083n102 block15982n101eq block16083n102eq
def block15780n405 := block15780n202 + (block15982n203 <<< 5129184)
theorem block15780n405eq : catRows 25392 (row 12 46 46 P) 405 15780 = block15780n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 15780 block15780n202 block15982n203 block15780n202eq block15982n203eq
def block15375n810 := block15375n405 + (block15780n405 <<< 10283760)
theorem block15375n810eq : catRows 25392 (row 12 46 46 P) 810 15375 = block15375n810 :=
  PivotSteps.join 25392 (row 12 46 46 P) 405 405 15375 block15375n405 block15780n405 block15375n405eq block15780n405eq
def block14566n1619 := block14566n809 + (block15375n810 <<< 20542128)
theorem block14566n1619eq : catRows 25392 (row 12 46 46 P) 1619 14566 = block14566n1619 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 810 14566 block14566n809 block15375n810 block14566n809eq block15375n810eq
def block12948n3237 := block12948n1618 + (block14566n1619 <<< 41084256)
theorem block12948n3237eq : catRows 25392 (row 12 46 46 P) 3237 12948 = block12948n3237 :=
  PivotSteps.join 25392 (row 12 46 46 P) 1618 1619 12948 block12948n1618 block14566n1619 block12948n1618eq block14566n1619eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16185n101 := eval% (catRows 25392 (row 12 46 46 P) 101 16185)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16185n101eq : catRows 25392 (row 12 46 46 P) 101 16185 = block16185n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16286n101 := eval% (catRows 25392 (row 12 46 46 P) 101 16286)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16286n101eq : catRows 25392 (row 12 46 46 P) 101 16286 = block16286n101 := by decide +kernel
def block16185n202 := block16185n101 + (block16286n101 <<< 2564592)
theorem block16185n202eq : catRows 25392 (row 12 46 46 P) 202 16185 = block16185n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 16185 block16185n101 block16286n101 block16185n101eq block16286n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16387n101 := eval% (catRows 25392 (row 12 46 46 P) 101 16387)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16387n101eq : catRows 25392 (row 12 46 46 P) 101 16387 = block16387n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16488n101 := eval% (catRows 25392 (row 12 46 46 P) 101 16488)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16488n101eq : catRows 25392 (row 12 46 46 P) 101 16488 = block16488n101 := by decide +kernel
def block16387n202 := block16387n101 + (block16488n101 <<< 2564592)
theorem block16387n202eq : catRows 25392 (row 12 46 46 P) 202 16387 = block16387n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 16387 block16387n101 block16488n101 block16387n101eq block16488n101eq
def block16185n404 := block16185n202 + (block16387n202 <<< 5129184)
theorem block16185n404eq : catRows 25392 (row 12 46 46 P) 404 16185 = block16185n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 16185 block16185n202 block16387n202 block16185n202eq block16387n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16589n101 := eval% (catRows 25392 (row 12 46 46 P) 101 16589)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16589n101eq : catRows 25392 (row 12 46 46 P) 101 16589 = block16589n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16690n101 := eval% (catRows 25392 (row 12 46 46 P) 101 16690)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16690n101eq : catRows 25392 (row 12 46 46 P) 101 16690 = block16690n101 := by decide +kernel
def block16589n202 := block16589n101 + (block16690n101 <<< 2564592)
theorem block16589n202eq : catRows 25392 (row 12 46 46 P) 202 16589 = block16589n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 16589 block16589n101 block16690n101 block16589n101eq block16690n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16791n101 := eval% (catRows 25392 (row 12 46 46 P) 101 16791)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16791n101eq : catRows 25392 (row 12 46 46 P) 101 16791 = block16791n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16892n102 := eval% (catRows 25392 (row 12 46 46 P) 102 16892)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16892n102eq : catRows 25392 (row 12 46 46 P) 102 16892 = block16892n102 := by decide +kernel
def block16791n203 := block16791n101 + (block16892n102 <<< 2564592)
theorem block16791n203eq : catRows 25392 (row 12 46 46 P) 203 16791 = block16791n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 16791 block16791n101 block16892n102 block16791n101eq block16892n102eq
def block16589n405 := block16589n202 + (block16791n203 <<< 5129184)
theorem block16589n405eq : catRows 25392 (row 12 46 46 P) 405 16589 = block16589n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 16589 block16589n202 block16791n203 block16589n202eq block16791n203eq
def block16185n809 := block16185n404 + (block16589n405 <<< 10258368)
theorem block16185n809eq : catRows 25392 (row 12 46 46 P) 809 16185 = block16185n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 16185 block16185n404 block16589n405 block16185n404eq block16589n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16994n101 := eval% (catRows 25392 (row 12 46 46 P) 101 16994)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16994n101eq : catRows 25392 (row 12 46 46 P) 101 16994 = block16994n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17095n101 := eval% (catRows 25392 (row 12 46 46 P) 101 17095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17095n101eq : catRows 25392 (row 12 46 46 P) 101 17095 = block17095n101 := by decide +kernel
def block16994n202 := block16994n101 + (block17095n101 <<< 2564592)
theorem block16994n202eq : catRows 25392 (row 12 46 46 P) 202 16994 = block16994n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 16994 block16994n101 block17095n101 block16994n101eq block17095n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17196n101 := eval% (catRows 25392 (row 12 46 46 P) 101 17196)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17196n101eq : catRows 25392 (row 12 46 46 P) 101 17196 = block17196n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17297n101 := eval% (catRows 25392 (row 12 46 46 P) 101 17297)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17297n101eq : catRows 25392 (row 12 46 46 P) 101 17297 = block17297n101 := by decide +kernel
def block17196n202 := block17196n101 + (block17297n101 <<< 2564592)
theorem block17196n202eq : catRows 25392 (row 12 46 46 P) 202 17196 = block17196n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 17196 block17196n101 block17297n101 block17196n101eq block17297n101eq
def block16994n404 := block16994n202 + (block17196n202 <<< 5129184)
theorem block16994n404eq : catRows 25392 (row 12 46 46 P) 404 16994 = block16994n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 16994 block16994n202 block17196n202 block16994n202eq block17196n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17398n101 := eval% (catRows 25392 (row 12 46 46 P) 101 17398)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17398n101eq : catRows 25392 (row 12 46 46 P) 101 17398 = block17398n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17499n101 := eval% (catRows 25392 (row 12 46 46 P) 101 17499)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17499n101eq : catRows 25392 (row 12 46 46 P) 101 17499 = block17499n101 := by decide +kernel
def block17398n202 := block17398n101 + (block17499n101 <<< 2564592)
theorem block17398n202eq : catRows 25392 (row 12 46 46 P) 202 17398 = block17398n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 17398 block17398n101 block17499n101 block17398n101eq block17499n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17600n101 := eval% (catRows 25392 (row 12 46 46 P) 101 17600)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17600n101eq : catRows 25392 (row 12 46 46 P) 101 17600 = block17600n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17701n102 := eval% (catRows 25392 (row 12 46 46 P) 102 17701)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17701n102eq : catRows 25392 (row 12 46 46 P) 102 17701 = block17701n102 := by decide +kernel
def block17600n203 := block17600n101 + (block17701n102 <<< 2564592)
theorem block17600n203eq : catRows 25392 (row 12 46 46 P) 203 17600 = block17600n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 17600 block17600n101 block17701n102 block17600n101eq block17701n102eq
def block17398n405 := block17398n202 + (block17600n203 <<< 5129184)
theorem block17398n405eq : catRows 25392 (row 12 46 46 P) 405 17398 = block17398n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 17398 block17398n202 block17600n203 block17398n202eq block17600n203eq
def block16994n809 := block16994n404 + (block17398n405 <<< 10258368)
theorem block16994n809eq : catRows 25392 (row 12 46 46 P) 809 16994 = block16994n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 16994 block16994n404 block17398n405 block16994n404eq block17398n405eq
def block16185n1618 := block16185n809 + (block16994n809 <<< 20542128)
theorem block16185n1618eq : catRows 25392 (row 12 46 46 P) 1618 16185 = block16185n1618 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 809 16185 block16185n809 block16994n809 block16185n809eq block16994n809eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17803n101 := eval% (catRows 25392 (row 12 46 46 P) 101 17803)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17803n101eq : catRows 25392 (row 12 46 46 P) 101 17803 = block17803n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17904n101 := eval% (catRows 25392 (row 12 46 46 P) 101 17904)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17904n101eq : catRows 25392 (row 12 46 46 P) 101 17904 = block17904n101 := by decide +kernel
def block17803n202 := block17803n101 + (block17904n101 <<< 2564592)
theorem block17803n202eq : catRows 25392 (row 12 46 46 P) 202 17803 = block17803n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 17803 block17803n101 block17904n101 block17803n101eq block17904n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18005n101 := eval% (catRows 25392 (row 12 46 46 P) 101 18005)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18005n101eq : catRows 25392 (row 12 46 46 P) 101 18005 = block18005n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18106n101 := eval% (catRows 25392 (row 12 46 46 P) 101 18106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18106n101eq : catRows 25392 (row 12 46 46 P) 101 18106 = block18106n101 := by decide +kernel
def block18005n202 := block18005n101 + (block18106n101 <<< 2564592)
theorem block18005n202eq : catRows 25392 (row 12 46 46 P) 202 18005 = block18005n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 18005 block18005n101 block18106n101 block18005n101eq block18106n101eq
def block17803n404 := block17803n202 + (block18005n202 <<< 5129184)
theorem block17803n404eq : catRows 25392 (row 12 46 46 P) 404 17803 = block17803n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 17803 block17803n202 block18005n202 block17803n202eq block18005n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18207n101 := eval% (catRows 25392 (row 12 46 46 P) 101 18207)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18207n101eq : catRows 25392 (row 12 46 46 P) 101 18207 = block18207n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18308n101 := eval% (catRows 25392 (row 12 46 46 P) 101 18308)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18308n101eq : catRows 25392 (row 12 46 46 P) 101 18308 = block18308n101 := by decide +kernel
def block18207n202 := block18207n101 + (block18308n101 <<< 2564592)
theorem block18207n202eq : catRows 25392 (row 12 46 46 P) 202 18207 = block18207n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 18207 block18207n101 block18308n101 block18207n101eq block18308n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18409n101 := eval% (catRows 25392 (row 12 46 46 P) 101 18409)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18409n101eq : catRows 25392 (row 12 46 46 P) 101 18409 = block18409n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18510n102 := eval% (catRows 25392 (row 12 46 46 P) 102 18510)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18510n102eq : catRows 25392 (row 12 46 46 P) 102 18510 = block18510n102 := by decide +kernel
def block18409n203 := block18409n101 + (block18510n102 <<< 2564592)
theorem block18409n203eq : catRows 25392 (row 12 46 46 P) 203 18409 = block18409n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 18409 block18409n101 block18510n102 block18409n101eq block18510n102eq
def block18207n405 := block18207n202 + (block18409n203 <<< 5129184)
theorem block18207n405eq : catRows 25392 (row 12 46 46 P) 405 18207 = block18207n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 18207 block18207n202 block18409n203 block18207n202eq block18409n203eq
def block17803n809 := block17803n404 + (block18207n405 <<< 10258368)
theorem block17803n809eq : catRows 25392 (row 12 46 46 P) 809 17803 = block17803n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 17803 block17803n404 block18207n405 block17803n404eq block18207n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18612n101 := eval% (catRows 25392 (row 12 46 46 P) 101 18612)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18612n101eq : catRows 25392 (row 12 46 46 P) 101 18612 = block18612n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18713n101 := eval% (catRows 25392 (row 12 46 46 P) 101 18713)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18713n101eq : catRows 25392 (row 12 46 46 P) 101 18713 = block18713n101 := by decide +kernel
def block18612n202 := block18612n101 + (block18713n101 <<< 2564592)
theorem block18612n202eq : catRows 25392 (row 12 46 46 P) 202 18612 = block18612n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 18612 block18612n101 block18713n101 block18612n101eq block18713n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18814n101 := eval% (catRows 25392 (row 12 46 46 P) 101 18814)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18814n101eq : catRows 25392 (row 12 46 46 P) 101 18814 = block18814n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18915n102 := eval% (catRows 25392 (row 12 46 46 P) 102 18915)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18915n102eq : catRows 25392 (row 12 46 46 P) 102 18915 = block18915n102 := by decide +kernel
def block18814n203 := block18814n101 + (block18915n102 <<< 2564592)
theorem block18814n203eq : catRows 25392 (row 12 46 46 P) 203 18814 = block18814n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 18814 block18814n101 block18915n102 block18814n101eq block18915n102eq
def block18612n405 := block18612n202 + (block18814n203 <<< 5129184)
theorem block18612n405eq : catRows 25392 (row 12 46 46 P) 405 18612 = block18612n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 18612 block18612n202 block18814n203 block18612n202eq block18814n203eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19017n101 := eval% (catRows 25392 (row 12 46 46 P) 101 19017)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19017n101eq : catRows 25392 (row 12 46 46 P) 101 19017 = block19017n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19118n101 := eval% (catRows 25392 (row 12 46 46 P) 101 19118)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19118n101eq : catRows 25392 (row 12 46 46 P) 101 19118 = block19118n101 := by decide +kernel
def block19017n202 := block19017n101 + (block19118n101 <<< 2564592)
theorem block19017n202eq : catRows 25392 (row 12 46 46 P) 202 19017 = block19017n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 19017 block19017n101 block19118n101 block19017n101eq block19118n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19219n101 := eval% (catRows 25392 (row 12 46 46 P) 101 19219)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19219n101eq : catRows 25392 (row 12 46 46 P) 101 19219 = block19219n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19320n102 := eval% (catRows 25392 (row 12 46 46 P) 102 19320)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19320n102eq : catRows 25392 (row 12 46 46 P) 102 19320 = block19320n102 := by decide +kernel
def block19219n203 := block19219n101 + (block19320n102 <<< 2564592)
theorem block19219n203eq : catRows 25392 (row 12 46 46 P) 203 19219 = block19219n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 19219 block19219n101 block19320n102 block19219n101eq block19320n102eq
def block19017n405 := block19017n202 + (block19219n203 <<< 5129184)
theorem block19017n405eq : catRows 25392 (row 12 46 46 P) 405 19017 = block19017n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 19017 block19017n202 block19219n203 block19017n202eq block19219n203eq
def block18612n810 := block18612n405 + (block19017n405 <<< 10283760)
theorem block18612n810eq : catRows 25392 (row 12 46 46 P) 810 18612 = block18612n810 :=
  PivotSteps.join 25392 (row 12 46 46 P) 405 405 18612 block18612n405 block19017n405 block18612n405eq block19017n405eq
def block17803n1619 := block17803n809 + (block18612n810 <<< 20542128)
theorem block17803n1619eq : catRows 25392 (row 12 46 46 P) 1619 17803 = block17803n1619 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 810 17803 block17803n809 block18612n810 block17803n809eq block18612n810eq
def block16185n3237 := block16185n1618 + (block17803n1619 <<< 41084256)
theorem block16185n3237eq : catRows 25392 (row 12 46 46 P) 3237 16185 = block16185n3237 :=
  PivotSteps.join 25392 (row 12 46 46 P) 1618 1619 16185 block16185n1618 block17803n1619 block16185n1618eq block17803n1619eq
def block12948n6474 := block12948n3237 + (block16185n3237 <<< 82193904)
theorem block12948n6474eq : catRows 25392 (row 12 46 46 P) 6474 12948 = block12948n6474 :=
  PivotSteps.join 25392 (row 12 46 46 P) 3237 3237 12948 block12948n3237 block16185n3237 block12948n3237eq block16185n3237eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19422n101 := eval% (catRows 25392 (row 12 46 46 P) 101 19422)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19422n101eq : catRows 25392 (row 12 46 46 P) 101 19422 = block19422n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19523n101 := eval% (catRows 25392 (row 12 46 46 P) 101 19523)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19523n101eq : catRows 25392 (row 12 46 46 P) 101 19523 = block19523n101 := by decide +kernel
def block19422n202 := block19422n101 + (block19523n101 <<< 2564592)
theorem block19422n202eq : catRows 25392 (row 12 46 46 P) 202 19422 = block19422n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 19422 block19422n101 block19523n101 block19422n101eq block19523n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19624n101 := eval% (catRows 25392 (row 12 46 46 P) 101 19624)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19624n101eq : catRows 25392 (row 12 46 46 P) 101 19624 = block19624n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19725n101 := eval% (catRows 25392 (row 12 46 46 P) 101 19725)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19725n101eq : catRows 25392 (row 12 46 46 P) 101 19725 = block19725n101 := by decide +kernel
def block19624n202 := block19624n101 + (block19725n101 <<< 2564592)
theorem block19624n202eq : catRows 25392 (row 12 46 46 P) 202 19624 = block19624n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 19624 block19624n101 block19725n101 block19624n101eq block19725n101eq
def block19422n404 := block19422n202 + (block19624n202 <<< 5129184)
theorem block19422n404eq : catRows 25392 (row 12 46 46 P) 404 19422 = block19422n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 19422 block19422n202 block19624n202 block19422n202eq block19624n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19826n101 := eval% (catRows 25392 (row 12 46 46 P) 101 19826)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19826n101eq : catRows 25392 (row 12 46 46 P) 101 19826 = block19826n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19927n101 := eval% (catRows 25392 (row 12 46 46 P) 101 19927)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19927n101eq : catRows 25392 (row 12 46 46 P) 101 19927 = block19927n101 := by decide +kernel
def block19826n202 := block19826n101 + (block19927n101 <<< 2564592)
theorem block19826n202eq : catRows 25392 (row 12 46 46 P) 202 19826 = block19826n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 19826 block19826n101 block19927n101 block19826n101eq block19927n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20028n101 := eval% (catRows 25392 (row 12 46 46 P) 101 20028)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20028n101eq : catRows 25392 (row 12 46 46 P) 101 20028 = block20028n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20129n102 := eval% (catRows 25392 (row 12 46 46 P) 102 20129)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20129n102eq : catRows 25392 (row 12 46 46 P) 102 20129 = block20129n102 := by decide +kernel
def block20028n203 := block20028n101 + (block20129n102 <<< 2564592)
theorem block20028n203eq : catRows 25392 (row 12 46 46 P) 203 20028 = block20028n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 20028 block20028n101 block20129n102 block20028n101eq block20129n102eq
def block19826n405 := block19826n202 + (block20028n203 <<< 5129184)
theorem block19826n405eq : catRows 25392 (row 12 46 46 P) 405 19826 = block19826n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 19826 block19826n202 block20028n203 block19826n202eq block20028n203eq
def block19422n809 := block19422n404 + (block19826n405 <<< 10258368)
theorem block19422n809eq : catRows 25392 (row 12 46 46 P) 809 19422 = block19422n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 19422 block19422n404 block19826n405 block19422n404eq block19826n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20231n101 := eval% (catRows 25392 (row 12 46 46 P) 101 20231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20231n101eq : catRows 25392 (row 12 46 46 P) 101 20231 = block20231n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20332n101 := eval% (catRows 25392 (row 12 46 46 P) 101 20332)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20332n101eq : catRows 25392 (row 12 46 46 P) 101 20332 = block20332n101 := by decide +kernel
def block20231n202 := block20231n101 + (block20332n101 <<< 2564592)
theorem block20231n202eq : catRows 25392 (row 12 46 46 P) 202 20231 = block20231n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 20231 block20231n101 block20332n101 block20231n101eq block20332n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20433n101 := eval% (catRows 25392 (row 12 46 46 P) 101 20433)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20433n101eq : catRows 25392 (row 12 46 46 P) 101 20433 = block20433n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20534n101 := eval% (catRows 25392 (row 12 46 46 P) 101 20534)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20534n101eq : catRows 25392 (row 12 46 46 P) 101 20534 = block20534n101 := by decide +kernel
def block20433n202 := block20433n101 + (block20534n101 <<< 2564592)
theorem block20433n202eq : catRows 25392 (row 12 46 46 P) 202 20433 = block20433n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 20433 block20433n101 block20534n101 block20433n101eq block20534n101eq
def block20231n404 := block20231n202 + (block20433n202 <<< 5129184)
theorem block20231n404eq : catRows 25392 (row 12 46 46 P) 404 20231 = block20231n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 20231 block20231n202 block20433n202 block20231n202eq block20433n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20635n101 := eval% (catRows 25392 (row 12 46 46 P) 101 20635)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20635n101eq : catRows 25392 (row 12 46 46 P) 101 20635 = block20635n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20736n101 := eval% (catRows 25392 (row 12 46 46 P) 101 20736)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20736n101eq : catRows 25392 (row 12 46 46 P) 101 20736 = block20736n101 := by decide +kernel
def block20635n202 := block20635n101 + (block20736n101 <<< 2564592)
theorem block20635n202eq : catRows 25392 (row 12 46 46 P) 202 20635 = block20635n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 20635 block20635n101 block20736n101 block20635n101eq block20736n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20837n101 := eval% (catRows 25392 (row 12 46 46 P) 101 20837)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20837n101eq : catRows 25392 (row 12 46 46 P) 101 20837 = block20837n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20938n102 := eval% (catRows 25392 (row 12 46 46 P) 102 20938)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20938n102eq : catRows 25392 (row 12 46 46 P) 102 20938 = block20938n102 := by decide +kernel
def block20837n203 := block20837n101 + (block20938n102 <<< 2564592)
theorem block20837n203eq : catRows 25392 (row 12 46 46 P) 203 20837 = block20837n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 20837 block20837n101 block20938n102 block20837n101eq block20938n102eq
def block20635n405 := block20635n202 + (block20837n203 <<< 5129184)
theorem block20635n405eq : catRows 25392 (row 12 46 46 P) 405 20635 = block20635n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 20635 block20635n202 block20837n203 block20635n202eq block20837n203eq
def block20231n809 := block20231n404 + (block20635n405 <<< 10258368)
theorem block20231n809eq : catRows 25392 (row 12 46 46 P) 809 20231 = block20231n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 20231 block20231n404 block20635n405 block20231n404eq block20635n405eq
def block19422n1618 := block19422n809 + (block20231n809 <<< 20542128)
theorem block19422n1618eq : catRows 25392 (row 12 46 46 P) 1618 19422 = block19422n1618 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 809 19422 block19422n809 block20231n809 block19422n809eq block20231n809eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21040n101 := eval% (catRows 25392 (row 12 46 46 P) 101 21040)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21040n101eq : catRows 25392 (row 12 46 46 P) 101 21040 = block21040n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21141n101 := eval% (catRows 25392 (row 12 46 46 P) 101 21141)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21141n101eq : catRows 25392 (row 12 46 46 P) 101 21141 = block21141n101 := by decide +kernel
def block21040n202 := block21040n101 + (block21141n101 <<< 2564592)
theorem block21040n202eq : catRows 25392 (row 12 46 46 P) 202 21040 = block21040n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 21040 block21040n101 block21141n101 block21040n101eq block21141n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21242n101 := eval% (catRows 25392 (row 12 46 46 P) 101 21242)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21242n101eq : catRows 25392 (row 12 46 46 P) 101 21242 = block21242n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21343n101 := eval% (catRows 25392 (row 12 46 46 P) 101 21343)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21343n101eq : catRows 25392 (row 12 46 46 P) 101 21343 = block21343n101 := by decide +kernel
def block21242n202 := block21242n101 + (block21343n101 <<< 2564592)
theorem block21242n202eq : catRows 25392 (row 12 46 46 P) 202 21242 = block21242n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 21242 block21242n101 block21343n101 block21242n101eq block21343n101eq
def block21040n404 := block21040n202 + (block21242n202 <<< 5129184)
theorem block21040n404eq : catRows 25392 (row 12 46 46 P) 404 21040 = block21040n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 21040 block21040n202 block21242n202 block21040n202eq block21242n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21444n101 := eval% (catRows 25392 (row 12 46 46 P) 101 21444)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21444n101eq : catRows 25392 (row 12 46 46 P) 101 21444 = block21444n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21545n101 := eval% (catRows 25392 (row 12 46 46 P) 101 21545)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21545n101eq : catRows 25392 (row 12 46 46 P) 101 21545 = block21545n101 := by decide +kernel
def block21444n202 := block21444n101 + (block21545n101 <<< 2564592)
theorem block21444n202eq : catRows 25392 (row 12 46 46 P) 202 21444 = block21444n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 21444 block21444n101 block21545n101 block21444n101eq block21545n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21646n101 := eval% (catRows 25392 (row 12 46 46 P) 101 21646)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21646n101eq : catRows 25392 (row 12 46 46 P) 101 21646 = block21646n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21747n102 := eval% (catRows 25392 (row 12 46 46 P) 102 21747)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21747n102eq : catRows 25392 (row 12 46 46 P) 102 21747 = block21747n102 := by decide +kernel
def block21646n203 := block21646n101 + (block21747n102 <<< 2564592)
theorem block21646n203eq : catRows 25392 (row 12 46 46 P) 203 21646 = block21646n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 21646 block21646n101 block21747n102 block21646n101eq block21747n102eq
def block21444n405 := block21444n202 + (block21646n203 <<< 5129184)
theorem block21444n405eq : catRows 25392 (row 12 46 46 P) 405 21444 = block21444n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 21444 block21444n202 block21646n203 block21444n202eq block21646n203eq
def block21040n809 := block21040n404 + (block21444n405 <<< 10258368)
theorem block21040n809eq : catRows 25392 (row 12 46 46 P) 809 21040 = block21040n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 21040 block21040n404 block21444n405 block21040n404eq block21444n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21849n101 := eval% (catRows 25392 (row 12 46 46 P) 101 21849)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21849n101eq : catRows 25392 (row 12 46 46 P) 101 21849 = block21849n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21950n101 := eval% (catRows 25392 (row 12 46 46 P) 101 21950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21950n101eq : catRows 25392 (row 12 46 46 P) 101 21950 = block21950n101 := by decide +kernel
def block21849n202 := block21849n101 + (block21950n101 <<< 2564592)
theorem block21849n202eq : catRows 25392 (row 12 46 46 P) 202 21849 = block21849n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 21849 block21849n101 block21950n101 block21849n101eq block21950n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22051n101 := eval% (catRows 25392 (row 12 46 46 P) 101 22051)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22051n101eq : catRows 25392 (row 12 46 46 P) 101 22051 = block22051n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22152n102 := eval% (catRows 25392 (row 12 46 46 P) 102 22152)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22152n102eq : catRows 25392 (row 12 46 46 P) 102 22152 = block22152n102 := by decide +kernel
def block22051n203 := block22051n101 + (block22152n102 <<< 2564592)
theorem block22051n203eq : catRows 25392 (row 12 46 46 P) 203 22051 = block22051n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 22051 block22051n101 block22152n102 block22051n101eq block22152n102eq
def block21849n405 := block21849n202 + (block22051n203 <<< 5129184)
theorem block21849n405eq : catRows 25392 (row 12 46 46 P) 405 21849 = block21849n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 21849 block21849n202 block22051n203 block21849n202eq block22051n203eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22254n101 := eval% (catRows 25392 (row 12 46 46 P) 101 22254)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22254n101eq : catRows 25392 (row 12 46 46 P) 101 22254 = block22254n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22355n101 := eval% (catRows 25392 (row 12 46 46 P) 101 22355)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22355n101eq : catRows 25392 (row 12 46 46 P) 101 22355 = block22355n101 := by decide +kernel
def block22254n202 := block22254n101 + (block22355n101 <<< 2564592)
theorem block22254n202eq : catRows 25392 (row 12 46 46 P) 202 22254 = block22254n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 22254 block22254n101 block22355n101 block22254n101eq block22355n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22456n101 := eval% (catRows 25392 (row 12 46 46 P) 101 22456)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22456n101eq : catRows 25392 (row 12 46 46 P) 101 22456 = block22456n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22557n102 := eval% (catRows 25392 (row 12 46 46 P) 102 22557)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22557n102eq : catRows 25392 (row 12 46 46 P) 102 22557 = block22557n102 := by decide +kernel
def block22456n203 := block22456n101 + (block22557n102 <<< 2564592)
theorem block22456n203eq : catRows 25392 (row 12 46 46 P) 203 22456 = block22456n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 22456 block22456n101 block22557n102 block22456n101eq block22557n102eq
def block22254n405 := block22254n202 + (block22456n203 <<< 5129184)
theorem block22254n405eq : catRows 25392 (row 12 46 46 P) 405 22254 = block22254n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 22254 block22254n202 block22456n203 block22254n202eq block22456n203eq
def block21849n810 := block21849n405 + (block22254n405 <<< 10283760)
theorem block21849n810eq : catRows 25392 (row 12 46 46 P) 810 21849 = block21849n810 :=
  PivotSteps.join 25392 (row 12 46 46 P) 405 405 21849 block21849n405 block22254n405 block21849n405eq block22254n405eq
def block21040n1619 := block21040n809 + (block21849n810 <<< 20542128)
theorem block21040n1619eq : catRows 25392 (row 12 46 46 P) 1619 21040 = block21040n1619 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 810 21040 block21040n809 block21849n810 block21040n809eq block21849n810eq
def block19422n3237 := block19422n1618 + (block21040n1619 <<< 41084256)
theorem block19422n3237eq : catRows 25392 (row 12 46 46 P) 3237 19422 = block19422n3237 :=
  PivotSteps.join 25392 (row 12 46 46 P) 1618 1619 19422 block19422n1618 block21040n1619 block19422n1618eq block21040n1619eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22659n101 := eval% (catRows 25392 (row 12 46 46 P) 101 22659)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22659n101eq : catRows 25392 (row 12 46 46 P) 101 22659 = block22659n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22760n101 := eval% (catRows 25392 (row 12 46 46 P) 101 22760)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22760n101eq : catRows 25392 (row 12 46 46 P) 101 22760 = block22760n101 := by decide +kernel
def block22659n202 := block22659n101 + (block22760n101 <<< 2564592)
theorem block22659n202eq : catRows 25392 (row 12 46 46 P) 202 22659 = block22659n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 22659 block22659n101 block22760n101 block22659n101eq block22760n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22861n101 := eval% (catRows 25392 (row 12 46 46 P) 101 22861)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22861n101eq : catRows 25392 (row 12 46 46 P) 101 22861 = block22861n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22962n101 := eval% (catRows 25392 (row 12 46 46 P) 101 22962)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22962n101eq : catRows 25392 (row 12 46 46 P) 101 22962 = block22962n101 := by decide +kernel
def block22861n202 := block22861n101 + (block22962n101 <<< 2564592)
theorem block22861n202eq : catRows 25392 (row 12 46 46 P) 202 22861 = block22861n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 22861 block22861n101 block22962n101 block22861n101eq block22962n101eq
def block22659n404 := block22659n202 + (block22861n202 <<< 5129184)
theorem block22659n404eq : catRows 25392 (row 12 46 46 P) 404 22659 = block22659n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 22659 block22659n202 block22861n202 block22659n202eq block22861n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23063n101 := eval% (catRows 25392 (row 12 46 46 P) 101 23063)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23063n101eq : catRows 25392 (row 12 46 46 P) 101 23063 = block23063n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23164n101 := eval% (catRows 25392 (row 12 46 46 P) 101 23164)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23164n101eq : catRows 25392 (row 12 46 46 P) 101 23164 = block23164n101 := by decide +kernel
def block23063n202 := block23063n101 + (block23164n101 <<< 2564592)
theorem block23063n202eq : catRows 25392 (row 12 46 46 P) 202 23063 = block23063n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 23063 block23063n101 block23164n101 block23063n101eq block23164n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23265n101 := eval% (catRows 25392 (row 12 46 46 P) 101 23265)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23265n101eq : catRows 25392 (row 12 46 46 P) 101 23265 = block23265n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23366n102 := eval% (catRows 25392 (row 12 46 46 P) 102 23366)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23366n102eq : catRows 25392 (row 12 46 46 P) 102 23366 = block23366n102 := by decide +kernel
def block23265n203 := block23265n101 + (block23366n102 <<< 2564592)
theorem block23265n203eq : catRows 25392 (row 12 46 46 P) 203 23265 = block23265n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 23265 block23265n101 block23366n102 block23265n101eq block23366n102eq
def block23063n405 := block23063n202 + (block23265n203 <<< 5129184)
theorem block23063n405eq : catRows 25392 (row 12 46 46 P) 405 23063 = block23063n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 23063 block23063n202 block23265n203 block23063n202eq block23265n203eq
def block22659n809 := block22659n404 + (block23063n405 <<< 10258368)
theorem block22659n809eq : catRows 25392 (row 12 46 46 P) 809 22659 = block22659n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 22659 block22659n404 block23063n405 block22659n404eq block23063n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23468n101 := eval% (catRows 25392 (row 12 46 46 P) 101 23468)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23468n101eq : catRows 25392 (row 12 46 46 P) 101 23468 = block23468n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23569n101 := eval% (catRows 25392 (row 12 46 46 P) 101 23569)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23569n101eq : catRows 25392 (row 12 46 46 P) 101 23569 = block23569n101 := by decide +kernel
def block23468n202 := block23468n101 + (block23569n101 <<< 2564592)
theorem block23468n202eq : catRows 25392 (row 12 46 46 P) 202 23468 = block23468n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 23468 block23468n101 block23569n101 block23468n101eq block23569n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23670n101 := eval% (catRows 25392 (row 12 46 46 P) 101 23670)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23670n101eq : catRows 25392 (row 12 46 46 P) 101 23670 = block23670n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23771n101 := eval% (catRows 25392 (row 12 46 46 P) 101 23771)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23771n101eq : catRows 25392 (row 12 46 46 P) 101 23771 = block23771n101 := by decide +kernel
def block23670n202 := block23670n101 + (block23771n101 <<< 2564592)
theorem block23670n202eq : catRows 25392 (row 12 46 46 P) 202 23670 = block23670n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 23670 block23670n101 block23771n101 block23670n101eq block23771n101eq
def block23468n404 := block23468n202 + (block23670n202 <<< 5129184)
theorem block23468n404eq : catRows 25392 (row 12 46 46 P) 404 23468 = block23468n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 23468 block23468n202 block23670n202 block23468n202eq block23670n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23872n101 := eval% (catRows 25392 (row 12 46 46 P) 101 23872)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23872n101eq : catRows 25392 (row 12 46 46 P) 101 23872 = block23872n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23973n101 := eval% (catRows 25392 (row 12 46 46 P) 101 23973)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23973n101eq : catRows 25392 (row 12 46 46 P) 101 23973 = block23973n101 := by decide +kernel
def block23872n202 := block23872n101 + (block23973n101 <<< 2564592)
theorem block23872n202eq : catRows 25392 (row 12 46 46 P) 202 23872 = block23872n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 23872 block23872n101 block23973n101 block23872n101eq block23973n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24074n101 := eval% (catRows 25392 (row 12 46 46 P) 101 24074)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24074n101eq : catRows 25392 (row 12 46 46 P) 101 24074 = block24074n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24175n102 := eval% (catRows 25392 (row 12 46 46 P) 102 24175)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24175n102eq : catRows 25392 (row 12 46 46 P) 102 24175 = block24175n102 := by decide +kernel
def block24074n203 := block24074n101 + (block24175n102 <<< 2564592)
theorem block24074n203eq : catRows 25392 (row 12 46 46 P) 203 24074 = block24074n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 24074 block24074n101 block24175n102 block24074n101eq block24175n102eq
def block23872n405 := block23872n202 + (block24074n203 <<< 5129184)
theorem block23872n405eq : catRows 25392 (row 12 46 46 P) 405 23872 = block23872n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 23872 block23872n202 block24074n203 block23872n202eq block24074n203eq
def block23468n809 := block23468n404 + (block23872n405 <<< 10258368)
theorem block23468n809eq : catRows 25392 (row 12 46 46 P) 809 23468 = block23468n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 23468 block23468n404 block23872n405 block23468n404eq block23872n405eq
def block22659n1618 := block22659n809 + (block23468n809 <<< 20542128)
theorem block22659n1618eq : catRows 25392 (row 12 46 46 P) 1618 22659 = block22659n1618 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 809 22659 block22659n809 block23468n809 block22659n809eq block23468n809eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24277n101 := eval% (catRows 25392 (row 12 46 46 P) 101 24277)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24277n101eq : catRows 25392 (row 12 46 46 P) 101 24277 = block24277n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24378n101 := eval% (catRows 25392 (row 12 46 46 P) 101 24378)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24378n101eq : catRows 25392 (row 12 46 46 P) 101 24378 = block24378n101 := by decide +kernel
def block24277n202 := block24277n101 + (block24378n101 <<< 2564592)
theorem block24277n202eq : catRows 25392 (row 12 46 46 P) 202 24277 = block24277n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 24277 block24277n101 block24378n101 block24277n101eq block24378n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24479n101 := eval% (catRows 25392 (row 12 46 46 P) 101 24479)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24479n101eq : catRows 25392 (row 12 46 46 P) 101 24479 = block24479n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24580n101 := eval% (catRows 25392 (row 12 46 46 P) 101 24580)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24580n101eq : catRows 25392 (row 12 46 46 P) 101 24580 = block24580n101 := by decide +kernel
def block24479n202 := block24479n101 + (block24580n101 <<< 2564592)
theorem block24479n202eq : catRows 25392 (row 12 46 46 P) 202 24479 = block24479n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 24479 block24479n101 block24580n101 block24479n101eq block24580n101eq
def block24277n404 := block24277n202 + (block24479n202 <<< 5129184)
theorem block24277n404eq : catRows 25392 (row 12 46 46 P) 404 24277 = block24277n404 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 202 24277 block24277n202 block24479n202 block24277n202eq block24479n202eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24681n101 := eval% (catRows 25392 (row 12 46 46 P) 101 24681)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24681n101eq : catRows 25392 (row 12 46 46 P) 101 24681 = block24681n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24782n101 := eval% (catRows 25392 (row 12 46 46 P) 101 24782)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24782n101eq : catRows 25392 (row 12 46 46 P) 101 24782 = block24782n101 := by decide +kernel
def block24681n202 := block24681n101 + (block24782n101 <<< 2564592)
theorem block24681n202eq : catRows 25392 (row 12 46 46 P) 202 24681 = block24681n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 24681 block24681n101 block24782n101 block24681n101eq block24782n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24883n101 := eval% (catRows 25392 (row 12 46 46 P) 101 24883)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24883n101eq : catRows 25392 (row 12 46 46 P) 101 24883 = block24883n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24984n102 := eval% (catRows 25392 (row 12 46 46 P) 102 24984)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24984n102eq : catRows 25392 (row 12 46 46 P) 102 24984 = block24984n102 := by decide +kernel
def block24883n203 := block24883n101 + (block24984n102 <<< 2564592)
theorem block24883n203eq : catRows 25392 (row 12 46 46 P) 203 24883 = block24883n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 24883 block24883n101 block24984n102 block24883n101eq block24984n102eq
def block24681n405 := block24681n202 + (block24883n203 <<< 5129184)
theorem block24681n405eq : catRows 25392 (row 12 46 46 P) 405 24681 = block24681n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 24681 block24681n202 block24883n203 block24681n202eq block24883n203eq
def block24277n809 := block24277n404 + (block24681n405 <<< 10258368)
theorem block24277n809eq : catRows 25392 (row 12 46 46 P) 809 24277 = block24277n809 :=
  PivotSteps.join 25392 (row 12 46 46 P) 404 405 24277 block24277n404 block24681n405 block24277n404eq block24681n405eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25086n101 := eval% (catRows 25392 (row 12 46 46 P) 101 25086)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25086n101eq : catRows 25392 (row 12 46 46 P) 101 25086 = block25086n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25187n101 := eval% (catRows 25392 (row 12 46 46 P) 101 25187)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25187n101eq : catRows 25392 (row 12 46 46 P) 101 25187 = block25187n101 := by decide +kernel
def block25086n202 := block25086n101 + (block25187n101 <<< 2564592)
theorem block25086n202eq : catRows 25392 (row 12 46 46 P) 202 25086 = block25086n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 25086 block25086n101 block25187n101 block25086n101eq block25187n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25288n101 := eval% (catRows 25392 (row 12 46 46 P) 101 25288)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25288n101eq : catRows 25392 (row 12 46 46 P) 101 25288 = block25288n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25389n102 := eval% (catRows 25392 (row 12 46 46 P) 102 25389)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25389n102eq : catRows 25392 (row 12 46 46 P) 102 25389 = block25389n102 := by decide +kernel
def block25288n203 := block25288n101 + (block25389n102 <<< 2564592)
theorem block25288n203eq : catRows 25392 (row 12 46 46 P) 203 25288 = block25288n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 25288 block25288n101 block25389n102 block25288n101eq block25389n102eq
def block25086n405 := block25086n202 + (block25288n203 <<< 5129184)
theorem block25086n405eq : catRows 25392 (row 12 46 46 P) 405 25086 = block25086n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 25086 block25086n202 block25288n203 block25086n202eq block25288n203eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25491n101 := eval% (catRows 25392 (row 12 46 46 P) 101 25491)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25491n101eq : catRows 25392 (row 12 46 46 P) 101 25491 = block25491n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25592n101 := eval% (catRows 25392 (row 12 46 46 P) 101 25592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25592n101eq : catRows 25392 (row 12 46 46 P) 101 25592 = block25592n101 := by decide +kernel
def block25491n202 := block25491n101 + (block25592n101 <<< 2564592)
theorem block25491n202eq : catRows 25392 (row 12 46 46 P) 202 25491 = block25491n202 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 101 25491 block25491n101 block25592n101 block25491n101eq block25592n101eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25693n101 := eval% (catRows 25392 (row 12 46 46 P) 101 25693)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25693n101eq : catRows 25392 (row 12 46 46 P) 101 25693 = block25693n101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25794n102 := eval% (catRows 25392 (row 12 46 46 P) 102 25794)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25794n102eq : catRows 25392 (row 12 46 46 P) 102 25794 = block25794n102 := by decide +kernel
def block25693n203 := block25693n101 + (block25794n102 <<< 2564592)
theorem block25693n203eq : catRows 25392 (row 12 46 46 P) 203 25693 = block25693n203 :=
  PivotSteps.join 25392 (row 12 46 46 P) 101 102 25693 block25693n101 block25794n102 block25693n101eq block25794n102eq
def block25491n405 := block25491n202 + (block25693n203 <<< 5129184)
theorem block25491n405eq : catRows 25392 (row 12 46 46 P) 405 25491 = block25491n405 :=
  PivotSteps.join 25392 (row 12 46 46 P) 202 203 25491 block25491n202 block25693n203 block25491n202eq block25693n203eq
def block25086n810 := block25086n405 + (block25491n405 <<< 10283760)
theorem block25086n810eq : catRows 25392 (row 12 46 46 P) 810 25086 = block25086n810 :=
  PivotSteps.join 25392 (row 12 46 46 P) 405 405 25086 block25086n405 block25491n405 block25086n405eq block25491n405eq
def block24277n1619 := block24277n809 + (block25086n810 <<< 20542128)
theorem block24277n1619eq : catRows 25392 (row 12 46 46 P) 1619 24277 = block24277n1619 :=
  PivotSteps.join 25392 (row 12 46 46 P) 809 810 24277 block24277n809 block25086n810 block24277n809eq block25086n810eq
def block22659n3237 := block22659n1618 + (block24277n1619 <<< 41084256)
theorem block22659n3237eq : catRows 25392 (row 12 46 46 P) 3237 22659 = block22659n3237 :=
  PivotSteps.join 25392 (row 12 46 46 P) 1618 1619 22659 block22659n1618 block24277n1619 block22659n1618eq block24277n1619eq
def block19422n6474 := block19422n3237 + (block22659n3237 <<< 82193904)
theorem block19422n6474eq : catRows 25392 (row 12 46 46 P) 6474 19422 = block19422n6474 :=
  PivotSteps.join 25392 (row 12 46 46 P) 3237 3237 19422 block19422n3237 block22659n3237 block19422n3237eq block22659n3237eq
def block12948n12948 := block12948n6474 + (block19422n6474 <<< 164387808)
theorem block12948n12948eq : catRows 25392 (row 12 46 46 P) 12948 12948 = block12948n12948 :=
  PivotSteps.join 25392 (row 12 46 46 P) 6474 6474 12948 block12948n6474 block19422n6474 block12948n6474eq block19422n6474eq
def block0n25896 := block0n12948 + (block12948n12948 <<< 328775616)
theorem block0n25896eq : catRows 25392 (row 12 46 46 P) 25896 0 = block0n25896 :=
  PivotSteps.join 25392 (row 12 46 46 P) 12948 12948 0 block0n12948 block12948n12948 block0n12948eq block12948n12948eq
def initialWord := block0n25896
theorem initialEq : catRows 25392 (row 12 46 46 P) 25896 0 = initialWord := block0n25896eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 25392 mask 47 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 25392 mask 47 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 25392 mask 47 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 25392 mask 47 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 25392 mask 47 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 25392 mask 47 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 25392 mask 47 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 25392 mask 47 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 25392 mask 47 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 25392 mask 47 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 25392 mask 47 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 25392 mask 47 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 25392 mask 47 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 25392 mask 47 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 25392 mask 47 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 25392 mask 47 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 25392 mask 47 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 25392 mask 47 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 25392 mask 47 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 25392 mask 47 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 25392 mask 47 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 25392 mask 47 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 25392 mask 48 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 25392 mask 48 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 25392 mask 48 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 25392 mask 48 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 25392 mask 48 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 25392 mask 48 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 25392 mask 48 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 25392 mask 48 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 25392 mask 48 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 25392 mask 48 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 25392 mask 48 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 25392 mask 48 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 25392 mask 48 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 25392 mask 48 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 25392 mask 48 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 25392 mask 48 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 25392 mask 48 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 25392 mask 48 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 25392 mask 48 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 25392 mask 48 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 25392 mask 48 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 25392 mask 48 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 25392 mask 49 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 25392 mask 49 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 25392 mask 49 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 25392 mask 49 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 25392 mask 49 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 25392 mask 49 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 25392 mask 49 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 25392 mask 49 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 25392 mask 49 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 25392 mask 49 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 25392 mask 49 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 25392 mask 49 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 25392 mask 49 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 25392 mask 49 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 25392 mask 49 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 25392 mask 49 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 25392 mask 49 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 25392 mask 49 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 25392 mask 49 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 25392 mask 49 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 25392 mask 50 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 25392 mask 50 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 25392 mask 50 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 25392 mask 50 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 25392 mask 50 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 25392 mask 50 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 25392 mask 50 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 25392 mask 50 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 25392 mask 50 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 25392 mask 50 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 25392 mask 50 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 25392 mask 50 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 25392 mask 50 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 25392 mask 50 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 25392 mask 50 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 25392 mask 50 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 25392 mask 50 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 25392 mask 50 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 25392 mask 50 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 25392 mask 50 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 25392 mask 51 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 25392 mask 51 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 25392 mask 51 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 25392 mask 51 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 25392 mask 51 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 25392 mask 51 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 25392 mask 51 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 25392 mask 51 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 25392 mask 51 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 25392 mask 51 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 25392 mask 51 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 25392 mask 51 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 25392 mask 51 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 25392 mask 51 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 25392 mask 51 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 25392 mask 51 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 25392 mask 51 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 25392 mask 51 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 25392 mask 52 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 25392 mask 52 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 25392 mask 52 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 25392 mask 52 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 25392 mask 52 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 25392 mask 52 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 25392 mask 52 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 25392 mask 52 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 25392 mask 52 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 25392 mask 52 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 25392 mask 52 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 25392 mask 52 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 25392 mask 52 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 25392 mask 52 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 25392 mask 52 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 25392 mask 52 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 25392 mask 53 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 25392 mask 53 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 25392 mask 53 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 25392 mask 53 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 25392 mask 53 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 25392 mask 53 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 25392 mask 53 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 25392 mask 53 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 25392 mask 53 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 25392 mask 53 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 25392 mask 53 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 25392 mask 53 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 25392 mask 53 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 25392 mask 53 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 25392 mask 53 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 25392 mask 53 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 25392 mask 54 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 25392 mask 54 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 25392 mask 54 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 25392 mask 54 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 25392 mask 54 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 25392 mask 54 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 25392 mask 54 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 25392 mask 54 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 25392 mask 54 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 25392 mask 54 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 25392 mask 54 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 25392 mask 54 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 25392 mask 54 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 25392 mask 54 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 25392 mask 54 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 25392 mask 54 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 25392 mask 55 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 25392 mask 55 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 25392 mask 55 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 25392 mask 55 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 25392 mask 55 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 25392 mask 55 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 25392 mask 55 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 25392 mask 55 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 25392 mask 55 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 25392 mask 55 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 25392 mask 55 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 25392 mask 55 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 25392 mask 55 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 25392 mask 55 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 25392 mask 56 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 25392 mask 56 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 25392 mask 56 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 25392 mask 56 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 25392 mask 56 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 25392 mask 56 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 25392 mask 56 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 25392 mask 56 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 25392 mask 56 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 25392 mask 56 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 25392 mask 56 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 25392 mask 56 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 25392 mask 56 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 25392 mask 56 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 25392 mask 57 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 25392 mask 57 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 25392 mask 57 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 25392 mask 57 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 25392 mask 57 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 25392 mask 57 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 25392 mask 57 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 25392 mask 57 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 25392 mask 57 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 25392 mask 57 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 25392 mask 57 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 25392 mask 57 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 25392 mask 58 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 25392 mask 58 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 25392 mask 58 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 25392 mask 58 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 25392 mask 58 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 25392 mask 58 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 25392 mask 58 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 25392 mask 58 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 25392 mask 58 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 25392 mask 58 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 25392 mask 58 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 25392 mask 58 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 25392 mask 59 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 25392 mask 59 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 25392 mask 59 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 25392 mask 59 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 25392 mask 59 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 25392 mask 59 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 25392 mask 59 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 25392 mask 59 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 25392 mask 59 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 25392 mask 59 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 25392 mask 59 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 25392 mask 59 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 25392 mask 60 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 25392 mask 60 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 25392 mask 60 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 25392 mask 60 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 25392 mask 60 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 25392 mask 60 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 25392 mask 60 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 25392 mask 60 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 25392 mask 60 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 25392 mask 60 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 25392 mask 60 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 25392 mask 60 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 25392 mask 61 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 25392 mask 61 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 25392 mask 61 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 25392 mask 61 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 25392 mask 61 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 25392 mask 61 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 25392 mask 61 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 25392 mask 61 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 25392 mask 61 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 25392 mask 61 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 25392 mask 62 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 25392 mask 62 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 25392 mask 62 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 25392 mask 62 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 25392 mask 62 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 25392 mask 62 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 25392 mask 62 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 25392 mask 62 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 25392 mask 62 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 25392 mask 62 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 25392 mask 63 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 25392 mask 63 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 25392 mask 63 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 25392 mask 63 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 25392 mask 63 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 25392 mask 63 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 25392 mask 63 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 25392 mask 63 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 25392 mask 63 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 25392 mask 63 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 25392 mask 64 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 25392 mask 64 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 25392 mask 64 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 25392 mask 64 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 25392 mask 64 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 25392 mask 64 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 25392 mask 64 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 25392 mask 64 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 25392 mask 64 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 25392 mask 64 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 25392 mask 65 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 25392 mask 65 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 25392 mask 65 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 25392 mask 65 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 25392 mask 65 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 25392 mask 65 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 25392 mask 65 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 25392 mask 65 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 25392 mask 66 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 25392 mask 66 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 25392 mask 66 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 25392 mask 66 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 25392 mask 66 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 25392 mask 66 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 25392 mask 66 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 25392 mask 66 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 25392 mask 67 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 25392 mask 67 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 25392 mask 67 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 25392 mask 67 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 25392 mask 67 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 25392 mask 67 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 25392 mask 67 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 25392 mask 67 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 25392 mask 68 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 25392 mask 68 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 25392 mask 68 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 25392 mask 68 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 25392 mask 68 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 25392 mask 68 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 25392 mask 68 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 25392 mask 68 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 25392 mask 69 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 25392 mask 69 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 25392 mask 69 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 25392 mask 69 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 25392 mask 69 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 25392 mask 69 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 25392 mask 69 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 25392 mask 69 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 25392 mask 70 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 25392 mask 70 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 25392 mask 70 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 25392 mask 70 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 25392 mask 70 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 25392 mask 70 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 25392 mask 71 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 25392 mask 71 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 25392 mask 71 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 25392 mask 71 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 25392 mask 71 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 25392 mask 71 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 25392 mask 71 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 25392 mask 71 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 25392 mask 72 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 25392 mask 72 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 25392 mask 72 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 25392 mask 72 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 25392 mask 72 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 25392 mask 72 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 25392 mask 73 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 25392 mask 73 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 25392 mask 73 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 25392 mask 73 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 25392 mask 73 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 25392 mask 73 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 25392 mask 74 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 25392 mask 74 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 25392 mask 74 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 25392 mask 74 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 25392 mask 74 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 25392 mask 74 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 25392 mask 75 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 25392 mask 75 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 25392 mask 75 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 25392 mask 75 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 25392 mask 75 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 25392 mask 75 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 25392 mask 76 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 25392 mask 76 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 25392 mask 76 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 25392 mask 76 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 25392 mask 77 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 25392 mask 77 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 25392 mask 77 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 25392 mask 77 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 25392 mask 77 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 25392 mask 77 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 25392 mask 78 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 25392 mask 78 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 25392 mask 78 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 25392 mask 78 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 25392 mask 78 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 25392 mask 78 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 25392 mask 79 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 25392 mask 79 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 25392 mask 79 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 25392 mask 79 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 25392 mask 80 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 25392 mask 80 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 25392 mask 80 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 25392 mask 80 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 25392 mask 81 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 25392 mask 81 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 25392 mask 81 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 25392 mask 81 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 25392 mask 81 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 25392 mask 81 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 25392 mask 82 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 25392 mask 82 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 25392 mask 82 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 25392 mask 82 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 25392 mask 83 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 25392 mask 83 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 25392 mask 83 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 25392 mask 83 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 25392 mask 84 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 25392 mask 84 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 25392 mask 84 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 25392 mask 84 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 25392 mask 85 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 25392 mask 85 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 25392 mask 85 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 25392 mask 85 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 25392 mask 86 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 25392 mask 86 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 25392 mask 86 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 25392 mask 86 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 25392 mask 87 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 25392 mask 87 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 25392 mask 87 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 25392 mask 87 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 25392 mask 88 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 25392 mask 88 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 25392 mask 88 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 25392 mask 88 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 25392 mask 89 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 25392 mask 89 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 25392 mask 90 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 25392 mask 90 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 25392 mask 90 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 25392 mask 90 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 25392 mask 91 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 25392 mask 91 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 25392 mask 92 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 25392 mask 92 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 25392 mask 92 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 25392 mask 92 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 25392 mask 93 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 25392 mask 93 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 25392 mask 93 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 25392 mask 93 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 25392 mask 94 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 25392 mask 94 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 25392 mask 95 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 25392 mask 95 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 25392 mask 96 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 25392 mask 96 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 25392 mask 96 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 25392 mask 96 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 25392 mask 97 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 25392 mask 97 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 25392 mask 98 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 25392 mask 98 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 25392 mask 99 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 25392 mask 99 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 25392 mask 99 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 25392 mask 99 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 25392 mask 100 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 25392 mask 100 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 25392 mask 101 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 25392 mask 101 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 25392 mask 102 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 25392 mask 102 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 25392 mask 103 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 25392 mask 103 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 25392 mask 104 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 25392 mask 104 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 25392 mask 105 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 25392 mask 105 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 25392 mask 106 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 25392 mask 106 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 25392 mask 107 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 25392 mask 107 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 25392 mask 108 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 25392 mask 108 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 25392 mask 109 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 25392 mask 109 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 25392 mask 110 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 25392 mask 110 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 25392 mask 111 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 25392 mask 111 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 25392 mask 112 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 25392 mask 112 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 25392 mask 113 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 25392 mask 113 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 25392 mask 114 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 25392 mask 114 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 25392 mask 116 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 25392 mask 116 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 25392 mask 117 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 25392 mask 117 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 25392 mask 118 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 25392 mask 118 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 25392 mask 120 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 25392 mask 120 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 25392 mask 121 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 25392 mask 121 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 25392 mask 123 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 25392 mask 123 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 25392 mask 124 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 25392 mask 124 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 25392 mask 126 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 25392 mask 126 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 25392 mask 127 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 25392 mask 127 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 25392 mask 129 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 25392 mask 129 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 25392 mask 131 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 25392 mask 131 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 25392 mask 133 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 25392 mask 133 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 25392 mask 135 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 25392 mask 135 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 25392 mask 137 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 25392 mask 137 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 25392 mask 139 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 25392 mask 139 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 25392 mask 141 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 25392 mask 141 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 25392 mask 144 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 25392 mask 144 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 25392 mask 146 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 25392 mask 146 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 25392 mask 149 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 25392 mask 149 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 25392 mask 151 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 25392 mask 151 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 25392 mask 154 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 25392 mask 154 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 25392 mask 157 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 25392 mask 157 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 25392 mask 161 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 25392 mask 161 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 25392 mask 164 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 25392 mask 164 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 25392 mask 168 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 25392 mask 168 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 25392 mask 172 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 25392 mask 172 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 25392 mask 176 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 25392 mask 176 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 25392 mask 181 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 25392 mask 181 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 25392 mask 186 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 25392 mask 186 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 25392 mask 191 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 25392 mask 191 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 25392 mask 197 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 25392 mask 197 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 25392 mask 204 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 25392 mask 204 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 25392 mask 211 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 25392 mask 211 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 25392 mask 219 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 25392 mask 219 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 25392 mask 228 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 25392 mask 228 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 25392 mask 238 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 25392 mask 238 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 25392 mask 250 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 25392 mask 250 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 25392 mask 264 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 25392 mask 264 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 25392 mask 280 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 25392 mask 280 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 25392 mask 299 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 25392 mask 299 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 25392 mask 323 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 25392 mask 323 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 25392 mask 353 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 25392 mask 353 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 25392 mask 393 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 25392 mask 393 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 25392 mask 450 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 25392 mask 450 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 25392 mask 540 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 25392 mask 540 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 25392 mask 711 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 25392 mask 711 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 25392 mask 1001 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 25392 mask 1001 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 25392 mask 1 z279 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 46 46 249 P 25889 ops=true :=
  PivotSteps.verify_of_pass 12 46 46 249 P 25889 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 25392 mask 47 25842 z0 z1 step0 (PivotSteps.append 25392 mask 47 25795 z1 z2 step1 (PivotSteps.append 25392 mask 47 25748 z2 z3 step2 (PivotSteps.append 25392 mask 47 25701 z3 z4 step3 (PivotSteps.append 25392 mask 47 25654 z4 z5 step4 (PivotSteps.append 25392 mask 47 25607 z5 z6 step5 (PivotSteps.append 25392 mask 47 25560 z6 z7 step6 (PivotSteps.append 25392 mask 47 25513 z7 z8 step7 (PivotSteps.append 25392 mask 47 25466 z8 z9 step8 (PivotSteps.append 25392 mask 47 25419 z9 z10 step9 (PivotSteps.append 25392 mask 47 25372 z10 z11 step10 (PivotSteps.append 25392 mask 48 25324 z11 z12 step11 (PivotSteps.append 25392 mask 48 25276 z12 z13 step12 (PivotSteps.append 25392 mask 48 25228 z13 z14 step13 (PivotSteps.append 25392 mask 48 25180 z14 z15 step14 (PivotSteps.append 25392 mask 48 25132 z15 z16 step15 (PivotSteps.append 25392 mask 48 25084 z16 z17 step16 (PivotSteps.append 25392 mask 48 25036 z17 z18 step17 (PivotSteps.append 25392 mask 48 24988 z18 z19 step18 (PivotSteps.append 25392 mask 48 24940 z19 z20 step19 (PivotSteps.append 25392 mask 48 24892 z20 z21 step20 (PivotSteps.append 25392 mask 48 24844 z21 z22 step21 (PivotSteps.append 25392 mask 49 24795 z22 z23 step22 (PivotSteps.append 25392 mask 49 24746 z23 z24 step23 (PivotSteps.append 25392 mask 49 24697 z24 z25 step24 (PivotSteps.append 25392 mask 49 24648 z25 z26 step25 (PivotSteps.append 25392 mask 49 24599 z26 z27 step26 (PivotSteps.append 25392 mask 49 24550 z27 z28 step27 (PivotSteps.append 25392 mask 49 24501 z28 z29 step28 (PivotSteps.append 25392 mask 49 24452 z29 z30 step29 (PivotSteps.append 25392 mask 49 24403 z30 z31 step30 (PivotSteps.append 25392 mask 49 24354 z31 z32 step31 (PivotSteps.append 25392 mask 50 24304 z32 z33 step32 (PivotSteps.append 25392 mask 50 24254 z33 z34 step33 (PivotSteps.append 25392 mask 50 24204 z34 z35 step34 (PivotSteps.append 25392 mask 50 24154 z35 z36 step35 (PivotSteps.append 25392 mask 50 24104 z36 z37 step36 (PivotSteps.append 25392 mask 50 24054 z37 z38 step37 (PivotSteps.append 25392 mask 50 24004 z38 z39 step38 (PivotSteps.append 25392 mask 50 23954 z39 z40 step39 (PivotSteps.append 25392 mask 50 23904 z40 z41 step40 (PivotSteps.append 25392 mask 50 23854 z41 z42 step41 (PivotSteps.append 25392 mask 51 23803 z42 z43 step42 (PivotSteps.append 25392 mask 51 23752 z43 z44 step43 (PivotSteps.append 25392 mask 51 23701 z44 z45 step44 (PivotSteps.append 25392 mask 51 23650 z45 z46 step45 (PivotSteps.append 25392 mask 51 23599 z46 z47 step46 (PivotSteps.append 25392 mask 51 23548 z47 z48 step47 (PivotSteps.append 25392 mask 51 23497 z48 z49 step48 (PivotSteps.append 25392 mask 51 23446 z49 z50 step49 (PivotSteps.append 25392 mask 51 23395 z50 z51 step50 (PivotSteps.append 25392 mask 52 23343 z51 z52 step51 (PivotSteps.append 25392 mask 52 23291 z52 z53 step52 (PivotSteps.append 25392 mask 52 23239 z53 z54 step53 (PivotSteps.append 25392 mask 52 23187 z54 z55 step54 (PivotSteps.append 25392 mask 52 23135 z55 z56 step55 (PivotSteps.append 25392 mask 52 23083 z56 z57 step56 (PivotSteps.append 25392 mask 52 23031 z57 z58 step57 (PivotSteps.append 25392 mask 52 22979 z58 z59 step58 (PivotSteps.append 25392 mask 53 22926 z59 z60 step59 (PivotSteps.append 25392 mask 53 22873 z60 z61 step60 (PivotSteps.append 25392 mask 53 22820 z61 z62 step61 (PivotSteps.append 25392 mask 53 22767 z62 z63 step62 (PivotSteps.append 25392 mask 53 22714 z63 z64 step63 (PivotSteps.append 25392 mask 53 22661 z64 z65 step64 (PivotSteps.append 25392 mask 53 22608 z65 z66 step65 (PivotSteps.append 25392 mask 53 22555 z66 z67 step66 (PivotSteps.append 25392 mask 54 22501 z67 z68 step67 (PivotSteps.append 25392 mask 54 22447 z68 z69 step68 (PivotSteps.append 25392 mask 54 22393 z69 z70 step69 (PivotSteps.append 25392 mask 54 22339 z70 z71 step70 (PivotSteps.append 25392 mask 54 22285 z71 z72 step71 (PivotSteps.append 25392 mask 54 22231 z72 z73 step72 (PivotSteps.append 25392 mask 54 22177 z73 z74 step73 (PivotSteps.append 25392 mask 54 22123 z74 z75 step74 (PivotSteps.append 25392 mask 55 22068 z75 z76 step75 (PivotSteps.append 25392 mask 55 22013 z76 z77 step76 (PivotSteps.append 25392 mask 55 21958 z77 z78 step77 (PivotSteps.append 25392 mask 55 21903 z78 z79 step78 (PivotSteps.append 25392 mask 55 21848 z79 z80 step79 (PivotSteps.append 25392 mask 55 21793 z80 z81 step80 (PivotSteps.append 25392 mask 55 21738 z81 z82 step81 (PivotSteps.append 25392 mask 56 21682 z82 z83 step82 (PivotSteps.append 25392 mask 56 21626 z83 z84 step83 (PivotSteps.append 25392 mask 56 21570 z84 z85 step84 (PivotSteps.append 25392 mask 56 21514 z85 z86 step85 (PivotSteps.append 25392 mask 56 21458 z86 z87 step86 (PivotSteps.append 25392 mask 56 21402 z87 z88 step87 (PivotSteps.append 25392 mask 56 21346 z88 z89 step88 (PivotSteps.append 25392 mask 57 21289 z89 z90 step89 (PivotSteps.append 25392 mask 57 21232 z90 z91 step90 (PivotSteps.append 25392 mask 57 21175 z91 z92 step91 (PivotSteps.append 25392 mask 57 21118 z92 z93 step92 (PivotSteps.append 25392 mask 57 21061 z93 z94 step93 (PivotSteps.append 25392 mask 57 21004 z94 z95 step94 (PivotSteps.append 25392 mask 58 20946 z95 z96 step95 (PivotSteps.append 25392 mask 58 20888 z96 z97 step96 (PivotSteps.append 25392 mask 58 20830 z97 z98 step97 (PivotSteps.append 25392 mask 58 20772 z98 z99 step98 (PivotSteps.append 25392 mask 58 20714 z99 z100 step99 (PivotSteps.append 25392 mask 58 20656 z100 z101 step100 (PivotSteps.append 25392 mask 59 20597 z101 z102 step101 (PivotSteps.append 25392 mask 59 20538 z102 z103 step102 (PivotSteps.append 25392 mask 59 20479 z103 z104 step103 (PivotSteps.append 25392 mask 59 20420 z104 z105 step104 (PivotSteps.append 25392 mask 59 20361 z105 z106 step105 (PivotSteps.append 25392 mask 59 20302 z106 z107 step106 (PivotSteps.append 25392 mask 60 20242 z107 z108 step107 (PivotSteps.append 25392 mask 60 20182 z108 z109 step108 (PivotSteps.append 25392 mask 60 20122 z109 z110 step109 (PivotSteps.append 25392 mask 60 20062 z110 z111 step110 (PivotSteps.append 25392 mask 60 20002 z111 z112 step111 (PivotSteps.append 25392 mask 60 19942 z112 z113 step112 (PivotSteps.append 25392 mask 61 19881 z113 z114 step113 (PivotSteps.append 25392 mask 61 19820 z114 z115 step114 (PivotSteps.append 25392 mask 61 19759 z115 z116 step115 (PivotSteps.append 25392 mask 61 19698 z116 z117 step116 (PivotSteps.append 25392 mask 61 19637 z117 z118 step117 (PivotSteps.append 25392 mask 62 19575 z118 z119 step118 (PivotSteps.append 25392 mask 62 19513 z119 z120 step119 (PivotSteps.append 25392 mask 62 19451 z120 z121 step120 (PivotSteps.append 25392 mask 62 19389 z121 z122 step121 (PivotSteps.append 25392 mask 62 19327 z122 z123 step122 (PivotSteps.append 25392 mask 63 19264 z123 z124 step123 (PivotSteps.append 25392 mask 63 19201 z124 z125 step124 (PivotSteps.append 25392 mask 63 19138 z125 z126 step125 (PivotSteps.append 25392 mask 63 19075 z126 z127 step126 (PivotSteps.append 25392 mask 63 19012 z127 z128 step127 (PivotSteps.append 25392 mask 64 18948 z128 z129 step128 (PivotSteps.append 25392 mask 64 18884 z129 z130 step129 (PivotSteps.append 25392 mask 64 18820 z130 z131 step130 (PivotSteps.append 25392 mask 64 18756 z131 z132 step131 (PivotSteps.append 25392 mask 64 18692 z132 z133 step132 (PivotSteps.append 25392 mask 65 18627 z133 z134 step133 (PivotSteps.append 25392 mask 65 18562 z134 z135 step134 (PivotSteps.append 25392 mask 65 18497 z135 z136 step135 (PivotSteps.append 25392 mask 65 18432 z136 z137 step136 (PivotSteps.append 25392 mask 66 18366 z137 z138 step137 (PivotSteps.append 25392 mask 66 18300 z138 z139 step138 (PivotSteps.append 25392 mask 66 18234 z139 z140 step139 (PivotSteps.append 25392 mask 66 18168 z140 z141 step140 (PivotSteps.append 25392 mask 67 18101 z141 z142 step141 (PivotSteps.append 25392 mask 67 18034 z142 z143 step142 (PivotSteps.append 25392 mask 67 17967 z143 z144 step143 (PivotSteps.append 25392 mask 67 17900 z144 z145 step144 (PivotSteps.append 25392 mask 68 17832 z145 z146 step145 (PivotSteps.append 25392 mask 68 17764 z146 z147 step146 (PivotSteps.append 25392 mask 68 17696 z147 z148 step147 (PivotSteps.append 25392 mask 68 17628 z148 z149 step148 (PivotSteps.append 25392 mask 69 17559 z149 z150 step149 (PivotSteps.append 25392 mask 69 17490 z150 z151 step150 (PivotSteps.append 25392 mask 69 17421 z151 z152 step151 (PivotSteps.append 25392 mask 69 17352 z152 z153 step152 (PivotSteps.append 25392 mask 70 17282 z153 z154 step153 (PivotSteps.append 25392 mask 70 17212 z154 z155 step154 (PivotSteps.append 25392 mask 70 17142 z155 z156 step155 (PivotSteps.append 25392 mask 71 17071 z156 z157 step156 (PivotSteps.append 25392 mask 71 17000 z157 z158 step157 (PivotSteps.append 25392 mask 71 16929 z158 z159 step158 (PivotSteps.append 25392 mask 71 16858 z159 z160 step159 (PivotSteps.append 25392 mask 72 16786 z160 z161 step160 (PivotSteps.append 25392 mask 72 16714 z161 z162 step161 (PivotSteps.append 25392 mask 72 16642 z162 z163 step162 (PivotSteps.append 25392 mask 73 16569 z163 z164 step163 (PivotSteps.append 25392 mask 73 16496 z164 z165 step164 (PivotSteps.append 25392 mask 73 16423 z165 z166 step165 (PivotSteps.append 25392 mask 74 16349 z166 z167 step166 (PivotSteps.append 25392 mask 74 16275 z167 z168 step167 (PivotSteps.append 25392 mask 74 16201 z168 z169 step168 (PivotSteps.append 25392 mask 75 16126 z169 z170 step169 (PivotSteps.append 25392 mask 75 16051 z170 z171 step170 (PivotSteps.append 25392 mask 75 15976 z171 z172 step171 (PivotSteps.append 25392 mask 76 15900 z172 z173 step172 (PivotSteps.append 25392 mask 76 15824 z173 z174 step173 (PivotSteps.append 25392 mask 77 15747 z174 z175 step174 (PivotSteps.append 25392 mask 77 15670 z175 z176 step175 (PivotSteps.append 25392 mask 77 15593 z176 z177 step176 (PivotSteps.append 25392 mask 78 15515 z177 z178 step177 (PivotSteps.append 25392 mask 78 15437 z178 z179 step178 (PivotSteps.append 25392 mask 78 15359 z179 z180 step179 (PivotSteps.append 25392 mask 79 15280 z180 z181 step180 (PivotSteps.append 25392 mask 79 15201 z181 z182 step181 (PivotSteps.append 25392 mask 80 15121 z182 z183 step182 (PivotSteps.append 25392 mask 80 15041 z183 z184 step183 (PivotSteps.append 25392 mask 81 14960 z184 z185 step184 (PivotSteps.append 25392 mask 81 14879 z185 z186 step185 (PivotSteps.append 25392 mask 81 14798 z186 z187 step186 (PivotSteps.append 25392 mask 82 14716 z187 z188 step187 (PivotSteps.append 25392 mask 82 14634 z188 z189 step188 (PivotSteps.append 25392 mask 83 14551 z189 z190 step189 (PivotSteps.append 25392 mask 83 14468 z190 z191 step190 (PivotSteps.append 25392 mask 84 14384 z191 z192 step191 (PivotSteps.append 25392 mask 84 14300 z192 z193 step192 (PivotSteps.append 25392 mask 85 14215 z193 z194 step193 (PivotSteps.append 25392 mask 85 14130 z194 z195 step194 (PivotSteps.append 25392 mask 86 14044 z195 z196 step195 (PivotSteps.append 25392 mask 86 13958 z196 z197 step196 (PivotSteps.append 25392 mask 87 13871 z197 z198 step197 (PivotSteps.append 25392 mask 87 13784 z198 z199 step198 (PivotSteps.append 25392 mask 88 13696 z199 z200 step199 (PivotSteps.append 25392 mask 88 13608 z200 z201 step200 (PivotSteps.append 25392 mask 89 13519 z201 z202 step201 (PivotSteps.append 25392 mask 90 13429 z202 z203 step202 (PivotSteps.append 25392 mask 90 13339 z203 z204 step203 (PivotSteps.append 25392 mask 91 13248 z204 z205 step204 (PivotSteps.append 25392 mask 92 13156 z205 z206 step205 (PivotSteps.append 25392 mask 92 13064 z206 z207 step206 (PivotSteps.append 25392 mask 93 12971 z207 z208 step207 (PivotSteps.append 25392 mask 93 12878 z208 z209 step208 (PivotSteps.append 25392 mask 94 12784 z209 z210 step209 (PivotSteps.append 25392 mask 95 12689 z210 z211 step210 (PivotSteps.append 25392 mask 96 12593 z211 z212 step211 (PivotSteps.append 25392 mask 96 12497 z212 z213 step212 (PivotSteps.append 25392 mask 97 12400 z213 z214 step213 (PivotSteps.append 25392 mask 98 12302 z214 z215 step214 (PivotSteps.append 25392 mask 99 12203 z215 z216 step215 (PivotSteps.append 25392 mask 99 12104 z216 z217 step216 (PivotSteps.append 25392 mask 100 12004 z217 z218 step217 (PivotSteps.append 25392 mask 101 11903 z218 z219 step218 (PivotSteps.append 25392 mask 102 11801 z219 z220 step219 (PivotSteps.append 25392 mask 103 11698 z220 z221 step220 (PivotSteps.append 25392 mask 104 11594 z221 z222 step221 (PivotSteps.append 25392 mask 105 11489 z222 z223 step222 (PivotSteps.append 25392 mask 106 11383 z223 z224 step223 (PivotSteps.append 25392 mask 107 11276 z224 z225 step224 (PivotSteps.append 25392 mask 108 11168 z225 z226 step225 (PivotSteps.append 25392 mask 109 11059 z226 z227 step226 (PivotSteps.append 25392 mask 110 10949 z227 z228 step227 (PivotSteps.append 25392 mask 111 10838 z228 z229 step228 (PivotSteps.append 25392 mask 112 10726 z229 z230 step229 (PivotSteps.append 25392 mask 113 10613 z230 z231 step230 (PivotSteps.append 25392 mask 114 10499 z231 z232 step231 (PivotSteps.append 25392 mask 116 10383 z232 z233 step232 (PivotSteps.append 25392 mask 117 10266 z233 z234 step233 (PivotSteps.append 25392 mask 118 10148 z234 z235 step234 (PivotSteps.append 25392 mask 120 10028 z235 z236 step235 (PivotSteps.append 25392 mask 121 9907 z236 z237 step236 (PivotSteps.append 25392 mask 123 9784 z237 z238 step237 (PivotSteps.append 25392 mask 124 9660 z238 z239 step238 (PivotSteps.append 25392 mask 126 9534 z239 z240 step239 (PivotSteps.append 25392 mask 127 9407 z240 z241 step240 (PivotSteps.append 25392 mask 129 9278 z241 z242 step241 (PivotSteps.append 25392 mask 131 9147 z242 z243 step242 (PivotSteps.append 25392 mask 133 9014 z243 z244 step243 (PivotSteps.append 25392 mask 135 8879 z244 z245 step244 (PivotSteps.append 25392 mask 137 8742 z245 z246 step245 (PivotSteps.append 25392 mask 139 8603 z246 z247 step246 (PivotSteps.append 25392 mask 141 8462 z247 z248 step247 (PivotSteps.append 25392 mask 144 8318 z248 z249 step248 (PivotSteps.append 25392 mask 146 8172 z249 z250 step249 (PivotSteps.append 25392 mask 149 8023 z250 z251 step250 (PivotSteps.append 25392 mask 151 7872 z251 z252 step251 (PivotSteps.append 25392 mask 154 7718 z252 z253 step252 (PivotSteps.append 25392 mask 157 7561 z253 z254 step253 (PivotSteps.append 25392 mask 161 7400 z254 z255 step254 (PivotSteps.append 25392 mask 164 7236 z255 z256 step255 (PivotSteps.append 25392 mask 168 7068 z256 z257 step256 (PivotSteps.append 25392 mask 172 6896 z257 z258 step257 (PivotSteps.append 25392 mask 176 6720 z258 z259 step258 (PivotSteps.append 25392 mask 181 6539 z259 z260 step259 (PivotSteps.append 25392 mask 186 6353 z260 z261 step260 (PivotSteps.append 25392 mask 191 6162 z261 z262 step261 (PivotSteps.append 25392 mask 197 5965 z262 z263 step262 (PivotSteps.append 25392 mask 204 5761 z263 z264 step263 (PivotSteps.append 25392 mask 211 5550 z264 z265 step264 (PivotSteps.append 25392 mask 219 5331 z265 z266 step265 (PivotSteps.append 25392 mask 228 5103 z266 z267 step266 (PivotSteps.append 25392 mask 238 4865 z267 z268 step267 (PivotSteps.append 25392 mask 250 4615 z268 z269 step268 (PivotSteps.append 25392 mask 264 4351 z269 z270 step269 (PivotSteps.append 25392 mask 280 4071 z270 z271 step270 (PivotSteps.append 25392 mask 299 3772 z271 z272 step271 (PivotSteps.append 25392 mask 323 3449 z272 z273 step272 (PivotSteps.append 25392 mask 353 3096 z273 z274 step273 (PivotSteps.append 25392 mask 393 2703 z274 z275 step274 (PivotSteps.append 25392 mask 450 2253 z275 z276 step275 (PivotSteps.append 25392 mask 540 1713 z276 z277 step276 (PivotSteps.append 25392 mask 711 1002 z277 z278 step277 (PivotSteps.append 25392 mask 1001 1 z278 z279 step278 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex25392

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness25392 : BoundedSquare 12 46 :=
  LiftTwo.bounded 12 46 Ex25392.P 25889 Ex25392.ops (by decide) (by decide) Ex25392.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness25392
