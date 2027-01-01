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
namespace Friedland.Binary.Ex29952
def P : Array Point := #[(6918,196838784629105,22976860368527),(3156,110135795841666,196665150365177),(6210,73221458688815,228076298464872),(7293,254564251617215,99299586785914),(3446,132356854384332,9901665450984),(332,253977901699523,131248238167028),(2122,160378023683063,129164212283477),(7910,196383812315443,28561734523240),(4189,57254803024915,219028174680567),(3981,215989466677177,5691481786757),(3318,221981339053356,168405807114266),(7523,44533125189473,37351687320668),(6421,45586118983442,91171976476826),(6799,149032540425074,197053551769728),(2485,32990720494512,182675907587993),(7929,259358458335750,54878286068639),(3905,187352668143110,220513857662141),(2934,3715897555034,218836213396557),(4780,191763725447542,31243698018086),(7305,253353291386720,16934546135096),(7440,246237214367582,197261878415019),(1790,258258567929380,172917389895907),(4135,182657706814657,262876189113768),(1141,109394350983912,183091611981923),(2309,185103803283049,272885576085256),(1145,43182678941572,200865666974417),(6192,194448462151416,83423821420693),(777,128900611901131,239009726955077),(5066,22259705565596,269784621660479),(6549,208015298830479,109113265267120),(2053,153210269647857,82698733461557),(8088,37951537411476,209920464593436),(7453,214530352820130,269525830233977),(4363,135626275965144,276800682225707),(8051,171735780127836,34217189480851),(5777,189546733133294,242191139973562),(6638,166148057635845,280305824289044),(4931,251062085249963,10746820470898),(7391,240314732072094,110345363956038),(1204,37252918862949,104588658079765),(2541,87341233525872,53617326397893),(810,210678402324728,100362457035405),(5979,233312993365021,177896641561934),(605,22723172301702,269230348530811),(7364,167357702202416,253867118663186),(6968,196633018708664,11256827058745),(5604,45055643179382,71882660729075),(2705,62793450151250,7502882971019),(3868,126137337158512,146385133195456),(4586,199945238811762,160230912588183),(825,189652335837009,246537873606367),(2899,246159900827403,64640185429194),(3557,8879477262766,218519747563185),(2591,245356029475210,249017133158845),(5005,159728553106221,176608577491176),(5247,217348616283451,141419440667193),(7480,199568499518306,147410572611134),(1676,46630660849904,142736452511475),(7919,17980645874148,266130369865333),(4527,197457939837441,41004540017045),(3908,125637060601269,251029783077572),(3627,249088894240845,118796931447266),(7089,255591301607462,23656348641015),(4271,170005806726060,29488969523185),(2134,20424651584,17709935326756),(511,10955962819681,116857896297526),(6595,91746920626256,43953723866143),(7525,235799339797659,268683422841602),(4495,14033663442918,222741430796978),(7504,231575226523921,121339039721078),(116,274207355245030,117380109375689),(765,116852369550558,139784135041167),(5896,154404881750621,243210766390938),(6883,271072563430199,91340907316748),(3268,275443266755270,71097696948284),(5819,235721048594610,99218376825372),(6758,36737971514926,34162471935147),(6432,4148881806647,194718180312695),(5474,267273245652885,97233890789592),(5123,117513219418316,50076517827547),(10,954840710188,233697803306028),(5013,4021006470517,64879665693700),(4044,212445048245771,102966768594015),(6784,275913004187996,167924934209831),(7108,190210455275156,40333580183944),(2730,172281997405842,907131358343),(1999,53605906801942,185496222116735),(5983,171236561812563,206071129668275),(2665,55876018127453,253583193928890),(5765,85125709154030,210535530971575),(7131,193807306781431,82545007319300),(516,51294702139584,194065387704381),(1566,133870265921820,262555751642766),(7513,259737519894552,65543798740368),(4650,176662298616191,39938296049362),(1817,6146447576509,127801849983030),(1955,257235361178977,134175261042849),(6582,225131246280921,199137638078835),(7927,32589319955733,72683556193231),(1168,72197804791080,7860349174728),(6580,183962612259182,58583210118767),(4449,230040685474155,94297562792065),(3670,181533882825441,270473303608694),(748,32398428895095,83413816700434),(660,43473108629502,247252407257953),(8137,239600241335711,155713859563043),(2622,11905729120643,92039585423161),(7169,57909218699407,166920399461360),(4162,73090383334912,22746116527806),(8176,88586098599637,150088072738346),(7642,103272258862553,86627690122142),(4009,159729569334891,106000464611311),(894,239096147214772,41355800612007),(2470,238229131415310,35252858256045),(4516,270556092386474,62718567286235),(2385,171024314926588,143083897242259),(5789,139185524951944,66611690777919),(1023,181310808986151,51774777878192),(4485,129106299061027,104837106819179),(2726,122568231111484,186673966550514),(6673,245278591997366,242339433376112),(7556,50184708273001,169222279402285),(4427,105712922740090,110844604235126),(1665,81920432921464,197641844728701),(7896,38968276489312,37160371484512),(4942,76382347031654,84269063228938),(4483,95001813598342,117306512358322),(4814,103357484416590,260759236525051),(2357,26378480096285,166370464280733),(3646,219384087310717,83886819545031),(751,10040003761651,99800595838174),(4885,75887954118344,69819351527725),(6537,42057023538120,178109909247194),(3154,164230881785959,179312175583323),(2598,101585810010552,148962131391458),(4716,278461605287511,105952796719452),(1984,36492397868944,2372576983654),(2379,32338068945086,270765120244204),(1507,205623612568111,253685370849680),(1552,262827258241213,124211831471800),(6730,86659762390896,104591919723749),(1530,241231904466760,268058758641893),(271,205099819769514,25630092301855),(5020,85190980669927,52205113886994),(8039,235189845759962,30574998227520),(5380,84225719660285,31569199203758),(2131,30581948363265,170448174513411),(3904,157857654918372,43313406010669),(566,135441401366550,197765186465770),(736,94877863403114,261281956746273),(5561,224583156356618,52181270412892),(6207,228651071843429,118699013184142),(1067,34992574532895,49183524714731),(7183,32652399045145,270081493444425),(1226,140100542967117,95809783012045),(7565,10644760914763,147312813152028),(317,94314483516893,100026105679256),(6902,193405533070348,177757797624269),(658,43816802804319,24346611831529),(7358,46883518069350,212521352479474),(5729,158890711984801,82958167948976),(7562,226900440347034,233671998622483),(6795,279082570665048,126408184635130),(4429,24466877680381,130045677237101),(5600,227367261473430,61564094621337),(3206,55740449220514,32217831993276),(6864,62224411882447,275508273428220),(5778,108315042901510,84768175746325),(4298,27603788531229,171461731074632),(2258,156634853710100,119400761793356),(4275,81576542956967,211487223164841),(6649,259001339333726,26051001447823),(1930,221884404080426,140083271114563),(6959,201088585909262,270474535059282),(1763,61150366975466,153047862615963),(7333,23546827651382,114086194060023),(5567,61960780183651,177911633272642),(4832,281225819039503,6085900003983),(6761,164726001331486,76017145139738),(7781,46891495590196,188166312777743),(3436,54028245696580,68893625316),(4749,32372708343276,112146993050616),(2255,231365867536013,250669435886941),(3692,240058021151335,199838736370757),(4036,7776905890648,125139868952551),(5409,148004156454328,210131713179715),(5253,211791071990921,99592786603131),(8162,56769490104662,245248144747599),(5737,139917660317594,189308222195968),(7512,72191519508884,55181348007730),(8049,180423876224910,23998539548886),(6499,280641933879477,19830016266376),(2928,224459062351968,73885430055540),(675,175476111104613,150204908834606),(2657,29451219336433,33265981525727),(945,129030257781281,241916310076305),(3985,101792348550126,250706900651009),(4810,232776689273919,214486028103447),(5163,29481305495925,19164846537093),(2747,167830093481935,242332426457908),(6923,137335801196122,79586988212328),(1560,158725448772799,37836599580959),(1991,179681700184932,147229649172665),(133,119132428164041,59187342883329),(5993,146715557370396,29641851551421),(2221,191209776802864,268991271173071),(960,249889430934021,153002345545944),(5779,234618268467778,208694193557740),(1807,280961721422452,254467271233998),(3048,178754385563019,78425193053938),(6510,246207583196678,124512357133133),(1397,152785739166671,159941884023144),(2725,262141652888885,38790550372469),(3491,2732538823578,34704010362076),(6684,198605043969443,33924645433174),(510,210272848101737,112933508300766),(6416,89583994102788,131716300660445),(1199,90588669031631,157514229903604),(7007,147802861892270,84149869411156),(5716,246145212964670,177924835871019),(1793,169613656785754,208952189033570),(371,43885048833020,61363980630673),(6694,106682015492157,137599914738363),(4702,82861012817807,141178558714529),(5196,198825710418381,138685860818995),(7455,132417308012145,269773991381697),(7672,225163945503102,124966627096412),(4377,145389301476386,40197888208677),(4933,257697474669644,139477968621567),(5576,18674687092728,249761163278513),(607,36731527072400,60720620448989),(219,84568080571471,100034193013817),(1020,213610264115715,110047677259184),(5202,126267073325597,279473043255305),(1545,242602647606534,238190339724071),(4968,225361919146969,275537299649382),(6801,244513127336122,193342533226628),(4719,129685060393309,22904489830409),(981,104517894278784,267205748007157),(3205,107586804754677,260256729968662),(750,149129429638559,111216756528303),(3033,9463970867492,101687673288610),(6831,25514570501770,32693467914725),(8033,223534487362102,1054933633095),(951,145804712718379,76093934230880),(299,168924318677116,180250642650063),(4961,21496270654173,82341823159273),(178,120013184376764,253530747386111),(1595,212407202954969,39596277115170),(7873,81532249393483,161244890383683),(7952,253650183195377,53817176843516),(1516,117611660495047,122162207748527),(5883,273747581917802,201633514206520),(1015,237986208962828,108122924889540),(3926,273661533723760,93081253890349),(1726,170975727009846,182396187389438),(5957,65745582919120,193509310002842),(6560,243416632910476,41663052242810),(501,5767273750562,262682120927402),(7676,249179644371884,41518198275183),(5566,208499188418110,88968203827426),(187,85127033357291,58790067356375),(4459,160513694723737,52587194710521),(3487,93639969882204,98283644133861),(5084,138908114126610,276826917308846),(832,73748281643490,120269344428571),(6848,232224341686745,138473211000307),(2130,217434019897030,205417073911960),(574,108131849305004,223936245424093),(1810,107996136775332,123644361166924),(590,46102446354617,57496469642335),(5300,263327197926768,199847347411141),(2467,67255439726802,254962357452878),(2870,205322144620315,9364696645517),(3573,94020398677561,178220673095528),(1478,265107094832423,245165686789572),(4126,135480602719671,102345577806728),(3827,39661522732257,209178036989340),(323,250501784969781,190699288447774),(4887,169440167780609,65602075114180)]
def ops : ℕ := 0x3ffffffffffe001bfff80010006002c00100040018001c0028009001e0028004000d001c004000880120028004c00a8016002e006000c801b003a006800e001e003e00800118024004200880128029fffe0098014002b006000b00168027005400bc019002e006200cc01a8034006c00e001b8039007800e801f8040007c010401d8044007a010c0210045008e011802480480094012c026804c009e0140028804e00aa0148029805700a8015802c805c00b00168030005d00bc019c030805b00c7fffc02f806600c80194031006900d401ac034006c00da01c0037007100e401d4037807300ee01d003c807600f001ec03d007d00fc01f003f8080010202080418084010c021404480870114022c044008c011c0234048008f0123fffc0490093012a025c04a00960130027004d00990136028404f80a30140029004f009d014c029405100a7015602a805480ac015002b405700af016002cc05880b5016402d005b00b8016e02e805d80bd017802f805c80bf0180030806580c3018c031006380c1018a032806400c9019a0333fff80ce019e034c06b00d001a2035406c00d701b6034806d00d401b8037406c80df01bc038807000e301c2039c07200e601d603a007280ec01da03b807a00e901d403c007780f101e403cc07a80f601f203dc07d00f801f603f807e0101fffe03f407f8102020604000828104020e0418084010b02140430084810f021a044408701150220044c0890114022c045c08c01190238046c08d011d023e04780910123024204800928126025004900950129024e04ac096812c025c04c40980132026604bc09a8136026804e409d0138fffe04dc09e013f027c04f409d8140028a05080a2014a028c051c0a081480286052c0a4814c029a05380a7815102a005480ab015302b205500ae015802ae05680ae815502be05780ad816002c205900b1816602ca05880b50167fffe05a00b4816b02da05b80b6016f02e205c00b9817202ec05d00ba817802ee05e40be017b02f405f80c0018102fa06080c18185030805fc0c38186031006300c4818a031606380c6818f032406400ca0198032c064c0cb8191032a06640ce01a2033606740cf019f033406840d001a4fffe069c0d181a5035206a80d301a8035806b40d781ab035c06cc0da01b2036a06c40d801b7036c06e00dc81ba037606f80de81bc038007080df81c1038607100e381c6038a07200e481ca039c072c0e681cc03a4073c0e881d3fffe07580ed01d003b207500eb81d503b0076c0ee01df03bc07740f001e103c807980f101e303ce07940f401eb03d407a40f681f003d807c40f701f303de07d40f901f403ec07ec0fb81f803f207f80fd01fd03f8080c101020003fe08041020205040e0834105820604100828104820c041dfffc1078211042008541090213042c085c10c82140430087010f821a0436087410f02220448088c1108220044c08a41128227045008a8115822d045e08b0118022e046408cc118823b046808d411b0237047008e411d023c047a08fbfff823f048209101210240048c0914121824c049a092812482470490093c125824e04a00944129825204a8096412b025a04aa095c12c025b04b8097412f025f04c00984131026304c809a4132826704d009c4135026b04da0998136026e04e009c813a026f04ec09d4139827804ee09e813d827c050009fffff827904fa09f8140828405040a18142828305180a20145028705160a34149029005120a381478294052a0a5c148829c05260a5814e829805320a6814d829f05400a7815102a105460a9415302a4054e0aa7fff82aa055a0aa015602b105560ab815902b4055e0ac015982b7056a0ae015e82b605720af815d02bf05820aec16002c205780b0c16302c4058e0b2016282c905940b3016582cd059c0b4016782d105a80b5416982d705ac0b4816e02d905b00b6816e82df05b60b8417002de05c40b90171ffff05cc0b9c17602e805d20b9417582ea05e60bbc17882ed05dc0bd017a82f205ee0be017d02f005ec0be417d82fc05fa0bf818002ff06060c041810305060c0c10183830906100c34186030b06140c44187030f06200c5c18983140625fffc18a831606320c6818e0318063a0c6c18f031f06400c84193032306440c90192832706560ca0194832c06540cb419c032e065e0cc019b833106640ccc19a833606680ce419e033b067c0ce819e8340067e0d041a2034306840d181a48348068a0d281a78347069a0d2c1aa0351fffe0d381a6035006a40d601a9835706ac0d681ac835b06be0d8c1ae036106ba0d541af036506c40d801b3836406d00da41b7036606d40dac1b6036d06de0dd41b8037306e40dc41ba037706f00de41be837a06f80dd81c0037bfffe0df81bf838207060e101c30381070a0e1c1c5838807140e341c60389071c0e401ca0392071e0e4c1cb839507220e581cc0399073e0e741cd039b074c0e781ce03a207400e901d183a507420e9c1d403a907560eb01d503ae07600eb41d783b607620ec81da83b307680edc1dc03b907740eec1e07fff07780ef41df03c107880f0c1df83c507840f181e503c707900f241e583cc079a0f3c1e883d007a80f541e903ce07ac0f601eb83d307b40f701ef83d907b60f741ef03e107c00f8c1f103e607ca0f901f403e707d20fb81f57fff07d60fbc1f803ec07e20fd01f683f307e40fd41fb03f807ee0fe41fe03fb07fa10001ff03ff08020fe82038402080810142048408080c100c206040a08161034207040f0822104020d04120828105420b04170830104c20d841c083a107820f842208321084210042608461090212ffff0852109c214042b085410b02170430086a10b4219842f086410d021b0431087810dc21c0439088010ec221043a087a10fc21f0444088211182228443088e11202250449089a112c226044f089c1144228045308aa11642297fff08a8115822c045708b4116c22e045d08bc117c230046308c41184232046508d01198233846908d611b0235046e08da11bc238047108e811c823c047508e611e423b047708f411f0240047b08fc11fc241047d090612102408485090c122024504870912122c2460491091c123c246ffff0920125824904930928125c24a84980932127024d849a093e1278250849d0940128c25104a50948129825484a7095412b025404ab095a12b825884af096012cc25b84b4096412d425c04b6097612f025c84be097a12e825f84c2fffe130026084c30988132426404c5098c132826584cc099c134026684cf09a2131c26a04d509ae134826984db09b4135826e84d809b2137826e04df09c4138027504e109c8138c27284e609ce13a027484eb09da13b827784f309e213c027c04f209d813d827a84f409ee13e827d84f9fffe13f027e850109fc140028205050a0e13fc28305020a10140c284850a0a18142c287050f0a1a144028885130a24145028a85170a34146c28b05190a3a146028e051f0a42147829185220a40149029305270a5014a82958529fffe14bc292852c0a5c14b429805310a6614c829a05350a7414d829b85380a7814ec29e85430a7214f82a085420a7e15102a285470a8015202a585460a9215282a685510a9c153c2a605520aa015682aa05550aa615742ab05580aae15782ac855b0ac015842ae055f0ac615902b505650ac4159bfff85680ad2159c2b6856b0adc15bc2b805720ad815c42bc05760ae615dc2ba85740af215ec2bd057c0afa15f82c005860b0415fc2c085830b0a16102c385880b1616242c6058d0b14163c2c805910b2416382ca85930b29fffc2cb85960b3016642cd059c0b36167c2ce859e0b4416842d005a50b4816982d385a90b4616a02d585ad0b5416b02d705af0b6016c42d905b60b6616dc2da85b40b7216e02dd85bc0b7416f42df85be0b8017042e105c50b88171c2e185c60b9017242e505cb0b9c17302e685cf0ba217402e9ffff0ba417542eb05db0ba8177c2ec05d90bb4175c2ee05e00bba17782f085e20bc817982f385e30bd417a42f285e80bd617b02f705ed0bde17c02f885f20be617d02fb05f50bee18002fc05f90bf617e82ff05ff0bf817f4301ffff0c02181c30406020c081814303060a0c12182c30706100c18184c307860d0c22184830b06140c30185c30e06150c34186430d861e0c3a1880311861f0c44188431286240c4e189831406290c5418ac316862e0c5e18b031806310c6818c831b86390c7018d8319863b0c7418d431f7fff0c8218f031f863d0c80190c32306450c84191032486470c901934325064b0ca01930328864e0c9e194832986550cb2195032d06560cae196032d865c0cba197c330065e0cc2198833206630ccc199433406670cd219a8335866dfffe19bc338066c0ce419d833706730ce219d033b86750cf219ec33d067c0cf019f433f067f0d021a1034106870d001a0c34286860d1c1a20344868a0d1e1a2c348068d0d221a4834986970d281a5434b069a0d3a1a7034c86980d361a8034f06a10d441a7c35186a40d4a1aa035306a90d59fffc35506a70d561ab435706b00d621abc35906b30d6c1ad035a86b90d761ae835e06bf0d6e1b0035c06bd0d7c1b0c36106c10d881b2036286c70d8c1b2436606ce0d941b3436586cf0da21b4836806d70da61b5036b06d80db3fffc36d86d50dc01b7037086dd0dbc1b8c37106da0dbe1b9037406e50dd41b9837386e90dd61bbc37686ee0dd81bc037886f20de61bd037a86f60df01be437d86f70dfc1bf037d06fd0dfe1c0038107010e061c1038287060e0e1c24384070b0e181c34388070e0e241c2838887150e1e1c4c38a7fff0e341c5838c071c0e3c1c7438b87190e461c6c39287210e521c9038f87260e401c8839387280e541cb0395872e0e5a1cc839787310e601ccc39a07360e6e1ce439d873a0e6a1cf839e073d0e701cfc3a087420e89fffc3a007430e8a1d203a307470e941d243a5874c0e9a1d403a707520e9e1d443a987550eac1d503ab875b0eb21d603ae075a0ebe1d803ae875e0ec21d883b187640ecc1d943b387690ed41dac3b4076c0eda1dbc3b8076e0ee61dc43b907750ee81dd83bd87780ef21ddc3be877a0f001df03c20782fffe1df83c087830f101e143c307870f121e283c5878c0f1a1e383c8078f0f241e443c987940f2a1e583cb87990f301e683cf879b0f381e903ce87a10f3c1e803d187a50f561e883d487a60f4e1eb03d507ae0f501eb43da7fff0f5e1ec03da87b10f641ee43d987ba0f6c1ee03de07b70f761ef43e007be0f821f0c3df87c40f841f203e287c60f981f1c3e507cd0f9c1f4c3e587c90f9e1f403e887d20fa81f543eb07d70fb21f603f007db0fb41f843f107e30fc81f983f507e80fca1f9c3f487eb0fd81fb83f787edfffe1fc03f887f40fec24043f907f3120024084818904120c241448489071210242c48509101218243c487090d1222244c48a0912122a246048b09171232246c48e091a1240247848e891f12462488490892712502490492ffff12521fd4496092d125e24984958930125424c4499092e126824d849a8933127024ec49b8939127824f849d093d127e25004a18941128825084a30945129025244a3894c129425344a7094b12a025444a9094f12a625584aa895712b025504ae095912b625684ae895e12c0257c4b207f712ca2587fff896212cc258c4b3896912d025b04b7096b12de25c04b5096d12e825c44b9097312ec25e04bc897712ea25e84bd897d12fe25f84c0098212f8260c4c08984130e26204c30985131426344c4898b131c263c4c8098cfffe26444ca0993132426544cb0998133a265c4ce0999133426784cd899f1340268c4d109a1134e26a04d209a6134a26a44d509ab135c26bc4d609b0136226b44d909b4136a26dc4dc09b6137226cc4dd09bc137626f44df89c0137c27144e089c3138827184e389cb138427244e689ce0ff1fffc4e409cc1394273c4e809d113ae274c4e909d413aa27644eb09d813b8276c4ee89da13be27784f089e013c4278c4f209e813ca27984f489e713da27a84f589ef13d827c44f809ee13e627d84fa89fa13e427d04fc0a0013f227ec4fe09f713fa27fffff8a02140628044ff0a06140828145040a09140e282c5050a0c141e28445068a0e142428405098a151428285850c0a171432287450d0a1c143c286c50f8a20144428845128a261446289c5120a29145a28a05150a2b145c28b05178a30146828c45198a36146a1ff05190a37fffe28e451c0a3b147428f051f8a3d148a290051f0a411484290c5230a44148e29245250a4b149a29305240a4e149e29405290a5314a2295452a0a5614ae296052c8a5a14b629705308a5f14ba29785300a6514c42993fff8a6314ce29a45330a6814d829ac5350a7114da29c053a0a6e14e429d45378a7b14f029cc53c8a7c14f429d85400a7d14fc29dc53f8a8115042a0c5428a8615082a205450a8715122a385458a8f15242a3454a8a8c15222a505480a9a15262a5854e8a9715302a6454e0a9b153c2a8c3ff7fff15442a7c5520aa1154a2a805538aa9154c2aa85560aa8155c2aac5568ab2155e2ac05588ab315682ad455b8ab815722ae855b0abc15762af45610abe157e2b005628ac615822b1c5620ac915862b205650acc159c2b2c5668acf15a1fffc5688ad215ae2b545698ad915a82b6856b0ad815b62b7456f0ae215c02b7056f8ae115c82b8c5728ae715cc2ba45740aeb15d42bb05780af115da2bb85778af215e62bd457b8af615f02bd057c8afd15fc2bfc57d0afb16022c085800b0316082bf05828b0616102c2458387f9fffe2c285858b0c161c2c3c5880b0d16222c485898b14162a2c6858b8b1616302c6c58e0b1e16322c8458e8b2016442c905930b1f16542c945918b2816562cb85938b2d16522cb05980b31165e2cc85998b37166c2ce859a8b3bfffe2ce059e8b3916822cd059e0b3e167e2d005a20b45168e2d085a18b4616902d245a68b4a16962d305a78b4e16a22d485a80b5316b02d645aa8b5416ac2d5c5ad8b5a16b82d785ae8b5f16c02d885b08b6616c62d905b38b6816d22d945b68b6a16e22dac5b60b6f16e62db85b90b700ffe2dd3fff8b7516f02dd85bb8b7916f82df85bd8b7f17062de85c10b81170a2e005be8b84170c2e1c5c40b8917142e305c58b8d17202e385c78b9417242e5c5c88b9317322e585cc0b9517342e6c5ce8b9c173e2e785d00ba11747fffc5d20ba717502e885d28baa174c2ea45d58bae17582ebc5d80bad176a2ed05d98bb6176e2ec45dc0bb217722eec5dd0bbd17782f005df0bc1177e2f105e10bc6178a2f205e38bc317942f245e58bd2179c2f405e68bcc17a62f505e78bd517a22f585eb8bda17b22f605ee0bdb17ba1fec5efffff17bc2f845f00be317c42f905f28be617ce2fa05f48bec17d42fcc5f58bee17de2fb45f80bf617e82fc45f90bf517ee2fe85fc0bf917f62ff06008bfd17fc2ffc6020c061800300c6010c05181030246038c0a18163033fff8c0d181c303c6080c111824305060a8c131830305c60c8c161838306860d8c1d183e308860f0c23184230906100c26184a309c6148c2b185430a061b0c2c185a30c46170c2f186a30cc6190c30186830e061b8c39187830ec61f8c3a187a30f86210c43188031046220c451890312c3feffff188c311c6248c4c1894313c6268c51189c314c6280c5518a4315862c8c5418b0317062f8c5d18ae31686300c6218b631786318c6618d231846338c6818d431906328c6b18da31c06378c7218d831c46370c7318ea31d863bffff18f431d063c0c7918f631fc63e0c7d1900320463f0c821908320c6430c85190e32346448c8a191e32386458c88192632306480c911924325464c0c991928325864d8c9c1944325c64e8c9e193e32686528ca1194c32806518ca81948329c6550cab195232b46560caf196032c465708021965fffc6598cb4196c32e865c0cb9196a32ec65e0cb7198032fc6608cc2197c330c65e8cc6198833146638cca199a332c6640ccf19a033306648cd119a4333866a8cd919a6335066b8cd819b6335866e0cda19ba337866f8ce219c7fffc6720ce019c233946738ce619d233a06750cee19d633b06768cf119de33c86780cf319e833d467c0cfa19ec33dc67e0cf919fc33ec67e8d041a06340467f8d021a0034186838d051a1c34206850d0b1a1234446860d0d1a1e34406890d141a30345868b8d131a32346868a8d1b1000347068effff1a44347868f8d201a42348c6920d2b1a4a34b06968d261a50349c6948d2a1a5c34c46978d301a6434cc69a0d351a6c34dc69c0d3a1a78350069d8d3d1a84351c69f0d391a8634fc6a20d451a9035046a30d4a1a97fffc6a48d4c1a9c35406a68d521a9e354c6aa0d511ab035586ad0d551ab6355c6ae8d5c1ac035646af8d5e1ac2358c6b10d661ac8359c6b50d681aca35a46b58d6c1ada35c46b70d6f1ae035d06b90d731aea35d86bb8d781afc35e46bd8d801b0635f46bd0d811af836106bf8d821b0a201bfff8d861b1036246c38d8b1b2236306c50d8f1b1c36486c68d901b3036546c98d941b3236586cd8d971b34367c6cf0da01b4236746d18da41b4e36706d10da61b4a36a46d78da81b5636a86d68db01b5836c46da8db21b7a36cc6da7fff1b5c36dc6db0db81b7636e46dd0dbe1b8436f06e18dbf1b8837146e30dc71b8037206e08dcb1b9237286e68dcc1b9c37446e80dcf1ba4374c6ea0dd61bb2375c6ea8dd81bba37686f00ddf1bb837786f08de21bc6376c6f28dec1bc8379c6f48de81bcc37ac6f50ded1bdc37bc3fd0df01be5fffc6fa0df31bec37e46fd0df11bea37e06fb8dfb1bf837f86ff8e011c0837f47010e001c0638147030e071c1038247058e0a1c1c38307080e0f1c2438447068e131c28385470c0e161c2e386870d8e191c3a38707107fff1c3e388870f0e231c4838947138e211c5638987140e291c5838c07150e331c5a38b87178e311c6438d471a0e361c7a38dc71c0e3a1c7238f071f8e3e1c8238ec7228e401c8c39087218e441c90391c7248e4b1c9a39387250e4c1c9e394472a0e521ca6395472c0e561cae394072c8805fffe396872e8e5c1cb6398472f8e601cc8398c7330e621cca39a472f0e671cd639a07388e6e1cd439b07398e701cda39d47378e721cf239d873b8e741cf639e073d0e7c1cfa39fc73f0e801d023a187410e841d063a1c7428e881d15fffc7448e8f1d263a307458e8d1d1c3a447480e921d323a5474a0e961d363a5c74c0e9a1d383a7474f8e9e1d463a807508ea41d443a947530ea91d503aac7550eac1d5e3ab87588ea71d643ab475a0eb01d663ad475b0ebb1d6e3ae075c8ebd1d783afc75d0ebe1d803b047618ec410023b23fff8ec51d843b187668ec91d8e3b287670ecb1d983b3c7688ed01da63b507690ed91dac3b6876b8ed51dbc3b6076d8edc1dc23b7476f8ee51dc03b887738ee31dcc3b907768ee91dd43ba07760eeb1ddc3bbc7780ef21dea3bc477a0ef8fffe3bf07798ef71dec3be477d0efb1dfa3bf877f8f001e043c147838f011e083c0c7830f091e103c307868f0b1e1c3c407888f0a1e263c587878f141e303c547890f171e323c6878d8f1f1e3a3c787908f221e4c3c8078e0f251e483c8c7970f281e4e3ca87960f311e60200ffff8f2d1e523cbc7990f371e563cd07998f361e6a3ce079c8f3a1e7c3cf07a00f3d1e823cec79f8f421e863d187a20f4b1e8a3d247a60f471e943d207a70f4d1e9e3d407a88f521ea63d507ab0f5c1eaa3d6c7ab8f581eb43d7bfff8f591eba3d7c7b08f601ec43d8c7b20f671ecc3da07b50f651ed63da47b60f6d1ee03dc47b78f731edc3dd07bc0f751ee43dd87bb8f791ef83dec7bd0f801efc3e047be8f7f1f043e107c28f831f0c3e1c7c48f881f1a3e407c58f8f1f143e447c98f921f2c3e387cb8f941f303e704020f9bfffe3e547cd0f9e1f323e747d00f9f1f483e847d10fa31f4c3eac7d28fa91f623e9c7d50fad1f503eb07d70fb01f6a3ec87d98faf1f683edc7db0fbb1f703ee47df0fba1f803ef07de8fc11f7e3f087e20fc31f963f1c7e2ffff1f983f207e48fc61f943f347e78fce1fa03f447e90fd51fa63f507eb8fd61fb03f707ed8fd91fb43f747ef0fdf1fc23f887f18fe41fca3f807f30fe71fd23fac7f40fec1fda3fb87f80fef1fd43fc47f90ff51fe63fd87fb8ff41ff83fe47fc0ffe1ff43fec7fe8fff200c4000803880720084004801900520044020804900bfffe4030805100e201e404480690122026404080b90142032405880c10152034407480d90212038407c80f1022204640a48101024205040948139026205440ac816902c205c40c0819102ffffe40c481b9033206c40d481c9038207640d081e103a207a410081f903e208241188211044208641148239049209c4120826104f20a2412c825105020a64134829105620a8416c82a905820b2417082b905a20bc417c830106220c84174830906320ca4198835106720d041a4837906b101041b8836906cfffe41c0839107420e241d4839907820f241dc83b107e20f441ec83e907c210242008429082210842348419086210e422c846108821124238848108a2122423c84990922128426084b9095212c426484d109b213a427c84e109efffe428485110a02146429085290a9214e429885590a8215842a885690ae215e42c485810b2216642d485b10b4216e42e485c10ba217642f085e90be217e431086090c02186430886290c6218e432086590c92198432886810ce21a2433486790d521a4436487090d621b0204086a7fff21a6435c86d90da21c0438887190e521c8439887390e921d843a887690eb21dc43a087810ef21e243c887b10f721e843cc87c10f921f443f090110fd240a48009009204240c480c903920824124828906120b242248389069212241e4843fff92142426485490b92192430485890d121c24364878910121f2448488890e9221244648949139228244c48a4918922a245a48ac916122e245e48c091d1233246448d891a123b246a48e491c123d247e490091e123e248448dc9209247248c490c9221245249243d4406124afffe203487d924b24904938927924c249a4944929125524a0494c92a125624ae496092f925d24b6496892c925c24bc4980930926224cc49a0931926424ce4994934926f24e249ac935127424d849b8936927224e049cc93affff24ee49e087f081124f449f493b127924f849ec93f928324fc4a009409287250a4a20941128425124a18947929125144a2c946128d251c4a409499292252c4a5494b929425324a7894e929825364a7094d129f25484a8495012a225464a9895392a525504aa495512ab255c4ab087f880bfffe4ab49591101255e4ac495992b425604ad895a92b8256e4ae895c92bb257c4af096092bf25804b0c96212c6257a4b1496112c725904b2496692cc25964b3c96512d025a24b3896992d225aa4b5096b12d825ae4b6496d12db25bdfffc88212dd25be4b7097092e325c84b8097112e525cc4b9c97712e925d44ba097592ec25da4bc497812ef25e44bcc97b12f425ea4be097c92f725f44c0097e12fb25fa4c0497f930326044bf89821309260c4c14983930a26184c3c984130b261a4c38989931026244c4498a11001013fffc98c9315262c4c6098d931f262e4c7498d1320263c4c8c990931c26444c94993932826484ca4996132a264c4cac996932f265c4cc0998933226664cd099c9335266e4ce899b133826764cf099e933e267e4d049a0134426844d1bfff934726944d149a5934826864d249a71352269e4d349a8934c26a04d549aa135326b04d789ac935626ae4d689b2135c26b64d749af936226c24d809b5936526cc4d9c9b4136326d24db09b6936a26e04dbc9b8937326ea4dd89b7137426e44de09bb937b26f24e009be137a220c204c9bf110326fbfffc9c0938227064e149bf938627104e109c3938a27164e249c6138f271a4e449c71390272a4e589ca139227264e609cb939a27384e649cd939e273e4e849ce93a0274a4e8c9d213a6274e4e889d413aa27524eac882ffff27584eb49d813b227664ebc9da13ae276c4edc9d893b527704ee49dd13be277e4eec9de13c227884f0c9de93c027824f309e313c8278a4f1c9e493cb279a4f389e793d027944f449ea93d627ae4f489e993d827c24f649ed13d427b64f749ef93e327c44f709ef13e027c84408407ffff27ca4f989f393e827d24fb49f513eb27d84fbc9f713f027e44fd09f893f527ec4fe49f993fa27f84fdc9fe93f827f65004a01140027fe500ca0413fe280a5010a0394062812502ca06940e28145040a08940f28245030a09ffff28305050a0a941b282c5070a0b941928345074a0f141f2840508ca11142428425094a131427285050b0a14942d285450aca171433286050c8a18942f286e50d0a1b1435287050f0a1c943b287c50f4a1d143f28805104a211443288a5110a261446288e5128a24144b289251348838817fffe5138a28144f28a65144a2a145228ac5154a2b945828b25168a2e945b28b85184a30145e28c6517ca33146428ce51a4a31146528d651a8a34146c28de51d4a37147128da51cca39147028e851e8a3b147828ee51f4a3c947bfffe5204a3e147f28fc5200a419482290c5214a43948429125220a46148b29145240a48948d29265238a491494291e5254a4b949629305268a4d9499293a5284a4f149c29445280a4f94a32948529ca5594a8294c52a4a5514ac294a52b4a5714af296052c8a5894b4296652d4a5b11081029fffca5b94b8297252f4a5f14ba297652f0a5f94c029825308a6294c329885318a6514c729905324a6594cc299c533ca6694d229a25354a6994d429ac5340a6c94db29ae5370a6c14dd29b45378a6f94e029c25394a7314e429cffffca7114e829d4538ca7494ec29e053aca7794ed29dc53c4a7994f229ea53dca7a14f629f253e0a7e14fb29fe540ca7f14fa2a0053f4a8215012a04541ca8295062a125420a85150b2a1c5434a88150c2a1e5444a8915152a265450a8c15192a2c5468a8b951b2a3a5470a8f952022122057fff95212a3c5488a9215252a46549ca9415262a5454a4a95952e2a5a54c0a9915332a6a54bca9615342a6c54dca9895392a7454eca9e153e2a7e54e0aa1953d2a825500aa295492a845518aa4154b2a88551caa6154a2a9e5534aa77fff2aa65544aac95522aa05550aaa95562ab4555caac155b2aba5588ab2155e2abe5570ab095632ad05594ab015672ad25598ab5156c2adc55b4ab595702ae855c4ab915762ade55d4abb95792af055ccabd957a2afa55f8abe15802b045604ac295832afe5620ac315842b16442c4091589fffe4430ac5158d2b1c5640ac795922b0e5658ac615912b285660acb959c2b265654acc959a2b365674acf159f2b445690ad015a12b4c568cad295a92b5056b0ad395aa2b5656c0ad695b22b5c56bcad895b42b6a56dcad9ffff221a56d8add95bc2b8056e0adc95ba2b7a56f8adf95c42b82570cae115c72b8a5718ae415cc2b925728ae795d02b9a574cae715d22ba2572caea15d52bb05758aed15db2bb25770aeb95dd2bbc5788aef95e42bc65780af095e72bca5798af595e92bd457a0af695ee2bd857c088788182be3fffcaf795f22be657d0afa95f82bec57e4afd15fb2bee5804b0015fe2bfe57f0afe96042c065808b0296062c0e5824b0516082c185840b05960e2c1a5844b09960f2c285848b0d161b2c2e5854b0e961c2c2c5878b0c16212c3ffffcb0c96222c545880b1216252c465898b1396282c5658a4b17162c2c5a58c0b1916312c5e58ccb1a96382c6858d8b1c96372c8458e8b1d963d2c7e58f8b1e16402c825924b2296442c865918b2396482c945934b25964f2c985940b2896582c9c5948b2996542caa5968b2b111110344440b2fffff2cae5964b2e965c2cc0596cb2f16612cc65988b3216652ccc59a4b34166a2cdc599cb35966d2cd859bcb38167b2ce259d0b3916732cea59dcb3b16792cf059e8b3e967f2cf859f8b4096832d005a08b4216872d0a5a20b44ffff22265a18b45168c2d165a38b47968d2d205a44b4916942d2a5a4cb4b16972d325a60b4d169b2d3c5a74b51969f2d405a88b5096a42d4a5a70b5316a72d505aa4b5516ac2d565ab4b5716af2d625ad4b5816b22d665ad0b5b96b82d745aecb5b16bd2d845ae4b5e16be2224206ffff96c02d825afcb6196c42d8c5b20b6296c72d945b2cb6716cd2d925b30b6816cf2da25b68b6916d32da85b54b6c16db2dac5b5cb6c96dd2db85b80b6f16e12dbe5b8cb7216e22dca5b98b7516eb2dce5ba4b7416ec2dea5bb4b7716ef2de1fffcb7996f22de25bd0b7d16f72dec5be0b7c96fb2dfa5bf0b7f16ff2e025c00b8197042e045c14b83170b2e0e5c38b8417102e125c28b86970c2e225c4cb8797122e2a5c50b8c97172e305c58b8e171b2e3a5c68b8f971e2e405c84b9197242e445c94b9317272e50445440e172bfffe5ca4b95172e2e585cb4b9917302e5e5cc4b9997372e6a5cd0b9b17422e705ce4b9e173a2e7c5cecb9e973f2e865d14ba2174b2e825d1cba417402e8c5d24ba6974f2e945d30ba717532ea05d54ba897542eb25d68bae7fff2ea45d58bac175b2eae5d74baf17622ebe5d80bb197612ece5d98bb2176a2eca5db0bb417692ed65db8bb697722ede5dc4bb817752ee85dccbbb17792eee5de8bbc177e2ef65df0bbf97802efa5e04bc197822f0a5e18bc497842f0e5e28bc617882f1c5e2cbc8178d2f1e5e4888a08162f2c5e57fff97942f225e4cbcc17972f3a5e64bcd17a02f425e6cbce179e2f485e7cbd117a72f4c5e8cbd297a82f525eacbd517ad2f625eb0bd797b02f5c5ed4bd997b22f685edcbdd17b82f765ed8bdc97bc2f7c5ef4be217c0fffe5efcbe097c22f8a5f0cbe317c72f905f24be517cc2f965f40be697cf2fa25f38be917d42fa65f54beb17d92fb05f6cbeb97da2fb85f88bee97de2fbe5f80bf097e42fca5f98bf517ec2fc65facbf417f02fce5fa4bf697f42fdc5fccbfc97f22fe25fbcbfb17f52ff45fecbfc1118103c5fdffff97fe2ffa6000bfe18012ffe6008c04180530066010c031809300e6030c06980a3016603cc08980e30206048c099814302a6068c0b181730386060c0c981b303a6094c0f182030426088c11981f304860a8c131829305bfffcc14182b305c609cc179831305860c0c191834306660d4c1b1838307260e8c1d9837307860f4c1f983e30806108c21984130886114c2318493094612cc261850309a611cc27184f30906148c28985330a8616cc2a985e30ac615cc2c185c30ba617cc30186230c66168c329859222c2067fff986430d46184c34986730cc61a0c36911730d661b8c36186f30e061c8c38987330e861d4c3b987930fe61d8c3d187830f661f4c3f187c31026200c421882310a620cc44988731146218c44188b311a6240c4898923126623888cffff31286254c4b18983132625cc4d98a031346270c51989e313e6274c5098ab31446290c5318a53152629cc5418ac315c62b4c5818aa316262bcc5918b4316662d4c5b18b7317662e0c5c98bd317462f0c6098be317e630cc6218c0318a6308c6318c731966320c6718c9319e447840e98cafffe6330c6698d031a46344c6998d431aa635cc6b18d831b4636cc6c98dc31ba6378c6f98e431c2638cc7298e731d06380c7618e631d263bcc7518ed31e663acc7118f131e063b8c7918f531e863d8c7b98f831f463ecc7cffff31fc63f0c7e98ff32006408c81990132086418c829908320e6424c85190b32186434c87990e32206448c8a191132266454c8b991932306458c8e991b32346484c8e191f32406478c919922324e64a0c92192b32526494c93192c325a64a8c971930326264bcc9a9932326664dc890881ffffe64e4c9a1936327064ecc9d193d327c6508c9e1940328264fcca2994932866520ca2194632966528ca3994d32a86538ca8995032a66558ca9195832aa655ccad995932ba6568caf195c32c2657ccb0196432c46594cb1996732d1fffccb3196a32d665a4cb6196d32de65c0cb7197132e665c8cba997432f265d8cbc197c32f465dccbe997e32f66600cc0998233066610cc31985330e6620cc59989331c6630cc51991331a6640cc91993331e6670cca1998332a6664ccd999d332c6678ccd19a1333e665ccd2911b10406683fff99a93344668ccd219a6334e66a0cd519ab335866b8cda19af335a66cccd819b1336466d4cdb19b7337066e4cde99ba337666f0ce019bf3382670cce299c633886708cdf19cc33a0671cce599c8339a673cce899c93394674ffff99d933a46738cea19d533ac675ccec19da33c06784cf119e333c86794cf419e933ce67a8cf599e633da67b0cf799ee33e067c8cfa99f333e867d8cf899f933ee67e0cfd19fc33fa67eccff1a0033fe680cd011a0134106810d059b0036066c04d831b0236086c1cd829a0722382088d849b08fffe6c28d871b0c361a6c2cd881b0f36286c48d889b1536266c58d8c1b1736326c70d8f1b1b363e6c80d8e9b2236426c90d8d1b23364a6cacd941b26364e6ca8d949b2c365a6cb8d981b3236626cccd9b1b3536686cdcd9f9b38fffe6cecd9d1b3c367a6cf8da01b4336846ce4da41b44368a6d04da31b4736926d28da61b4b369a6d38da79b5136a66d40da91b5436ae6d54dab1b5836b26d84dad9b6236b46d74db01b6336b86d90daf1b6536cc6da4db59b6c36da6d9cdb41b6e36d46dbcdb89b70340c4468410ffff36e66dc8dba1b7636f06de4dba9b7a36ee6dfcdbf1b7c36f66e08dc09b7d37006e14dc39b8337086e18dc49b9037106e28dc59b8c37226e34dc71b94372e6e4cdca9b92372c6e60dcd1b9c37326e6cdce9b9f37406e78dd0ffff37446e8cdd39ba4374c6e94dd49baa37506eb0dd59bae375e6ec0dd89bad37646eccdda1bb5376c6edcddd1bbd377c6ee0ddc9bbb37806f04dde1bc237866f10de29bc8378e6f18de89bc937946f2cde91bcc379a6f38de79bd337aa6f58de81bd437b46f5cded9bd837c0683c88f8823fffe6fa0dec9bdd37bc6f7cdf09be237b86f98df19be437ca6facdf49bea37d86f9cdf89bed37dc6fc0df99bf537e46fd0dfb1bf737f06fe4dfd1bfb37f87004dfe9c0037fc6ffce019c0238087018e039c0538167024e071c08fffe7030e051c11381a7048e081c0f38267058e0a9c14382e7068e0c9c18383a706ce101c1e38467070e109c24384e70a0e111c26384a70a4e169c2a385670b0e171c30386470c4e199c35385e70d8e1c9c34387070dce1e1c3a387670f4e1f9c41388870f8e229c4038847120d0611221048710ffff9c46388e7128e249c4c38a2712ce281c4d389c714ce291c5638a87154e2b9c5838b47164e2d9c6238be7174e301c5c38ca718ce309c5e38c8719ce331c6a38d671b0e371c6838d271bce381c7238e871c4e369c7538e7fffce3d1c7638f671e0e3c9c7c38ee7204e3e9c8338fc7200e421c8539047218e441c89390e7238e451c8b391e7230e491c9139207234e499c94392c7254e4c9c98392e7270e4d9c9a393e7278e4e9ca13940728ce511ca4394e7294e531ca9395072a8e561cab395c72c4e591a05223a2097fff9cb0396672b4e5a1cb8396a72e4e5b1cb7397672e8e5e9cc1397e72f0e5f1cc03984730ce621cc7398c7320e659cc539927328e671cd039987334e689ccf39a67348e6a9cd439ac735ce6c1cd939b47370e701cde39b67374e717fff39c27394e739ce839cc7390e761cea39c673b4e759ce939dc73c4e791cf339de73d0e7b1cf039ee73e0e7a9cfa39f273ece7f1cfd3a0473fce7e1d003a067404e841d043a0c7414e839d093a187428e869d0b3a1c7440e889d153a2e7448e899d193a2c7450e8d1d1b342044804141d1cfffe6834e8c1d1d3a3c7480e8f9d213a507488e919d243a4c7494e939d293a5674c4e961d2e3a5474b4e979d323a6074d0e999d353a7674d8e9c1d373a7474e4e9e1d3d3a7c7510ea01d463a827508ea29d433a92751cea41d4afffe6824ea59d4e3aa27530ea79d4d3aa67554ea81d523aa8755ceac9d563ab4756ceae1d583ac27578eb01d5d3ac6757ceb11d643aca75a4eb39d6b3ad07598eb51d6c3ada75b8eb81d713ae475d0eba9d783ae675d8ebb9d7a3af275f4ebd9d7c3afc75fcec01d823b02684489408273b09fffcec19d85104c761cec41d863b147624ec59d8c3b1a7638ec79d903b2a764cecb9d913b247668ecb1d943b327660ecd9d9d3b387678ed01da13b4a7688ed19da93b48769ced31dab3b5c76b4ed51dac3b5e76c4ed91da8fffe76cceda9db4105476d8ed81db73b7276f0ee01dbd3b7676e8edf9dbe3b8476e0ee21dc33b8a771cee09dcb3b8c7724ee41dca3b987738ee89dcd3ba47750ee81dd53ba67768eeb1dd73bb07764eef1ddc3bba777cef01ddb3bc2778cef11de43bca77a0ef51de63bd277acd091123105277b0ef39dedfffe77b8ef79df03be277d0ef91df53bf477d8efb9dfc3bf077e4efe9dfb3bfc7800f009e023be6780cf029e063c107810f049e0c3c0e7828f059e0d3c1c783cf081e113c24784cf0a9e173c287860f0c9e1a3c39fffcf0b1e1d3c367880f0f9e1e3c427888f119e243c4a78a0f131e273c5478b4f159e2c3c5278b8f1a9e333c6278c0f191e343c6e78d8f1c1e3d3c7678f8f1d1e393c807904f211e3f3c78790cf231e473c8a7920f249e4a3c887934f261e4b3c9c793cf299e503ca27950f291a13224a20acf2b1e553cb1fffcf2b9e593cb87968f319e653cbc796cf2e9e623cc2799cf321e6a3ccc79b0f349e603cd079c0f369e6b3ce479b8f389e743cde79d4f399e763cee79ecf3c1e7e3cfa79f0f3c9e7a3cfe7a10f401e813d047a0cf429e873d0c7a28f459e89fffe7a30f441e8d3d1c7a44f491e903d267a50f4a9e963d307a68f4b9e9b3d387a64f4e9e9f3d447a78f501ea13d467a94f521ea83d4c7a9cf549eaa3d5a7ab0f571eab3d5e7ac4f599eb63d647ac0f5a1eb53d6e7ae4f5c1eba3d7a7aecf5f1ebc33b843703ee11263d81fffcf621ec13d867b14f639ec63d847b24f641ecb3d947b48f661ecd3d9c7b5cf679ed03daa7b44f699ed63da87b64f6c1eda3db67b80f6e1ede3dc47b84f719edf3dba7b90f729ee63dd27b9cf751eec3dd07bacf787fff22487bd0f789eed3de47bb8f799ef73dec7bd4f7c9eff3df07be8f7d9efc3e087bf4f801efe3e027c20f811f033e0a7c24f851f063e167c1cf861f0d3e1e7c38f881f133e2c7c44f891f143e2a7c64f8b9f183e347c6cf8e1f1d3e427c80f911f233e487c78f929f283e4e6850895082efffe7c98f949f2c3e5e7cacf969f2e3e607ca8f989f343e667cc8f9a9f383e6c7ce4f9b9f3b3e747cf0f9e9f403e7e7cf8fa09f423e867d14fa31f443e8e7d24fa59f483e947d34fa71f4c3ea67d48fa81f563ea87d54fa89f57fffe7d60fad9f5a3eb87d64fae9f5f3ebc7d88fb01f643ec27d8cfb29f693ed07d9cfb31f6a3ed67db0fb69f6e3ee07dbcfb89f723ee87dccfbb1f793eea7de0fbe9f773ef47decfbe1f7e3f007e04fc21f873f0c7e28fc49f853f047e0cfc41f8d3f1e7e30fc59f913f1c7e58d0b1127106c7e43fff9f923f2e7e54fc99f943f307e68fce1f9b3f327e74fcf1fa03f3e7e88fd09fa33f507e9cfd21fa63f4a7eacfd49faa3f587eb8fd89fad3f647ed4fdb9fb43f607ee8fd99fb93f767ee0fdf9fb63f7c7ef0fde9fc03f87fffcfe29fc13f847f10fe31fc73f907f30fe69fcb3f947f24fe71fd03fa27f4cfe91fcf3fa87f60fea9fd73fac7f68fed9fd93fc67f74fee1fde3fc47f80ff09fea3fca7f90ff31fe83fce7fa4ff69fec3fdc7facff91fef3fe07fc4ff99ff43fec7fe4ffc1ff53ff47fdcffd9a18225220b0fff7fff3ffa7ff100020013ffe801d0012003400a801100320084014802d004a00c401c80450082012401a8051009a019402e805500b2018403a807100da01a403c807d0102022404c8085011a0244052809d012a02b405480b3fffa02d405080bd018202e406280c9019a035406c80d101d2039406e80ed01e2038407a8101021203e4082810d024a04a408c8115025a044408e8131027a04e409a814d024205040aa814502a205840ae815902ca05240b4817502e205b40c0817d02f206140ce8191032a062343444ac416ffff40c681a5033206b40d081a9036a06e40d881c103a207240e281cd03aa07640ee81e903c207b40f881e503f207d40fe8201040a0824108821d04420854116820d044a086411e82350462093411c8229048a0944120824904bffff412a826504e209d412c826104d20a04144826d04f20a74148828d050a0a8414c82a505520ac415682bd052a0ad416082c9058a0ae416c82dd05aa0b3416882e105ca0bb418482e905e20be417e82f506020c1418e8311061a0c5418c8321066a0c94194833106720d041a26854896082ffffe20c4896a0d241a8834d06ba0cb41b2836106aa0d641b6837106f20da41ba837d070a0e241d08381071a0ea41c88399072a0ee41ce83ad074a0ec41da83c1077a0f341e283d107920f541ec83ed07ea0f741f083f107ca0fefffe20c907d112e42008405081210342088415083210742108425085210b421e8431087210d42228449089a1144220845d08b21154230846508da11d4234847108f211f42448481090a124424684ad092a128424e8499094a12a425a84b1098a12e426084c9099a139426a84dcd0b91301067fffd09a2136427484e109da13d427884f90a0a140428685090a3a13f428885150a32148429285310a5a14a429a853d0a8214e42a285510a9a15642a485550ac215c42b285690aba15b42bc85750b1a16442c285950b0216242cdfffd0b3a16842d285a90b7a16c42d685c90b8217642da85c50ba216e42ea85e10bd217342f285dd0bda17c42fc85fd0bea180430a86090c0a184430686250c32187431c86210c5218d4320862d0c8a192432886550cba1964326866d0cc2199433a86790cd21a0434686890ce1a1b227220d7fffa19f434886850d2a1a6435086a90d3a1ae435286b10d5a1af435a86c90da21b0436286d50d9a1b6437286e90dc21b7437886ed0dea1c2438886f90e321c14380872d0e1a1c5438e873d0e4a1cd439087290ea21cc43a08747fffa1ce43ac87490eca1d743aa874d0ed21dc43b687610f021dd43bc877d0f0a1e543c487910f3a1e943c687a90f421e643d687b90f8a1ec43f087b50f821f243e687d10fb21f743f687d50fca1fa43fa87f90fe21ff4400880d100a202440c881d102220a44128815104220b343e44c841ba20c441c883ffffa210441a8851108a2124426885910ba2184432885510da21e4434887510e2220444488a1110a2314448888d112a2264452889d115a22f445488b1119222d445c88cd1182234446a88dd11b2238447288e911e7fff447688f911fa23d44868901120a24444848919122a24744908925125224b45008931126a24e45108a09140a28345088a251432285450e8a2d146a28f45248a29146228e45228a5114b229345208a6914e229845328a5514ea29745368a79150a29f45408a8915222a3454a68748998834454c8aa7fffa2ae45508a9d15522b2455a8ac5155a2ac45668ac115b22b545688add15ea2b845748ae515da2be45848af116022bf45828b11161a2c7458a8b1916422c9459e8b29165a2cc459c8b3516822d345a48b4516a22d845adfffd16ba2d945aa8b8517022db45c48ba1171a2e645ca8b9d17222e945d48bad17622ee45da8bbd179a2f445e48bc1200a404480e9001201240648069025202a40a481690492062408481c903d206a411482690592082414482e905520c241a4836907120ca41f483a8bd8d0f112f1061fffd20f22f1484090892119a1c48429091213a425485890ad2172426485a90a1215242f485290c12192436486290d1219a437486a90f121ea439487090e921da43e487e9109220a44348889101222a44748969121223244948a7fffd2251a2245f49131226a451489e9139229245048a8915922aa45748b2916122da45c48bc916922ea46048c2917d231246448c69199233a46848ec9195235246b48d891a5236a47148dc91bd238247348e491d123ba47848f491d523ca47e48f8920523ea47b48fe921117a9a2322622104d1022fcfffe92012412483490a9219244a48749109231245a48e492292412452492491e924d24a248d4936926124aa496492e926524e249a493a927924fa4a449409289250a4a5494c928d25424a7495692b125724a9496292b7fff9a21495492bd25822f7496492cd25b24b4496a92dd25c24bb497292e925ea4bc497c92fd260a4c249889301261a4c9498c9321262a4cd49949331263a4ce4996933d26824d249aa934526a24d949b0934d26ba4db49ac937526f24da49b8938126fa4e249c69385273a2f9343244d042024e5fffe939117c24e649d493a1274a4eb49da93b127724f049de93c9279a4f549e893c527f24fa49f293dd27c24fc49f693f527b24ff4a009405281a5054a04941128425064a0e942d284a50a4a1a9439289250f4a189441288a2fefffe944d28ea5144a40945928c25174a2a947128ca51a4a36947928fa5214a44948d29225264a529495293a5284a5494ad297252d4a5e94b1298a5324a6094cd29aa5374a6894d929c25394a7494f129da53d4a7c950529fa5444a80950d2a125454a8e95192a4254a45f6689489a8838fffe95252a5a54f4a9a95412a625564aa695452aa25574aaa95492aca5584ab495712ada54e4abc95752afa5614ac895812b125634aca95a12b4a5674acc95a92b5a56c4ae295c12b6a56e4ae495d52bc256f4ae695d12bb2579fffe95e92bf25774af895ed2c0257d4b0295fd2c125874b0696192c2a5844b1296212c5258b4b1a96492c6258e4b2c964d2c7a5904b2896452cd25954b2e96612cca59f4b3696812d1a59c4b4896952cea5a24b3c96992d3a5a14b5096a52d525ad4b5696b92d7a5b14b588bf4d131141108496cd2d825b4fffe96c92dca5b64b6a96e92dba5b84b7896ed2dea5be4b7e97112e025c24b8297152e1a5c64b90971d2e4a5ca4b9897352e5a5cf4b9c97412e925d14ba8974d2eaa5d94bb0976d2eb25d74bb897752ed25de4bc097892efa5e7fffe97852f225e64bc697a52f625e54bd097a92f5a5ed4be097c52f725f24be697bd2fa25fa4bf097d52fb25f94bf697dd2fe25fd4c0097f9301a5ff4c089809300a6064c0a981d304260c4c149825306a60f4c16984930826134c289839308a6154c32985917f9a24226e20e7fffa617344e986130da61a4c3c987530e26214c40988d311261f4c489899314a6254c4e98a1315a62c4c5a98a9317262f4c6098cd31ca6314c6498d531a26364c7098dd31e263a4c7698fd31ea63e4c809909321a6454c829913fff9a2a4c98992132326474ca09925325264b4c9c993532aa64f4ca4994d328a6544cae996532b26584cb4997132da65e4cc0997d330a65d4cc4999133426674cc6999533326694cd499ad336266f4cda99c533726704ce499cd33ba6754ce899e133e26764cf299e93402300345044d8421ffff4cf699f533f267f4d089a0534126834d0c9a2534526874d109a15345a68d4d189a39347a6914d209a49349a6964d2e9a5534ca6944d349a6d34c269f4d389a7934ea6a04d4a9a8535326a24d469a9135426a94d4e9aa9356a6acfffe9aad35826ae4d649ac5357a6b74d689acd35aa6b64d709ae535f26ba4d789aed35ea6bf4d809b0536326c94d849b11361a6c54d949b2d36426c74d989b39366a6cf4da49b4536826d34db69b5536ba6d64da89b6136ca6de4db49b7536fa6dc4dc49b8d37226e0460468a48a30847fffe9ba9373a6e84dc29ba5375a6ec4dda9b9537326ee4de29bbd37826f24de89be537aa6ff4de69bdd37b26fb4df09bf537d26fc4dfc9c0138127014e109c11381a7094e0a9c1938527074e189c2d388270e4e249c35388a70f4e29fffd389a7154e2c9c5d38c271a4e369c7138ea7194e3c9c8938fa7234e4e9c81392a7214e4c9c91395a7294e549ca1397272d4e609cc9396272f4e629cd5399a7344e749cdd39c27394e769cd939ea73c4e7c9cfd3a027424e829d0d3a227464e8a9d253a4274c4e8e8c10d161143108a8c053a5274bfffe9d353a7a74e4ea49d413a9a7514ea89d593aca7574eaa9d613ad275c4ebc9d753b027614ebe9d6d3b127634ed09d9d3b227664ed69db13b2a7694ed49db93b6a76f4ee09dd13b927714eea9dcd3bb27794eee9de13bd2306fffe9ded3be277d4efc9dfd3c027844f029e093c327854f069e1d3c527884f249e313c4a78b4f1a9e413ca278f4f1c9e453c9a7954f309e593cca79b4f2e9e693d0a79c4f3a9e793d0279f4f469e893d327a54f489ea93d3a7a84f589ea53d5a7ae4f5e9ec51859a2b22802113fffa7ad4f609ec93da27b34f709ed93dca7b54f6e9eed3dd27bc4f7c9ef53e0a7c04f849f0d3e2a7bf4f8e9f213e227ca4f8c9f313e4a7cb4f9a9f393e7a7d24fa29f413e9a7d44faa9f593eda7d84fb29f693eba7de4fba9f83fffa7e14fb89f8d3f327df4fc49f913f427e94fca9f9d3f527eb4fdc9fbd3f627f04fda9fcd3f8a7f24ff09fd13faa7f74ff29fd93fd28014ff69ff93fe28004ffea00d40327fd5004a021404a804500aa02940a280c5016a01d406a80e501ea045409a810502aa05940d2308346045084231a2dfffea06140928195038a05d40f2820503aa08d40da81f5042a0894152824504ca095413a8285052a0bd416a8315056a0b941828345070a0b1419a836506ea0c941e2835507ca0e941da8395082a0f541fa8405084a111421ffff508aa119423a8495098676d424284a509aa13d428a84b50a0a139429a85650aaa15d429285450b0a16542d285d50b6a17142f285f50c0a185431286550c8a18d433286850d6a1a5436a86c50d4a1c1433a86f50eaa1b9439a87150e4a1d943ba87450f0a1e543d287b460a68b88a2884850f8a20143effff5102a1f9442287f5106a209442a88e510ca21d44428895114a22d446288d5128a23d448a890512ca25544928975126a26544da89d5134a28944c28a1513ca28d450289f5148a27145328a5514ea2a545428adfffea2a9455a8ac515ca2bd45828b25162a2d145da8b3516aa2e145b28b9516ea2f545d28be5178a2fd460a8c0518aa31146128c75190a30d46528c9519ca33546328cc5196a33d46828d251a6a34546b28d551a8a36946ca8d851aea37146da8dd51bca37d47028e251c28c1cd1791441098a38d475a8e4fffe453547328e751d0a3a947728e551eca3b547628e951dea3c1478a8f551e6a3dd47928f851f4a3ed47ea8f451fea3e5480a8fc51fca4014812903520aa419484a9075208a421485a90e5222a431486a9105215fffd487914c5224a451489a9165230a45d48ca9155234a47948e291d5236a47d49029215244a491493a9235250a4ad49529265252a4b1497292f524aa4c949aa92d5260a4d9499a9315268a4dd49c293a5272a4f549da93c5280a4f949fa9415284a5194a2a9445286a51d1881a32229021254a72312fffea520425294a5292a5354a5a94f52a2a5314a8295552a4a54d4ab295852a8a55d4af295952b4a57d4ada95c52cca5854b0296252c8a5754b2a96352d0a5a94b3a96b52daa5a54b7297052e2a5b14b7a97252eca5cc425ffff4606a5d14baa97752f4a5e54bc297d52fea5f14bda9805302a5f94c129835308a6154c329875312a6454ca29885314a62d4c6a990531ca6594c9298f5326a6314caa9975332a66d4ce29985344a6694cea99f5342a6914d1a9a0534aa6994d3a9a8533ca6a54d5a3133462451c426ffff4628a6b14d529ad535ca6c14d7a9b15364a6cd4daa9b65372a6dd4dfa9b45370a6f14dea9ba5376a6f94e029c35382a7154e4a9cc5390a7094e229cb539aa7194e3a9ca539ca73d4e929d153a8a74d4eba9d653a0a7614ed2311fffea7654eaa9db53b8a7794f029dd53c2a7894efa9e353c8a7a94f2a9eb53cca79d4f429e953daa7b94f629f253eaa7c14f7a9f153e6a7d94fa29f953eea7ed4fe29f853f4a7f54ff29ff5404a8015022a015406a8155032a075412a829505aa0e541aa8315042a0f462c68d08a4884ffffea841508aa125426a85550a2a18542ca86550d2a17543aa87150f2a205436a8895122a21543ea88d5132a25544ea8a55152a305456a8a1516aa2c545ea8cd5172a315464a8d151aaa36546ea8e951c2a3b5472a90151eaa3e5478a8fffffaa435488a909522aa475482a9255232a485494a935525aa4f54a2a94d5262a4e54a0a95152baa5554a4a96d52b2a5a54bca96152eaa5f54b2a9715302a6254c6a991530aa6554d0a9a9533aa6c54cca9b5534aa6b54dca9c1538aa6f54e8a9c953b2a7354ee8c60d1a914a109ca9d7fffaa7c54f0a9ed53caa7a54faa9fd5402a7e5502aa0d5412a84550caa15543aa895510aa2d5452a8d551eaa455482a92552eaa59549aa985528aa6554e2a955534aa6d54f2a9d5544aa7d550aaa45540aa8d5542aa5554dfffd553aaab5558aab5554aaae555eaac55552ab25560aad1559aab5556caae555baab85574aaed55e2ac0557aaaf9560aac3557eab095622ac55592ab29563aacd558cab315642acb55a0ab3d5672ad355a4ab5156b2ad555a2ab6156baad955b8ab6956daadd55beab8118a9a3322a02143fffaae355bcab91572aae255c2ab995772ae755d2aba15762aea55d6abb55782af255e2abd1577aaf655eaabdd57c2af355f2abf157d2afd5602abed5832afe55feac015822b025606ac15583ab0a5610ac31585ab09561aac3bfffab105622ac3d5892b14562eac4d58b2b19562aac6958c2b1e5636ac7158eab1f5640ac955912b215648ac8d5932b28564eaca55962b2a565cacad596ab2f5662acc9599ab355668acc159bab365674ace559c2b3c567aaced59fab3e568cad095a02b415688ad2d5a4231a3470452c428ab47fffe8c315a4ab4a5686ad155a62b4e56a0ad355a7ab5256a2ad515abab5356acad555ac2b5a56b6ad715acab5f56c0ad795aeab6156c4ad915b2ab6356d4ad995b3ab6956d0adad5b62b6d56deadb95b82b7156e4adcd5ba231b56ecadd55bc2b7afffeaddd5bcab7b56faadf15c02b8156fcae0d5c2ab845704ae195c3ab88571cae255c7ab8c5716ae295c92b8d5720ae4d5caab91572cae5d5ca2b9b5740ae615cd2b995738ae755d12b9e5746ae855cfaba75748ae955d32bab5752aeb15d42baf46126828885080afffeaeb55d52bae5764aed15d82bb15766aed95dbabb8576aaeed5dd2bb95778aefd5deabc15784af015e1abbe5790af195e2abc75792af115e52bcc579aaf415e5abd2579caf555e7abd457a2af4d5eb2bd857b4af655f02bd7fffeaf6d5f12be457caaf8d5f3abe957ccaf855f42bea57d6afb95f62bef57daafc55f82bf257e8afd55f9abf657f4afe15fbabfc57faafed5fcabfe5800affd600ac035808b0156012c06580eb0316042c0a5812b405606ad025a00b4156832d035a08b41d684ad0858248c80d1b914e10a5fffd6082d0a5a16b4316872d0d5a1eb4516882d135a22b44968aad195a2eb45968c2d1a5a36b4796902d1f5a44b47168ead215a46b4956932d245a4eb4ad694ad2a5a50b4bd6962d325a6eb4b56982d2e5a66b4c569aad385a69fffd60aad365a74b4ed69cad3d5a84b4f169f2d435a7eb5016a0ad455a88b51d6a32d485a98b5296a4ad4b5a9ab5396a7ad545aa0b5456a92d535aacb5656aaad575ab0b5756ad2d605abeb56d6b0ad5c5ac4b5796b32d655ac6b5916b3ad695ad0b5c56b52d6c5adeb05118c9a41229e21516b77fff5ae0b5ad6b9ad745aecb5b56b92d775af2b5d56bd2d785af6b5f16bf2d815afab5fd6c02d825b06b6156c22d885b0eb6196c4ad8b5b14b6316c72d8d5b1eb6456cb2d925b20b64d6caad945b2eb6616cdad995b34b6716cead9f5b45fffd6cf2da15b50b6816d22daa5b52b6ad6d1ada55b5cb6996d3adad5b60b6b16d7adb65b62b6c96daadb95b66b6d16dbadba5b78b6e16df2dbf5b76b6f56e0adc25b88b7196e3adc05b96b70d6e52dc85ba0b7396e4adcc5ba2b7156e6add35ba4b73d60c23173484454c42b2dd55ba8b75d6ec2c165bacb7716edadda5bbcb767fffaddd5bbeb7816f12de15bc8b78d6f32de55bd0b7a56f72dea5bd6b7b56f3adf15bd8b7cd6f7adf45be0b7c96fcadf65beab7f16fc2dfd5bf4b7ed6fbadff5bfcb801700ae03582ffffd7022e065c0ab81d7012e0b5c12b8297062e0d5c10b83970a2e105c1eb84d708ae125c2cb86170aae195c2eb86970dae1e5c38b87d70eae205c48b885711ae225c4ab8a5715ae2a5c4cb8b9713ae285c58b8bd716ae305c62b8c971a2e355c74b8cd71b2c13463869008aa0853fffeb8dd71c2e395c76b8f571e2e3f5c7cb9057202e425c88b9157242e495c94b91d7262e435c96b9197292e505c9ab939728ae4f5ca6b95172b2e555cb8b95d72c2e5b5cb2b97572fae5a5cc2b98972f2e655cc8b9817332e635cd0b9a7fffae6a5cceb9ad737ae6e5cd8b9b5738ae705ce4b9d173aae765ce6b9dd73c2e795cf8b9e973dae7d5cfcb9fd740ae805d0eba09742ae885d12ba197452e835d08ba397462e8d5d16ba3d7482e955d24ba5174c2e995d26ba4574bae9b5d38ba5974d2e9d58228c74d1b115110aeba87fffae9e463cba8974faea05d46ba91752aea65d50baa5753aead5d54bab97562eab5d5ebac1758aeb35d68bad97592eb85d6ebad575d2ebb5d72baf97602ebf5d7abb057612ebc5d88bb0d762aec95d8ebb197642eca5d97fffd767231f5d98bb41768aed25d9abb59767aed55da8bb5d76c2eda5db6bb6576e2ed35dbcbb7576faee35dc0bb857722ee25dccbb957742ee75dd4bbbd775aeec5de0bbb9778aee95ddabbc9779aef45deabbe177b2ef75df4bbf577daef95df8bbfd7812f055dfcb0651909a4522b62165780af035e00bc197827fff5e12bc21783af0b5e14bc417862f115e28bc39786af0f5e26bc617892f195e2cbc5d78aaf1c5e3abc6978faf1b5e46bc797902f225e42bca97922f265e4ebc957942f295e5cbcb5795af2c5e60bccbfffaf315e68bcbd799af365e6abce179caf3b5e74bcf17a22f375e7cbd017a2af3d5e8ebcfd7a32f485e82bd097a7af495e94bd0d7a5af4c5e9abd397a82f515ea4bd517a9af555eb0bd597abaf5b5ebcbd657afaf605eb4bd717aeaf615ec6bd897b2af665ed0bd9d60da322348e454842affff5ed669117b22f695ed4bdb17b82f6d5edcbdbd7b8af725ee6bded7bb2f745ef4bdf17bf2f755ef2bdfd7bc2f805eeebdf57c22f825f02be0d7c3af855f10be197c62f8a5f12be357c82f8b5f22be397c7af925f2cbe517c99a435f2bfffd7cc2f9a5f36be5d7ccafa05f38be797d0af9f5f48be897ceafa35f4abe997d3afa85f5abea57d52fac5f56beb97d82faf5f62becd7daafb75f6cbed17dc2fbb5f64bee57df2fba5f7abf057de2fc05f8cbefd7e12fc35f88bf157e3afc85f92bf317e5ac1a464869208aa88585839fffd7e6afcf5f94bf397e82fd15fa6bf5d7ea2fd25faabf657eb2fd85fb4bf717edafdd5fc2bf7d7f2afde5fc0bf897f22fe65fcebfa17f4afe35fd4bfb17f6afeb5fdcbfbd7f82ff25fe6bfd17fb2ff15feebfd57fdaff85ff2bff160f7fff5ffabfe98012ffe6002c0017ffb0036008c019802b0076016c021805300c601ac039804b00f6020c04580a30136024c05580bb0186032c06980e3016603ac06d80fb01e6040c089810b0236048c0a1812b0266056c0a9814b02c604ec0bd816b02e58448c94d24915910b5fffd81830325848c0c581a30356066c0d981bb03a6070c0e581eb03c6076c0f9820303f6086c10982230486082c119822b04a6092c11d825b04c609cc135829b04f60a0c145829305560a8c15982c305b60aec16582d306160b8b08182f7fff60c6c17d82eb06060c4c195833b06660c8c1a9834306d60d2c1b1838b06b60dec1c1837307460e4c1d583bb07360ecc1e183d307e60f2c1ed83fb07d6100c1f1841b0816108c21d842b082610cc225844308c6114c239848b08d6120c23d849b08b612cb07d1919a4c22b42173fffb0926128c255605b0976130c27584cb09a613cc26d850b0a66138c27d85030aa6144c29585230a36150c2ad854b0a7615ac2c985730b16158c2bd859b0b56160c2d185b30b76170c2e985e30b9617ac30186130bb6182c2fffffb0be6186c3158632c0f6190c311864b0c76196c329866b0ce6198c33d86830d361a8c349868b0d661aec35586c30da61b2c37986db0dc61c2c37586fb0e361cac39187130e061ccc3a9873b0e861d6c3b1874b0ed61dcc3cd87830f261e8c3d587b30ef61f2c3dd60ea3263496455842db0f1fffec3e187d30fb61fac3f987fb1026208c40587e3100620cc42d882b1036210c41d8853109621ec431886b1156220c44588bb10e622cc44d88a31126230c46988cb11c6236c475890311e623ec49589131236242c4a18927fff624cc4a9894b127625ec4ad896312d6260c4c989a312e626ac4c589c3133626ec4d989cb13c6274c4f589f31426288c4ed89fb1406282c50d8a2b1476290c5198a6314f62a2c5418a4b14a629ac5398a5b15262a6c5598abb15562b2c5518ad315862b6c5758ae2c25464e69348ab885d5842c5798afffff62c2c5818b1316362c8c5998b3b16862cac5a58b5316b62d8c5b58b7317062dec5d18b8b17562ecc5e18b9317d62eec5e98b9b18162f6c5f18bf317962fec6098c2b1806308c6198c3b1836310c6258c5318bfffeb08d8c6318f631ac6398c831916324c6518cc31956326c6698ccb19b632cc65d8d0b1a2633ac6718cfb1a3633cc6818d231a5634ec6a18d5b1a66352c6b18d531ad635cc6c18d931b7635ec6cd8d8b1b4636ac6e18db31ba6372c6ed8de31c0637ac6fd8df31c158548ca0d27115d10c3fffd8e131c3584cc7118e2b1c7638cc7218e531cd6392c7318e5b1ce63a2c73d8e931d563a0c74d8eb31d863aec7698ea31d963b6c7718eeb1de63bec7818f131e763c8c78d8f0b1e563d2c7998f431eb63d4c7c18f6b1ec63e2b09ffffb1ee63dec7c98fa31f363ecc7d58fc31f963eec7e98fdb1fd63f8c7f98ffb2036400c811900b2026410c81990632056412c82d905320d640ec841907b20e6422c849909b214642cc85d90ab218643ac86d90e3219643cc8699103222643ec885911b224644ab0a51961a4622be217d9137fff644ec8a1914b22c6454c8ad917322f645ac8c591a32306464c8dd91ab233646cc8e191cb23a6478c8ed91eb23f647cc901920b2426488c915921b2486494c925923324b648ec935928324c649cc93d928b25264a8c957fffb25364b0c95d92d325964acc96d92e325d64c0c97d930b26564c6c979932326a64c4c999933b26964d8c9a1935b26d64e2c9cd937b26e64e8c9c993ab27764e0c9e193b327964f4c9ed93e327d6502c9f9940327f6504ca0d94232856512ca19943b28a6510ca316142329349e45704307fff6516ca49946b28f6520ca39948b2946526ca6194ab2966534ca5d94db2a0653aca7994cb29f6538ca8595232a3654aca9995132aa6552ca9d95432ab6558cab595732b0655ecad1959b2b16564cad995ab2b76570cae995cb2bc6580cafffffb2be6576caf596332c1658acb09961b2c46590cb1d96532c96596cb3d96732cc65a2cb4196932cd65aecb4d96b32d465b0cb6596d32d565b6cb7596f32e165becb8996e32e365c0cb9997232e965d4cb9597432e765dacbad97632ee65decbc59782c2c465469288ac085e22c3fffd196ac2f65e4cbe1979b2f565f2cbe997b32fd65f6cbd197e32fe6600cbdd982b2ff6602cc1198333026612cc21981b30a6616cc1d986330d661ccc3d98833136628cc459893317662ccc5598c331c6634cc6598db31d22c7fffd615a32e6642cc8998f331f6640cc8d9923327664ccc95994332a6652ccad996b330665cccdd997b3316664ccd19963333666ccce199ab33b6672cce999f3340667eccf599e33416684cd0d9a23349668acd219a3334a6696cd3d9a6b3476698cd399a83351585a8cbcd29916010cbfffd9a9335566a6cd599aa335766b6cd659ac335a66b8cd799aeb36066cacd8d9b0b35f66c4cda19b3336766c8cdad9b5336f66d8cdb59b7336966e0cdc59b9337766e8cdcd9bab37966eccde99bc337b66fecdf99be3381670acdf59c07fff6704ce0d9c333876708ce219c4b38d6714ce3d9c5b38e6728ce459c933906726ce5d9ccb39f672cce619cd33956738ce6d9ceb39e6740ce859d133a66746ce919d4b3a56750ceb19d3b3ab6754cec19d6b3ae6762cec99d9b3af676aced19dc33b9676eb0c91981a5122e221c99dd33bb677bfffd9db33bc677ccefd9e133c06788cf059e333c76794cf159e1b3c86798cf3d9e833cd6796cf259e9b3ce67a2cf5d9eab3d867accf499ea33db67b2cf719eeb3de67c0cf959ed33df67c2cf899f1b3e867cccfb59f3b3e4fffecfa59f533eb67d8cfb99f833ef67e4cfd19f8b3f767e6cfd59fb33f867f4cff99fcb3fb67f8cff59ffb4006804d00da0334016808d025a03b4086818d015a05340d6816d039a07b4106822d051a09b4126838d055a0bb4166830d065a0db41e6834d07d61a232b34a845d0431b42034abfffda10b4226846d075a1434266848d095a15342d6858d0a5a1734276862d0ada19342f6860d0d1a19b4366876d0d5a1cb4406870d0dda1d343c687cd0fda1eb4416888d10da213447688ad119a24b44a689ad131a247fff68a06941a25b44e68a2d13da29345668a6d15da2ab45468b4d161a2eb45968c2d171a2f345f68b6d181a31b46268c8d1a1a33346568d2d1b1a35346768dad1bda35b46e68e0d1c9a39b47168ecd1dda3c347468f2d1e9a3ab47c68f6d1f5a40347e6902d20da412c30466269588b80870690ffffda429a596908d225a4334886914d231a45b48d691cd245a47b4956920d249a49b494692cd261a4cb4976934d26da4e349d693cd285a4fb4a06946d289a5234a66950d29da52b4a9695ad2a9a5934af695cd2c1a58b4b3696a6961a5a7fff696cd2dda5d34bb6970d2f1a5eb4c16972d301a6134c36988d2f9a5fb4c5699cd31da6334c86994d325a65b4cf699ad331a6834d169a4d351a69b4d569aed369a6b34d969c0d385a7134e369b6d391a72b4ea69ccd3a5a73b4eb69dcd3d1a76b4e8585c8cd8d29116410c8696bfffa30d69e0d3c9a7634ef69e6d3c5a7cb4f569ecd3e1a7bb4fa69f6d3f1a7f34fd69fed41da8235006a02d40da8135066a0ad42da8435096a22d441a8535156a26d80db0036016c04d811b0336056c0ed821b0536096c19fffcd2bb60e6c1ed82d18536116c20d849b09b60d6c30d855b0a36176c36d859b0d36196c3cd881b0e361d6c4ed87db10b6226c48d88db12b6266c50d8b5b16362f6c52d8c5b1536336c60d8c9b1b36356c56d8ddb1c363a6c68d8f5b1f363b6c78d8e5b1fb6436a24b0c51a01a5b22e421d3fff9a5c6c808d05b2136446c8cd905b22b6476c90d92db24b64c6c9cd929b26b64f6ca0d945b2936536caed951b2ab6566cb0d965b2db6606cb8d975b2d36616cbed995b3136686cc6d991b34b6666cd4d99db35b66c6cdcd9b7fffb6714670d9c8d1cb6736ce0d9bdb3a36756cecd9ddb3cb6786cf4d9edb3fb67c6d02da09b3eb6856cfcda0db4036846d0cda1db4636896d16da29b46b6926d20da21b47b6916d26da51b4bb6956d34da59b4cb6986d38da6db4eb69e6d3eda81b50b6a26d46d451619a34534be457843ab6a5fffeda99b5236ab6d50da9db54b6ad6d58daa9b5736af6d62dac1b5936b56d66dae1b5a36b66d6edaedb5cb6bd6d74daf1b6036c16d88dafdb6136c86d86db15b6336c96d9adb1db6536cc6d96db45b6736cf6da4db41b69ffff6da8db55b6b36d76db0db71b6cb6db6db4db75b6f36e16dc0db89b71b6df6dcadb99b75b6e86dd2db91b7636f16ddadb9db7536f06ddedbcdb7936f56deedbd1b7b36f86df6dbe9b7eb6fc6df2dbf9b7fb7016e04dc0db8037066e08dc15b84b7076e1cdc29a8b2c40466469808ba8871fffedc2db87b7086a2edc31b86b7106e22dc49b89b7146e2cdc55b8db7186e34dc65b8bb71c6e40dc89b90b71f6e4adc75b91b7266e48dc9db9437296e56dcbdb96b72a6e58dcb9b9937316e68dccdb9837376e6adcd9b9c37396a30dcebfffb73d6e7cdcedba0373c6e7edd0dba2b7446e82dd09ba337496e90dd1dba5374b6e98dd35ba837576eaadd3dba8b7536ea8dd49bac37566eb4dd6dbacb75c6ebadd79bb037636ecedd85bb3375f6ec4dda5bb737686ecadda9bb5b7706ec8ddb1bb6b51b58828d0cd32117310e6653dbb7b772fffeddc5bb9b7756ee8de01bbb37796ef0ddddbbeb77c6ef6ddfdbbd37856f02de0dbc237826f0cde1dbc437896f16de35bc5378e6f18de51bc7b7926f20de45bcab7936f30de5dbcd37996f2cde6dbce379e6f42de75bd17fff6f40de95bcfb7a96f46de90ca637a76f4cdebdbd537ab6f5adea1bd637b06f62dec9bda37b66f66deddbdcb7b56f74dee1bdeb7bc6f80df05be137bb6f8edf0dbdfb7be6f88df15be4b7ca6f8cdf21be737d26f96df45be637d06f9adf3dbe9b7d46a32b0d91a49a5d22ee21dffffac446facdf55bec37d96faedf69bee37db6fbadf85bf137df6fc6df81bf237e56fcedf99bf437e96fd6dfb5bf737ea6fd8dfc9bf7b7f06fe8dfd9bf8b7f36ff6dfddbfd37f56ff0dfe5c00b7fc6ffae001bff38036ffee01ffffac457004e025c0238057010e029c0838067016e061c063811701ae03dc0bb8137024e051c0ab81a7032e059c0db81c703ae095c10381e703ee085c1138247046e099c14382b704ee0b1c15382f7052e0b5c1738307062e0d1c19383b706ee101c19b8367070d471623234234c645e443cb835fffee0f1a8eb839707ee0e9c20b83d7086e109c223845708ee119c24b8487094e12dc27b84e7098e149c28b85870a0e14dc26b85970aee159c2a385570b6e17dc2e385e70b4e185c30385d70c4e18dc33b86470d2e195c35b51afffee1a9c33386870d8e1c1c37b87270e2e1d1c36b87370eae1e5c3c387a70ece1edc3fb87770fae1f1c3f3880710ce205c41b88a7104e211c42b88c7110e21dc4738897116e23dc4838927122e24dc46b894712ce255c4bb8987136e269c4e389d7132e27da912c42468c69948be087cfffee285c53a3337146e295c5038a47144e2adc5338aa7150e2bdc54b8ac715ae2cdc5738b77160e2d1c58b8b2716ae2e1c5b38bd7178e2e5c5d38be7180e2edc6138bf7186e315c6338c97182e311c65b8c8718ee335c6538cc719ee3451a438d0fffee349c69b8d571a8e361c6b38db71b2e369c6bb8dd71b8e379c70b8df71c6e389c72b8e071c8e399c73b8e971d0e3b1c7538ed71d6e3bdc7938f371e2e3d5c7738f071e8e3d9c7bb8f971f0e3fdc7e390071f6e40dc7d39027202e411c833520586a8ce4d1e11381078e423fffb8fd720ae41dc853909721ee42dc86b90e7220e445c8b39137218e449c8a3918722ae45dc8cb91a7236e481c8eb91c723ee485c91391e724ae4a1c9239267246e4bdc93b9297254e4b1c98b92d7256e4cdc983932726ae4dffffb9347278e4d9c9c393e7272e505ca1393a7276e511c9fb93d7280e515ca1b946728ee521ca4b94b7294e53dca6394d72a4e539ca9b95072a2e55dcacb95572b4e551cac395d72b6e559cafb96372b8e581cb1396172c8e595cb3396872d8e59dcb6b96f6a42b10d1a21a7022fc21dbfffa34b72d6e5a5cb5397272dce5d1cb8397572f0e5c5cb9b97672f8e5ddcbcb97b72f4e5f5cc0397f7302e609cc1b98472fce619cc439877314e615cc4b98b7318e641cc7b98d7324e64dcca3999732ae645ccdb998732ee659ccd399c468ffffdcceb99e7340e67dcd0b9a27346e695cd339a97348e6a1cd3b9aa7358e6adcd739b2735ee6b5cd839b67366e6d5cdbb9b17368e6e1cdd39bb7372e6f1cdeb9c1737ee701ce139c3738ee735ce2b9c67388e721ce4b9ca7396e731ce839ce73a2d479623a34a34bc458843139d3739ffffdce939d573ace751cec39d773b2e769cefb9db73b8e785ceeb9e273c6e779cf039e473d0e795cf339e973cee7a9cf5b9ec73dee7c5cf6b9f273e0e7cdcfa39f573eee7d9cfc39f973f4e7f9cfe3a0073fae7edcffba017408e80bfffba07740ae829d01ba087412e83dd073a10740ce831d05ba117424e835d09ba14742ae861d0b3a177432e869d0dba237438e875d12ba1f7448e899d103a22744ee8add153a217452e8b1d143a2f745ae8c1d18ba347464e8b9d19ba357470e8d9a922c49469869848b388677475fffd1a6ba377472e8edd1f3a3c747ae901d1fba427490e905d21ba44748ae919d24ba477494e92dd28ba4c749ae949d27ba5574a8e94dd2b3a5074aee981d2c3a5a74b8e96dd2eba5f74b2e985d2f3a6374c8e999d32ba62fffe8d39d343a6774d4e9b1d34ba6b74dee9c9d383a7574e2e9ddd39ba6d74dce9d1d3b3a7a74f0e9edd3cba7c74fae9fdd413a867500ea05d423a88750aea1dd41ba89751cea31d453a8b751aea3dd493a917520ea4dd4a3a967530ea5dd4aba997534ea6dd4e351f58a28d3cd38917610faea75d507fff753cea85d533aa2753eea8dd54baa57548ea9dd543ab27554eac5d55baac7568eab5d57bab57560ead9d59bab9756eeaf1d5c3aba7580eaedd5ebac2757eeb05d5f3ac47586eb21d633ac5758eeb25d66baca7597fffdd663ace759eeb45d693ad075a6eb61d6abad675b4eb51d6cbad775b6eb75d6e3ae675beeb81d70bae275c6eb91d73bae575daeba1d75baea75d2ebb9d77baf175d8ebc9d79baf075e8ebd5d7b3afc75f4ebddd7c3afd7600ebe5d7f3afb75feec05d823b066a46b1211a91a6222f021e3fffa35058948d45d813b057606ec21d853b077616ec25d86bb12761eec31d883b147622ec4dd8abb177632ec61d8b3b1c763cec69d8dbb1d7640ec7dd90bb227646ec91d92bb267652eca1d953b2b7658ec9dd96bb2e7662ecbdd99ffff58968d5119a3b307668ecd5d993b38766eecf5d9dbb3a766cece5d9e3b427682ecfdda03b437688ed19da3bb48768aed25da6bb4a7698ed2dda7bb50769ced4ddaa3b5976a2ed55da93b5776b4ed59dac3b5d76b6ed71db0bb5e76beed81db23b6276cad495626a35534e845e843d7fff76c6ed9ddb53b6676d2d49ddb5bb6d76d0edb1db83b6f76e4edcddbb3b7176e8edd5dbbbb7876f4edfddbcbb7b76fcedf1dc13b7d7700ee05dc1bb84770cee1ddc5bb89770aee21dc53b8c771aee45dc83b8e7724ee3ddc9bb95fffed4a1dcc3b997728ee5ddcb3b9a7736ee71dcebb9f7740ee85dd13ba67746eea5dd23ba7774aeeb1dd5bbad7750eea9dd7bbb0775ceec5dda3bb3776aeec9ddb3bb9776eeee1ddd3bbb777aeef1de0bbc0777ceefdde13bc3778aef19de3bbc47790ef25a96ac4c46a669c88bf887e10feef2bfffbbcb34e6ef31de6bbcf77a0ef51de93bd577a6ef45debbbd677b0ef69decbbdb77c4ef71defbbdd77bcef81df0bbe377c8ef99df2bbe977d4ef9ddf43beb77dcefb1df7bbed77e0efc9dfb3bf477e2efdddf9bbfbfffe69d8441bbf877eaeffde02bbfa77f2eff1dfebc007804f005e01bc04780ef019e053c0d7810f025e05bc10781ef031e08bc147826f049e073c197834f055e0b3c17783af061e0e3c1f783cf081e0dbc217844f09de12bc23784cf091e143c297854f0b1e19352a58a08d70d3a917b10f7fffd6273c2b34cef0b5e18bc2f7860f0d1e19bc357872f0d9e1c3c3c787af0dde213c3a7876f0f9e1fbc407890f105e21bc47788af111e263c4b7892f135e233c4a78acf139e28bc50789ef149e2a3c5378aaf15de2dbc5878b4b13de2e3c59fffef17de303c6378baf189e323c6578c2f198c47bc6778d2f1a9e343c6e78d6f1b1e36bc7478e0f1bde393c7378ecf1d5e38bc7878f4f1f5e3cbc777900f1ede3e3c7e78fef205e423c82790af219e41bc877910f225e483c8a791ef22de493c916a4cb1491ac9a6622ca2199e49bc94792bfffde4b3c977930f271e4d3c9b793cf265e54bc9d7942f27de523ca07950f289e51bca7794cf295e553cab7958f2b9e56bcaf7960f2c5e59bcb27974f2d5e5bbcb4796cf2e1e5cbcbc7980f2ede60bcc2797af321e5fffff7988f31de61bcc67994f315e663cc97996f33de66bcce79a2f34de693cda79a8f365e6abcd079acf35de6e3cdb79b0f381e6f3cdf79c2f389e71bce779baf391e72bce879d2f399e76bcea79d6f3b1e77bcf179eaf3c1e793cf479f0f3cde7b3cfa79eed4b1629a35634ee45f4440bcff79f2f3f3fffbcfb58a8f401e7ebcfe7a02f409e81bd047a0af419e83bd087a12f429e85bd0c7a1cf435e87bd137a22f465e883d147a30f45de8dbd217a24f489e8abd1a7a40f491e92bd1c7a4cf48de94bd167a4ef4a9e95ffff58acf4b1e96bd2e7a50f4bde98bd307a64f4e9e9abd347a6ef4e1e9b3d3c7a7af4cde9cbd3b7a7ef4f9ea13d417a80f521ea33d447a86f515ea3bd497a96f549ea7bd4a7aa8f541ea8bd557aa6f565eae3d567aaef561ead3d5b7abaf585eafbd627ac0f58da94ac5746b069e08c0088058aaf57bfffa3577ac8f599eb3bd687adaf5b1eb4bd657adef5a9eb5bd707ae6f5c5eb93d6e7af0f609ebabd747aecf5ddebcbd7a7af8f605ec1bd807b08f619ec2bd897b0ef631ec73d8b7b1ef635ec53d887b20f649eca3d9158b5fffdec9bd967b34f65d16d3d9b7b30f655ece3d997b3cf681f803da17b3af68df813da27e06fc19f80bf057e0efc11f853f097e18fc2df86bf0e7e10fc3df883f147e22fc59f8abf127e2efc69f89bf197e3afc79f8fbf187e36fc71f90bf237e40fc99ecfb52b58b28d68d3c91811104fc91ed33f22fffefc95f93bf2a7e50fcb1f96bf2b7e52fcbdf973f317e68fcc1f993f357e70fccdf9bbf367e72fcf1f9d3f427e82fcf5f9dbf3e7e80fd0df9fbf467e88fd21fa4bf457e94fd1dfa5bf4f7e98fd41fa6bf4e7ea3fffded2bf537ea8fd49faabf567eaefd65fad3f587eb6fd71faf3f5d7ebefd81fb13f637ec8fd99fb0bf657ed2fd9dfb5bf6a7edafda1fb63f6f7ee4fdb9fba3f707ee2fdd5fb9bf767eeefdfdfbd3f7c7ef0fde5fc0bf7b7f00fe09fc1bf7d7f08fdf9fc3bda46a5cb1611ad9a7b23082213fffbf857f0cb175fc5bf8a7f10fe35fc8bf897f18fe41fc9bf8f7f24fe39fcbbf987f2cfe51fcabf997f34fe6dfce3f9e7f3afe7dfd2bfa07f42fe8dfd13fa87f4efe91fd4bfab7f58fec5fd33fae7f54feb5fd7bfb07f64fecffffac5b7f68fed5fdbbfb67f70fee5fdd3fbc7f76fef9fdebfc57f80ff05fe1bfc27f88fefdfe3bfc87f8cff25fe5bfcd7f94ff31fe73fd37fa0ff3dfe93fd17fa8ff55feb3fd77fb0ff69fecbfdb7fb8ff7dff03fde7fc2ff95ff3bfdd7fccff8dff13fe87b4ed4c562e235d34fa46084453da9fffeff91a983fe97fd4ffadff63fed7fdcffbdff93ff07fe2ffd1ffb3ff77ffaffe5ff9bff87ff6ffe9ffac0028000fff9ffe40057fff00060024003800f001a004c008801d0032005c00a801b0042007c0138023005200b3da8fffed4be00ac0128031006600bc0208035006e010c01d803f007a011c01c804b00920134022805300ae013c02a805b00a2016402e805f00ca0184033806900c601ac036807300ea01bc03b8071010601e403f807b0102023403e80850112021c0488092f6ada992c7146bc6a008c1888646c1fffe025c04a808f0116026c04c809f0142027405a80a3014e029405480ad016202ac05780b7016602e405d80c10186031405e80c7019202fc06680cb019e034406980d901c2035406b80dd01b6037c07880e301ca03b4073fffe8dc603a407780f301d603d407c80fd01ee03ec07f810102160414084810d022e041c0888115021e040c08c811d0226046c08f812102460494094812d024e04c4095812f026a04ec09b813d027e052c0998139028205140a681470292053c0a1815902a1ed7b53358bc8d7cd3f9185110bfffe054c0ab815502b605740b2815f02d2059c0b6816102c605bc0b5817302e205d40bb817b02f205f40bf8181030a060c0c581870312063c0c8818d0326066c0ca8197033a06640d0819f034606940d481a7035606bc0d681b3fffe06e40da81b7037e06c40de81bb0382071c0e481cd038607140e781d1039607540eb81d903b607740f581d303be07840f181e503ce07a40fb81f503f207c40f781ed03f607cc0fe81ff040608041038205041a08541048211041e0864109820b043e086bdaa6a68b1c11b91a7a230c221ffffac5f8216f6b5ed8c10e8223044208941168227045208bc118822b046e08cc11c823504760924121824f047a08fc122824d0482091c12d824b04a6095c12a825d04b20944131825f04d2099c132826104d609b413a827104f563941377b65fffded84139828504fe09e413e827705020a2c141828d050e0a4414e8289051e0a54149829705360a6414f82a1054a0aa415782a3055a0ae415582a705660ad415882c505760af415f82c3056e0b1c16082c905960b5416782d105ae0b4c1667b6ad505630a36434d245a4434a3617b5905b60b6416e82dffffe0b8417182e905ca0b9c17582ed05e20bcc17a82ef05f20bec17b82fd06060c2c18082ff060e0c14187830906260c341888315062e0c6418d831d063e0c841918325065a0c9c194832f06620cabdb38333fffd1b1c19a833706720cec19f8343067a0d041a38345069a0d641a48353069e0d6c1a5835506a20d7c1ab836506c60d741b0836b06ce0da41b6837106de0dcc1bc837506ee0e141be837b07060dfc1c08389070e0e3c1c5838d07220e4c1ce8398f6d1aa12c7346e06a048c5088c8397fffdedb41d1839507420e6c1cf83a5074e0ea41d683ab075e0ecc1d883b5076e0ee41dd83c1077a0efc1e183c5078e0f241e583cd07a20f3c1ea83d307b60f641eb83e107be0f8c1f283dd07d20fac1fb83ed07e20f9c1f7fffef6e20fd41f983f907f60ff420183ff080210242058405081a101c20784130822105c20a8419084610ac20e8421084e106c20f8429085a10942188433087610dc21a8441088610f42178439087e111c224844508a2112c2298455089a1164227845708bdedbb53558ea8dccd3e11871111fffd63bb544845b08c1eddc231845d08ce11b4237846908ca11ac23d847108e611e423a847708fa120c23f8481090a121c244848b091a123c2498491092e12642518495093a12ac24d849f094a12b425484af094212c425384b2d4e7fffbdba84b6b0e612d425c84bb097e130425e84c3098a131c26984cd099e132426584d109aa135c26c84db09ca137c27184dd09ce138427484ed09d613bc27d84f509e213cc27e850509ee141c27f84f90a02142428685030a22143c28585130a2a145bdbd6a80b1d11ba9a7e2310222ffffc28c851a6a0a147428f85210a46149429385290a6a14ac29685310a5e14cc29d85390a6e14f42a285430a7e151c2a585510a82154c2a4854f0aae15542a685590aba157c2ad85610ac615942b3856f0ad615b42b485730ae3fff9a83857f0aea15e42bb857b0b0215f42c185850b1616242c7858d0b2616442c385990b2a165c2cf859b0b4a168c2ce85a70b4216ac2d485af0b6a16b42d885b30b6e16e42de85bf0b7617042e185c50b8e17242e685d30baa172c2e885d90b9e175c2ed7b72d50d63b2377350a4624444ffff58f0d521aa2bdbf7b870bc217942ee85e70bc617ac2f485df0bea17b42f785f10be617dc2fc85ff0bfa180430485fb0c0e1814301860f0c16183430886150c26187430b86190c36187c31286270c461884315862d0c5e18d2c796a93fffdaa33dbe7b8b0c52190431886370c7618fc31986430c7218f4324864b0c8a193c323864d0cba194432986550cb2195c32d86630cbe199c33086650cd219c433586750cee19bc339867d0cf219b433d867f0d0e1a2434686830d021a14349868af701aa72c7b46ec6a108c5888d868ef533fffc3487b790d4a1a5434f869d0d361a5c35486a70d321ad435186ab0d421acc35d86af0d6e1ac436086ad0d721afc35e86c50d861b4436386cb0d9a1b3c36486d30daa1b5c36e86df0db61b8c36c86e10dd21b943757b89fffe1b9c37686ef0dee1bcc37886faf5361be437e87070dea1c0c38586ff0e0a1c2438087110e2a1c4c386870f0e361c5c38f87190e3a1c8439387350e461ca4395872f0e5a1cec39987250e621cdc39c87410e7a1d0c39f87470e961d243a687530eb5ee3354758f48de4d43918c1120f71ffffac3722790e9e1d443ae87450ebe1d9c3aa87570ec21d643b287690ec61db43b587730ede1ddc3b887750ef21dec3c0877d0efe1e0c3c4878b0f0a1e1c3ca878f0f221e343c987a10f2e1e8c3cc879d0f361e943cf87a90f5563ebdc922cdfffe1e9c3d887ad0f7e1edc3d787b30f6a1eec3dc87c50f7a1f1c3e687c10f9e1f0c3e487d10fa61f2c3eb87d50fb21f6c3ee87e10fce1f7c3f287e30fd21fac3fc87ef0fda1fd43f888010fe61fec3fe8807100a1fdc3ff880b101a200bdc86a6cb0e919d1a3a227420e9ee17fff58f9101e202440a88191022204c40b881b103a207c413882110462094414882b105e20c4419882d107220f441a883f106e2104421883b108e21344248845109e212c428885b10ae2154432885310b22174430886310bffffbdc158fd10ce21ac434887310de21b443d887710e2221443a88791102222443f8887112621f44458883112e22344478891113a225444c88a3113e228445288af113622a445988a7115622c445c88bd117622fc45b88c1116a231446188ad118e23244677b96d53d641237b351046344507fff6a951195ee6446888cd11aa235c46c88d311be236c46e88e711c2238c47488ef11d623b447888e511e623d447b88f911f6240c47f88fd120224144858909120e244c488890f122e246448689151236247448f89211246249b54b8928f72bfffc492892b125a24bc49c8931126624d449d8937127a251449f89411286252c4a48947129e25444a6895512a625644ae895712c6256c4af896512d225844b3896b12e625b44b8897512fa25ec4b7897912ee26044c28983131225fc4c38990f735aa6ac6346ca69b48b6886dffff131a263bdd1898b132626544cb899d133626844d18999134e26944cf89a9135a26ac4d789b1136626e44da89b7137626fc4de89c11392271c4e689c3138a272c4e889cf13aa274c4ec89d713be27744f089db13c627944f47b9dfffe27ac4f689e713de27fc4f889f313ea27f44fc89f7140627ec5028a01140e28245058a15141e284c5088a191442283450b8a1f143a286c5118a25144e28a45168a33146a28c45178a2b146e28fc51d8a39147a29245208a45148e290c5268a4b14adef1b55159008dd0d4311a011488df7fff9a8a6aa8d531ee9c5298a4f14a2296452d8a5d14aa299c52f8a6114c629945358a6914de29b45398a7b14ea29f45388a8715022a1453b8a79151a29fc5418a8f152a2a445458a93152e2a2454c8a9b15422a8c54e8a9ed543fff9a896aa48cd5ef045528aa9154e2aac5578aad15662ae455a8ab115762af45618ab715822afc5628ac715922b4c5658ad115aa2b3456b8acf15b62b7456f8ae315c22b645738ae915ca2bac5788aed15e62c0c57a8af715fa2be45778afb15fe2c13de46aacb1fd1bc1a8b2320228a2c3ffff8b0116111bfc5838b0b161a2c4c5888b15162e2c7458d8b23163e2c845938b2b165e2cb45928b29166a2ccc59c8b3d16762cdc5988b49168a2cfc5a08b43168e2d2c5a98b4d169e2d545a88b5916c62d5c5ad8b5f16b91bd7fff8b6b16ca2d9c5b08b6f16d22db45b88b7916e62dd45bb8b7b16fe2e045be8b83170a2e345c58b87171e2e245c88b9717362e4c5ca8b99173e2e845d18ba5173a2eac5d48ba7175e2eb45d88bb717662ed45e08bbb177a2ee45e58bc3178a2f345df7ba0d561641a37e3544468c451b5536ab3fffdaabb55a8bc717922f3c5eb8bd317aa2f745e88be517c22f645ef8be917b62f9c5f58bed17c62fbc5f98bf117ee30245fa8bf917f62ffc6008c0518062ff46038c0f182230346058c17182a306c60c8c13183e307355b6abbfffdaaab53a8c21184630ac6138c25185e30b46148c35186230cc61b8c39187e30f46218c41188e31146248c5518a2312c6278c5318be315c6268c5b18ba31846318c5918ca31ac6348c6718da31c463c8c6f18e631d463b8c7d190231ec63f8c82f789aae2c8547026a308c7088effff19091c03de68c87191632346448c8f1922324c64a8c971932327464f8ca11946326c6528ca9194e32ac6578cad196232f465c8cb5196e32fc6598cbb1982330c6638cc5199233346658ccf19a2334c66b8cd519b2337c66e7bcbfffd1be466d8ce719c2338c6728ceb19da33a46788cef19e6340467b8d031a0a34246838d0b1a1a34546878d131a2e344468c8d1b1a4234746918d271a3e34a46968d251a6634ac6978d351a6e34c469c8d411a7634f469f8d431a8e353c6a58d4d1a89ef7b56359028e0cd4711a11142f787fffb55e8d511ac635846b2900b1ace40246a49001200a400c8079011200e404c8069015202e406480d901d204a407c81090232056409c814902d205e40c481a90332072410481b903d207e410c823904d208a40ec8259048d587fffc6b47bd11ada35c46ba904f20a235dc829905b20ae418482a906320be41ac833906520d241b4837908120e241d483b907d20f241cc83d908920fe420c842908b211a4254843908f2122425c84c909b2126427484f90a1214a42a485190a7215e35abde76ae0b2111c41a8d2348229bfffbde98d6f1ae635ec6c18d7f1af242ac85690b11b1242cc85b90bb216a430c85f90c1218a431c86690c92196433c86990d721a2436486a90df21b6437487090e321ce43a487590e521da43c487790f321ea43dc87d910121f23603debffff1b1a36146c38d8f1abe35f487e90ff220a441c884910b220644348889115222e446c8879121224a447c8899127225a44a4891912b226244dc89a9133227e44bc89c9145227a44ec8a791492282450c8a5914722a245548a6915322b2456c6c57bd8d57d643a38635204644448ffff8d931b29ef746cd915722ba457c8b0916522c6459c8b4916b22da45c48bf917722e645d48bd916f230a461c8c09189231646348c891832326466c8cc9197232a46748c791a12346467c8d491a52356469c8d891ad235e46cffff8d96f7c646d46c88d99238246dc8dc91bb237a47148df91c3239e471c8e591c9239a47448ea91d323b6475c8ef91e923c647848f591e523ce47b48f791f123ea47cc8fc91fd23ee47ec8ff920124064814904920f240e482c9089215242e483490c8d9cf7b5ab02c8847046a848d308a8ffff1b8a484c6cf9220d5c6373490e470b2436487c91192252452489c9169233245648bc91a9237247e48c491d9241248e49149219249249a492c928924f24ba4954929925924be496c930926524d2498c935925724da499c937470ffffdab9c6e08dc924f649cc6e9927124ea49f493b928524f249fc943928125064a249469291252e4a4c9459295251e4a8494d92a3253e4a9c95492ab254a4ad495692b1255e4acc95b92b925764af496092c5257e4b0c96492c7259e4b2c96892cd1b85ef93572590c8e10d5011a5114a8e27fffb5656aeb1b45ef546e792e725a64b6496d92d525ba4b5c96f92e525c64bac97092ef25d24bb497a92f125f64bdc979930525fe4c049839309261a4c2c9889303261e4c5498b931926264c7c98d9321264a4c749939328d5d3fffb5778dca8cddefcc6e3932f265a4c8c995933126664cdc99c9335268a4cec99e933f26824d2c9a1934926a64d349a3934f26ae4d6c9a8936126c64d549b4935f26ca4d9c9bc936b26da4dc49b7937d26e64ddc9bf937b27064dd49c49381270e3743df56af2b22d1c51aa5234e229e375c6ecffff1baa37749c2938d27264e2c9c8938f272a4e5c9cc939b273e4e749d093a527464ea49d993a727564ec49d693af276e4ed49dd93c527864efc9e393c1279a4f249e593cf27aa4f649e893dd27ae4f6c9f093df27a7fffc6ef93e51bc2376c9f493eb27ce4f8c9f68c3b27de4fc49f993f927ea500c9fb93ff27f64ff4a02940728025044a06940b282a5024a0b940f28365084a13941f284a504ca14942b285e50b4a119431287250cca1a94372876510ca209447287a50fc6f17be6d5d9644a38c354646a0454a38e591dfffe512ca226a1b289e5124a26945128a6515ca2d945528b25174a32945f28c251a4a33946328e651bca36946b28fe51d4a389477290651eca40948729125234a45948529225254a479493292e526ca4c949f293a528a3a1fffeb22a5284a536af1294a52a4a5594b3295a52f4a5794bb296a52c4a6194b9297e52dca6094cb298a534ca6394cd2992535ca6794d529b65384a7294ed29a2537ca7194e729e253a4a7594ef29e653e4a7b94f529f653f4a83950b29fe540ca828de4f7e1abd2c8c47446a908d108aefffef7ea37a46f3950d1bda5404a84950f2a2a545ca8995112a365464a93951d2a3e54a4a9095232a4a54b4a9a952b2a6254eca9b952f2a8654fca9995412a92552caa295472a9e5534aa895572aa6557caad95552ab255b4aaeffff1bd5ef846f78df52ac25594ab195672ad655a4ab795732af255d4ab8957f2aee562cabe95832b0e55ecac095892b0a563cac695912b2a564cacb959b2b465694ad095a72b3e56acad695a92b5e56c4adb95b32b6a56ecade95b92b8256fcae195c91be1efa357b591a8e80d5391aa1154d5f1eea7fff47471bf237ccae695c52ba2574cae795c72b965754aed95d72bc2578caec95dd2bbe57acaf395e52bd257b4af795f12bf657ccaff95f52bee5804b06960b2c0a580cb0396112c2e5864b0796092c2a5874b099621fffd1d2c6fb8dfed4ddefe4b0d961f2c52588cb1296272c5658c4b19962d2c6e58bcb1a96412c8658ecb1f963d2c72591cb22964d2c925944b2796552ca6596cb2b96612c96597cb3196692cca599cb35966d2cde59c4b3b96732cf259d4b3e967f2cf637ebdf66afab2411d59aa8235622ad650c701fffef7f65a04b43968d2d0a5a0cb44968f2d165a4cb4896952d425a5cb4c969d2d4a5a7cb5196a92d365aacb5996b12d4e5ab4b5a96b72d765abcb6096bf2d8a5b0cb6596c72d925b44b6696cf2dae5b54b6e96df2db3fffbdfb8dfcb1825b4cb6d96e12dc65b9cb7596ed2dca5ba4b7c96f12de65becb7b96ef2dfa5c04b7a96ff2e065c14b8397092e165c44b86970f2e265c54b9097172e365c8cb8f97272e4a5cacb9497332e5a5cc4b9a97372e765cbcb9c97472e7a5d047007beed5fd65023a6355a46a4456be027bfffffdf034b9f97432e925d3cba2974b2e9a5d44baa97572ea65d64bad975f2ec65d84bb3975d2eca5da4bb5976f2ee25dccbb697812eee5dd4bbd977f2f0a5e0cbc3978b2f125e44bc6978f2f265e54bce97992f2e5e6ffff7c072f41f004bd197a52f4e5ea4bcf97b2f4765ebcbd597ad2f6a5ec4bdb97b92f7a5eecbe397c12f7e5f0cbe297c92f965f34be897cf2faa5f4cbeb97db2fbe5f84bf197e92fca5facbf397ed2fde5fdcbf997f52fe25ffcbfe97f930065fecc028e20f805ac02ca347486a988d688af8e0bfffdf08c7119800d61260347139811300e602cc0498153036603cc0f981730326074c1498133042608cc129827305660b4c179833306e60c4c1d9835308260fcc2398513092610cc27984530aa6134c25985730b2616cc2ffffed60e381c714985cf7fa6184c298cfb30ca618cc33986930d661c4c39986d30de61d4c3c987b30fa6204c3f988330ee621cc42988d3116623cc4d989131266224c4a98a3314e627cc4b98a5314262acc5498b3315a62e4c5798b7316262d4c5d98c71c49f09b57e59448ea8d5491ac11591c5bfffc7178e311c6638ecc608e35317e630cc5e8e2b319a632cc6298d531926344c6798d331be635cc6d98dd31b26384c7598e331ca63a4c7398ef31da63c4c7998f531f663dcc7f9905320e6404c8199093222642cc8699131c87fffc71b8e391c7a38246d2990f19f2646cc8a9919322e647cc959921323a648cc929927325264bcc96993b326264dcc9f9941327a64d4c99993932866524ca2994b32a2651cca7994d32a66554cab995b32be658ccb0996932ce6594cb5997732ea38fbe086b02b2911d39aac236022c3fffccb77c211c8a65c3582996d32f265cccbe997f330a660ccc3998932f66604cc599913326665ccc69995331e6664ccd99a1333e669ccce99a3334a66c4cd599af335a66a4cda99b7337e6704cd999bb338a671cce199cb3399ac2ffff7c251c926724ce899cf33aa674cceb99db33ba6764cf199df33c26794cf399eb33d267bccf899ed33ee67d4cfd99fd33e667e4d0099ff34066834d029a0b340e686cd049a0f3422684cd0f9a153442689cd119a1734526894d169a2b345e68d47267c2ad681652a3ac356046b8458aca69a30f863fffc7279a37346668e4d1f9a3b347a691cd219a4534826924d269a4b349e6954d2b9a5334a26964d2d9a5d34c26994d2f9a6334de699cd359a6934e269b4d399a7534ee69ecd409a7f35126a2cd429a83351a6a3be1afffeb2466a1c7209a9d35226a8cd499a99352a6a5cd4d9aa1354a6a7cd589aa7355a6aacd549aaf35666ad4d5e9ab735766afcd5c9ac535866b1cd669ac1359e6b44d699ac935966b54d6b9adb35c26b7cd719aeb35ce6ba4d769aef35ca6bc4d798e50f851ac32ca847506aa88d888b2fffef85e391c7298e4b35ee6be4d7d9aff35ea6c0cd7e9b0536026c1cd859b09361e6c34d889b13362a6c5cd8c9b1d36426c6cd8f9b29364e6c8cd989b2536566cb4d999b35365e6cfcd9b9b3b368a6d0cda39b4136966d34daa7c2d1d07fffcda48e5f36a66d5c7409b5b36b26d74da79b5f36a26d84db19b6536ce6dacdb79b6936da6dc4db99b7b36ea6ddcdbf9b7937026e14dbe9b8337126e2cdc39b8f371a6e44dc99b97374a6e7cdd09ba3374e6ea4dd59bb5375e6eb4dd89bb31d0df0cb587591e8e34d47918f111ed4e3fffcddc9bb73779f0dc6a99bbf1cb26f04ddd9bc3378e6f34de29bc9379e6f2cdea9bd337ae6f44dee9bd937b66f7cdf39be137ca6f8cdf49bed37d66fbcdf89bf337ee6fd4dfd9c01380a700ce039bff3812702ce069c0ed6223a13e1d9c1bfffe7044e0a8e8d382e704ce0c9c2338427074e0f9c25385270b4e189c27385e70cce159c37386a70e4e1d9c3d389270fce219c41389a7144e229c47389e712ce299c5538c2715ce2f9c6b38c6716ce349c7138ce7194e369c6f38ea395be1c6a78b0e119e9a3d227a20f7fffce3f7bab1d1271cce3c9c7d390e71dce409c83391a71ece459c8539227224e4a9c8f3936724ce4c9c9739467274e4f9ca1394e7294e569ca9396a72c4e579cab397e72cce5d9cc1396e7314e619cc9398e7334e689ccf39b7fffc7457b9f39aa732ce6b9cd339be7394e6c9cdd39c2739ce769ce339d673a4e7a9cef39e273cce7b9cfb39f273f4e809cff3a16740ce829d0f3a12741ce899d0d3a42748ce949d273a5a7494e979d2b3a6e74c4e999d353a7674f4ea29d3f3a8e75047487c3ed685653a3ad355646bc459ffff7c3cf88e39847499d113a86752ce9c9d493aa27534eab9d533ab27574ea79d5b3aaa757ceb09d633aca75aceb69d753ade760ceb39d813ae675a4ec29d893b0e762cec79d8d3b26767cecb9d953b22769cece9d993b467684ecd7c4bfffdf10472d9da53b5276d474b9db13b5676bced69dbb3b6676dcede9dc13b8a76fcee19db93b8e7724ee59dcf3b9a7784ee89dd33bc68804ef29deb440a779d103a2034416884d107a20d4422885510ca2094436887d10ba21d4442889cef48e94f889ac4ac9247166a448c908928e6bfffd6314ef68e8f3be677d5114a223444a88ad116a231446688d511ca22f4476890511ba245448e88f5121a24d449288fd125a26144a2893d131a26b44ca899d137a27144d289cd13aa26d44ee89ed13ea27944fe8a051429deeb2a63a67fff8e553bee77c5141a28f450e8a35144a28b45228a4d14ba29545328a6d14fa29d45428aa5152a2a3454e8aad157a2ad45628b05161a2cd458a8b1d165a2cf45928b45169a2db45ae8b95173a2d945aa8ad512aa2dd45c68b851799dfb1d35f13356258cc8d88d35916b10d7fffdf124efc9e093c0677f516f9e0145de8bc5175a2e945ea8be5176a2f745f68bfd17ea30546068c25187a30b462a8c1d188a301461a8c8d190a327464a8cc5194a32d46568cbd19fa33746668cd519ca33b467a8d151a0a347fffdf10ceff9e0b3c2278151a4a34b3c0e8d351a7a35746868d451aaa35946b68d4d1aea35f46c28d951b3a36346d28db51b7a36b46ea8e051b8a38947168e0d1c3a39547228e151c6a39347328e5d1c7a39b47428e751cfa3ab47468e951d9a3a73c1e3a7be286b44b2a91d81ab3236422d5f14ffff8ea11d4e3aa51d49e0d475a784cf0ba3af47728ec51daa3b7477e8f051dda3c9477a8f0d1e2a3c747aa8f2d1e7a3cd47c28f951e8a3e347e68f9d1f4a3ed47de8fdd1f5a3f147f28ff51faa3fb4802900d202a4074813fffbe279e151d6239947029e1b47fe7865205a413482e903d206a41d48229055212a419483e906d210a42d4852908d213a441485690bd218a435488a910d223a44948969145226a45548a6916d227a45748b29175231a45f48ce9185234a46548d6787474e7c54d68d656a3ae356a46d845b11b36acffffdf023e2c8eab48de91b47519e1f3c4691d5238a47748f291f523da473490e922d240a48548fe923d248a48d49069285244a4a3494a929d256a495495292bd255a4b1496692d525ba4c5497692e525ea4bf49869307fff236af8adab4be419e211b42931c7579e2549929335268a4cf49969355269a4d749b6936526ea4df49ca939d271a4eb49c293b527aa4f14a0293a5277a5074a12940d282a50b4a269455286a50f4a2e947528ca5114a36947d293a5214a6294acf138ea4f909ad22cac47526ab88da08b48dacd69a948c756a525fffe94d5294a52d4a6694dd29ea52f4a8a94ed29ca53f4a82950d2a4a5474a96953d2b2a54d4ad295452b1a5554ac2959d2b5a56d4ade95cd2b8a5754af295dd2bda57d4afe960d2c0a5854b0e963d2c4a58bfffdac652c6a5971c1a3acd2c8a5954b2696752cda5a14b3296a52cfa5a54b4e96ad2d7a5ad4b4696d52e0a5c34b6297152e5a5c74b9e97352e9a5c94baa975d2e8a5db4bb2977d2eea5e14bc697d52f2a5e74bd697a52f7a5f14bda97e52f99e2b1d69f1835a559568ebcd5791bb1176b0f3fffa36758c93c5278bd2fea5f74c0a97ed301a6014c12983d303a60d4c4a97fd30aa60b4c4e98ad308a6214c4698a5316a62f4c6298d5319a6394c6e98fd31da63d4c869905324a6454c96991d327a6514c9a994d32ba65a8ec56574f16fffeb0f6995532c9e3b4cba998532fa6674cc69995334a6714cd699d5336a66f4d029a0d342a6874d169a3d348a68d4d129a5534da6974d329a4d34fa69d4d429a8d354a6a74d569a95356a6af4d729ac535ba6b34d7a9aed35fa6c13c623adbe406ac8b19d1b49a6c22d821b3fffb5a77c871cb9f22c731a6b54d869b14eef9ddb4d929b3d366a6c74d969b55368a6e14dc69b9d372a6e94dda9bcd37aa6ef4dd69bc537ba6fb4dfa9be5380a7034dfe9c1d384a7054e169c35387a7134e229c5538ba71b4e33fffb5a87c893c69f18cf198da74e423ae538ea7234e3e9c9d392a7314e529cad397a7354e829d15396a7494e8e9d2d3a1a7534e9a9d3d3ada7514eb29d5d3b2a7554ec29d753afa7674ec69dbd3b9a7694ed69db53b8a7774ef29dd53bda77d4f0a78fc75d7c8ed6ad65823b4356246dc45bbe48ffff3c86790475f9e534efe9e053c4a7914f069e1d3c5a78d4f2a9e3d3d0a7a54f4e9ead3d1a7a94f5a9ec53daa7b34f5e9eed3dba7bd4f729f0d3dfa7c14f8a9f253e5a7c74f9e9f353e8a7d74fa69f553eca7db4fba9f7ffff9e46f926792d3f08e133cb29f8d3f3a7e54fd29fb53f7a8014fe29fad405a7f55006a045402a80d501ea02540ba8075026a06540aa81d5062a07d40da8235042a09d414a82d5056a095417a833506ea0d541ea8455072a0ed41fa8415086a124f228ebcf929ad4acaf476c6ad08dc08b88e11fffe7934f28a8473c92a135428a86150aaa13d433a86d50c6a195425a86950d6a1bd438a87350eaa20543ba87950faa1fd442a87b510ea20d445a889511ea27d448a88d5126a25d44aa8995136a28544ea8a55146a2ad4539e553cae3b0cf27a8a9fffea2b5457a8b55162a315464a8c15196a30d466a8cf518ea345469a8d551b6a35d46ca8dd51bea38d472a8e751d2a385477a8f351e2a3ad476a8f951eaa3dd47ea8ff51f6a405484a90b520aa435488a907522aa43d4919e5b1c29f02b50c581c8c38d07110e101d3cbe7977fff8e693cc2a40cf31a921524aa49d498a92d5252a4ad49ba933525ea4f549ca935527ea5054a1a93b528ea5154a4a94f5296a5354a9a95552aea5754aca95b52bea5454b3a96152caa58d4b4a97552d6a5b54b8a985fffe7994f339e6b1cdaa604f36a96f530ea60d4c5a98f531aa65d4c4a991532aa6654cda99f5326a6754d1a9a1534aa69d4d4a9af535aa6ad4daa9b15382a6dd4d9a9bb539aa6f54dca9bf5386a7254e7a9cb538ea7154e8a9e153aaa79d4f1a9ed3cd23b1be4b6b58b2c91d99ab2237222e5ac6a391fffed599f263e469e70f47e79bcf3aa9eb3cfaa7bd4f2a9f353d2a7c54fba9f953eaa7fd4fea9fb5402a815501aa0b5412a81d506aa0f5426a84550aaa175436a87d50eaa215446a895513aa195452a8bd522aa2b5497fffbe71471ed5b1f17b58b7ce13cee79fcf3d9e79545aa8c5521aa415492a8d5527aa51548ea94d52aaa59549aa95d52daa6354baa97d533aa6154caa9d5535aa6954eea9f5537aa7354daa9c553faa7b550aaa0553caa8d5506aa1d544aa8b551e79cc7647c9ad6a9658a3b9356c46e845d7fff8ee13d0e3b2d548aa955542aa95553aaa95546aac5556aaaf5556aad555baab3557aaae555faabb5582ab0d562aac9558eab2d566aacf55a6ab4556baad555baab6d56caadf55caab9d583aae95602ac2d581ab055636ac34771ffff1dce7a05588ab0f5612ac7558bab21562aac4d58cab1f564aacb5593ab23565eaca5598ab335656aced59aab375672acf559fab415686ad155a3ab4d5692ad455a5ab4f56c2ad8d5aaab6b56caada55b7ab6756e2aded5baab6d56faaddcf418ee4f9c9ad6acb447646adc8df08befffef9ce3bc4f429e8956e67a555bcab8356feae055c2ab875712ae2d5c7ab95571aae4d5ccab97573eae6d5c8aba3573aae855d2aba7576aaeb55d4abab575eaec55e0abc55786af255e6abcb578eaf6d5e7abd157aaaf4d5ec9e8f1ddffffbe4e9e8b3d46af5d5eeabdf57ceaf855f1abe557daafa55f5abef57eaafdd5f8abf357f6aecd5a9aaef5526a8cd4e9a9735226a2cd429a7f34f269ccd369a6734c2696cd2a9a4f3492690cd1e9a37346268acd129abf957feaff56009e8d1dd1f3ab58e59288e48d49119411293d27fffac657c5d1b5e7a84f528dab3d4eab85576aae355d6abd5601ac0755e2abcd602ac0b5812b04d607ac0d5822b08d60aac255842b09d615ac295862b0b5619ac35585eb10d61cac375882b0ed625ac3f588eb0f5622ac4ffffdf27cf5458d33d5a7adc6da8d553d56b125628ac4d58a6b15562eac5758c6b18562cac5b58beb1ad632ac6958ceb1b5637ac7158eab21d640ac73590ab20d644ac8f5926b235645ac955932b25d648aca15936b27d64eaca3594ab2a5656acb13d5e3be3e766b5cb2d91da9aba23802303fffacb36b253d62b2acf59acb53d72b29d657acb75966b2f565cacbb598eb305661acc5597eb355667acc9599ab32d668acd359c2b38d673ace559d2b3ad678acf559dab3bd679acf75a02b3fd683acf95a2eb3ed67ead035a1965affff6b613d6ab42d6879ec35a227aed682ad095a32b44d68aad1f5a36b495694ad2f5a4eb50d6a2ad475a82b52da00ad496806b5356a8b4055a9eb54da04b40b680ed035a07b4116826d055a0cb41b682ed075a10b427683ed0a5a15b4255aba7af47767ce8d6c965d23b7357046f045e7fffad593d7e7b156aa7ca91ce2b55c77aad5b685ab57da17ad636862d0eda1fb4336846d0d5a1bb439687ad115a20b443688ed135a27b44968a2d195a2ab46768c6d12da30b46d68ded1a5a38b46b68e6d1d5a3bb47968f6d1f3e518ef7fffeb584733ad693d82b594f63ad6d68feb59da41ad6b690ad205a43b48b691ad23da44b493692ad245a4db497693ad285a4fb4a56932d28da53b4a96956d2b5a57b4c3696ad2c5a60b4cf69a2d315a63b4cb699ad325a6ab4d369bab5ccf648ef2f9ddac7ac9347206a4c8c98893fffef9427b29ab9ad755adeb5c4f67ad7769aed38da72b4df69ced365a6db4e169d2d3b5a75b4f169ded3d5a7cb4f369eed3eda7eb50369fed405a85b5056a0ed425a86b5116a2ad43da90b5256a46d4a5a96b52b6a5ed4cda98fffe6aee7b33e55ad795afa7b4d6bdb5376a4ed4f56c1b53f6a72d4d5a9db5416a96d515aa3b5436a92d535aa7b5516aa6d555aacb5576ab6d575aafb5616acad58dab3b56b6ad2d5b5ac0b56f6b06d5d5ac3b5896b0ad5c5ac5b5916b2ed63d6c39ed71df5f3db5b159708ee0d5e11bd117bfffeb604f6a9ed15b0ad6356bfb5996b3ed64dacab5a16b36d675ad2b5a36b56d69dad6b5af6b52d6cdad8b5b76b6ad70dadcb5bb6b96d705adeb5c76b7ed735ae4b5cf6b8ad745af0b5d56bcad78daf3b5e96bd6d7b5af8b5f93db2b627fff9edb5b1ab69daf7b5fb6be6d7d5afeb5f76bfed80db00b6056c0ed84db04b60b6c1ed855b0db6196c22d835b0bb61f6c3ad88db16b6276c52d8bdb1ab6216c82d91db15b6256c9ad94db19b5d36ae6d44da59b4536c86d945b24ad8b3e023babe786b14b2591ca1a94232c225a3bfd6c79f033dbab6435afada95b43fffd6c9b6455b46d8c5b27b64b6caad95db2cb65b6cbed975b32b66d6cc6d9adb33b6616cd2d9bdb39b6716cf6d9d5b3bb6816cf2d9f5b41b6856d0eda45b44b67f6d1ada2db51b68f8c03fffc77e6b215b5eb6956d69f055b567c1d6cab6a76d4ada4d6d9b6956d52dab5b50b6ab6d62dad5b5bb6b36d72daf5b57b6bf6d76db05b61b6c56d8edb25b68b6cb6d9adb55b69b6db6db3181db67b6dd8c16db85b6bc6656dcedb8e302b6df5b727c2c7807cf2d6d165ca3ba357a4704460cf899ee1fffdf5147609f0f5b6a3b64f84adc15b62b6dd6e1adbb6dcadbad6deb6f36ddadba5b81b6ef6de2dbd5b84b7016e0edc15b85b70f6e1adc45b89b7156e36dc5db8cb7216e3edc8db8eb7256e5adca5b97b7276e62dcaffff7ca53e223b3cf869f155baa356cf8badbf5b96b71d6e2adc95b9adccdb9ab7376e76dcf5b9cb73f6e8add05ba1b7496e8edd2dba7b7516ea6dd35bb0b7636eaadd95bb3b7696ed6ddc5bb6b76f6eeeddcdbbab7796efade05bbfc6616f22b74cf8c8f06f9e9ad9acb747766b008e108c2fffef75d1de47379dd75b9eb744f8d9f1f5baeb77d6ecaddb5bc2de25bc1b77b6f0ede2dbc6b7856f1ede4dbcab7976f36de65bcfb7a36f4adea5bceb7a16f4edeadbd6b7b56f5edf0dbd8b7b36f8adf5dbe0b7c76fa6df2dbe6fffe8efa3c0cf917c673ec2b7bcf93ade75bcab7a56f1b7c95bbab7adbe7b7d16faadf75bedb7d96fdadf7dbf0b7e96fcadf8dbf3b7f36fe2dfadbfbb7ef7002dfedbfab7f96ffee01dbfeb803700ae025c06b80b7022e03dc09b8158c1ee0857029f1d1e09ee935b959788ef4d5f11bf117f1c2ffffc70d8e0f3e41f03d6f6ae0f7046b80d704b825704eb81dc15b82d7052e0bdc1bb8317072e0f5c20b833706ae0edc1fb8497086e135c22b84b708ee13dc28b85570b2e14dc2fb85b8c06e186333c6638cd319be335c6c1fffe3c24fb18ecd5c01f04d705ae0d19fae15d708ae1370c6e195c2eb86770dee1adc34b873710ee1c5c36b8757102e215c45b8917112e235c41b88f7126e255c51b89b712ee266361b8a18d8ae2ae364c7218d8ee29e336c609713b1b2dc54ae173ed63d23e7c6b6eb2fd1e01ac12386230d5ee3dd6ffff3e5636a570aae195c36b88570eae1f715ab8a5c4fb8bb714ae2bdc58b8b3716ee2d5c5cb8bd7182e31dc64b8c3718ae2fdc65b8cf719ae345c77b8d371cae385c6ab8e371d31c8e366c7278e531cb6367c7258f0165ec7a99f66f94eb88d713ffff5c5ab8ad712ae2f71cee3adc76b8f171eeb8c5c79b8fb71eae3f5c7cb8ff721ee405c84b911720ae41dc81b90b722ee435ca0b913722ae465c8ec78772371cbdc90c72b8f0b1cce369c6738c26e48e3c1b91f5c6e7da46d87bb6d3615eea2dd33ba43743eeffff44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a4894512823c1477e8e4d1b6a33c461e8b71157ffff449e887d0f7a1bf431e857d097a0ff419e827d037a03f401e7f7cfd79f7f3e9e7c7cf779ebf3d1e797cf179dff3b9e767ceb79d3f3a1e737ce579c7f389e707cdf79bbf371e6d7cd97dc93c789725ab8ecf718cfef5f5a3fab7f44fe65fc83f877f7cfb3ecbfffcfb6ae335c7eb8e5720b9257252e4adc9ab9457262e50dc99b94b725ee51dca4b94d72a2e53dca9b95772aae565caeb95f72c6e56dcb0b96572cee5bdcb4b96d72d71e2dcbdc78f8c1b1f863c6c7e98fc71fae3f27cfffffe7dc4fb9ae3d5c86b8d5722b97172eee5cdcbab98172fae60dcc3b97f72f2e615cc5b98d7312e645cc9b995731ee685cd1b9a77352e695cd5b9b1735ae6d5cdfb9b3736f1f9dcdcc7ed90831fce3cbc7378daf19de30bb9af908ae6ed7249f7f1e1df3f35b6597c8f08d5f91c411893edffffd7268f45737ab93d730ae637386e705ce4b9c5738ee735ce7b9d173a6e755ce5b9d773b2e76dceeb9ed73c6e795cefb9e773d2e7adcf0b9f173dee7cdcfaba0f8fdee806421ba05908f2126427c84b9143228e42bc853fffeb9947859f775cd2b9b5735ba077412e845d05ba03741ae85dd0cba13742ae86dd0eba1f7446e895d13ba217452e8b5d15ba2f746ae8c5d1dba33746ee8f5d1fba45914ae8e6453ba49915321363f8c7918e631b46338c611748322bdd21ae673ef23c43e2d6b70b3491e91ac223a4234bfffb4dc8db31b7236dcf6fae6f5cf2b9c4f73ae735ceab9edd23ba4b74a2e935d27ba5374cae955d31ba6974c2e9bdd38ba6d74cee9add39ba75750ae9ddd3cba7b7502e9f5d43ba917512ea0dd45ba8f74feea4dd4aba8d75323d347a06b273eea7df573bffff5cfa3c3573fae875a3aea5d740ba9d753eea85d4dbaa37552ea95d53baad755eeaadd58bab57566eb0dd60bac9758aeb2dd63bacd759eeb6dd68bad575a6eb65d6fbae175baeb8dd72baeb75daeb9e455bad75d067e146dd7bb2d3795ef22de33bc43783ef47898f155d1bfffcfbdae855d127e0cfc0ae8b5d2aba5dd77bae975e6ebd5d7dbaf175eeebf5d7fbaf97606ec05d84bb05760eec2dd86bb0f764aec55d89bb237642ec45d95bb29764eecbdd98bb35765aecddd99bb397676ecf47a18f47fffe7e1cfc5ae9d5d367c95752ae8f5d32ba45d9fbb477682ed0dda5bb4576a2ed35da7bb4976aaed4ddacbb5776baed7ddb1bb6d76caed9ddb4bb5b76c2edaddb7bb7376eaedc5dc0bb877712ee35dc1bb8b771eee45dcbc8b7770aba8cfc48f1afa01aca2c95472a6a548ca88956b6bfffe7e3574fbb995d52ee74fc7bb9f772aee4ddd0bba37736ee95dd3bba97756eeb5dd8bbb3775eeed5ddbbbc3777aeee5dddbbbf7792ef05de3bbc5779b22b5de5c963779f25864b2c96792d727164b7c9c192e72886c03fffed6ea7e4d750aec377a27e45de9bbe377c2ef95df4bbd577ceefb5df5bbef77e6efdddfcbbfb77eaeff5df8bbff7802f02de01bc05781af01de04bc11781ef04e36cc9c3938f25a5e0ac8b190a31fde3ccc739b00719e630cd801944af05d7499f951e95f40b5bf59768f40d6191d011a0d647fffc78b9f973c6ebb05765aec97836bb15e0ebc19783ebb3de11bc257842f0ade18bc277852f0b5e1abc337886f105e23bc2f788af12de24bc4d78a2f155e27c7f9922ef14e3c9c911921f2436485c909920f2416481c901fffe3d535959f9b3e5ebb35763aed15da6f15de2caed978c6f1a5e2dbc5d78bef19de38bc6f78c2f1b5e32bc6b78e6f1e5e3bbc7578faf1ee511bc7f7902f20de43bc85944f273e4b6bc8f9167217e3ffc79f8e7f1b7e33fc61fb0c3244de48aed53f323d3bdd86b78b3091e19ad123a22345f1a7fffaed73f867e7d772aedb3f82bb7d76ebc895d5af22de46bc957942f24de52bcad7946f2a5e53bcab795ef2c5e5bbcb3796af2e5e5fbcc3797af31de60bcbb7996f33de69bcd18ceb1cd63a0d805b0d761a6c32d863b0cffffbea09fc53f92babd771aee13e52bbad774aee7798af335e6abcc979b2f375e6dbcdf79aef38de73bce579d6f3a5e76bce179e6f3bde78bd0179eaf415e83bd037a176305e86bd0f7a13185633dbd15b18b6496c61d86db01b660e4e9bd115dda7e747a87c64d6f566823d335a0474c469ffff7d475ddebbcde89bd197a427f1de8bbd1b7a3ef495e8ebd277a52f4ade97bd237a5af4c5e99bd357a6ef4e5e9fbd3b7a7b2165ea1c8b9917f24664b8c9cb923f2d064bbc9c9939b28a6515d8cbb0176486c96d92bb2476027fff7d053f96bc0d778bd497a8af505ea3bd4d7a9ef585ea5bd517acef595ea9bd6b7ac6f5bdeb4bd777ae6f5b5eb8bd757af3186e39dc68198c319f636dc9d18f371feecc0c9d792f3246e45dc85bb253661ec97d8c7b0df603ecc2ca2d7af6bbe4fe68f56fa85adf2cd347a86b488ea08d48f59fffe7e8cfd29fcf5a6ab4cd698adf55a5ab4ad6f8ae475c96b48d690ae535deebc2d77aaf215df6bbfd792af235dfabc9d796af295e56bcbd79aaf335e6ebced79caf315e7abcfd7a0af4b5e8abd357a1af535eaebd557a49fd3fffebd1c76d9fd53fa2bd6d7a7af595ec6bd457aeaf615e0ebac5728adf35b2eb4dd66bac77582eaedd5abaaf7552ea8dd4eba977522ea2dd42ba7f74f2e9cdd36ba6774c2e96dd2aba4f7492e90dd1eba377462e8add12bd9e59692f5fd7af9fd71eb9f5335bb598a8f10d6211c5118af76bfffbddd7bb8f8d5f2cbe387caef8d9f2c3e5a7cb6f959f2e3e5d7cc0f97df2f3e617cc4fa11f433e887d0afa0df43be897d1cfa91f463e8f7d4afa9df543eab7d54fab1f573ea97d6cfabdf56beb07d64fac5f5a3eb37d6bfffdf5cbe8a7cc6f8ddf05bdde7b5cf5edea73d1e79dcf2f9e46bc5e785ceff9de73b9e76dcecf9d873ade755ce9f9d273a1e73dce6f9cc7395e725ce3f9c67389e70dce0f9c0737de6f5cddf9ba7371e6ddcdaf9b47365e6c5db1933195ec0af6541023d7beb86ba6b3511eb1ad423ac2359a87ffff6ba0f831f054eb89d76f83a75fd753ae573af6bacd755bd7d5caaf615ec1bd937b12f61dec5bd8f7b1af66decabd977b22f665ecebda17b3ef695ed8bda37b4ef6b63fec61d8e876336cc4d98fb3c3679ecf5d9e3b6c3fffbeb76b2cf9a5f1d350eaf893e627ba4eea9fd95f0abe0d7c0af877b56f6a5ee0bdb57b8af70dee3bdc97b9af72dee7bdd57ba6f75deecbdd17bbaf77deedbde17bcf6a9645abde98d136a8639ed9e9b31b649ec68d871b0236a8e631bde55f167f747ad7d74d74566aa3d535aa475446affff7c72d4f639ecfd0af8d3f4ebe4cfd6af8f7bc6f7dd7cbbdb37bdaf7c5ef5bdef7be6f7d5efdbdf97bfef7f64bfc9d97c0328c64edca81945f2a0e546ca87950b2a26547ca8b95276646cf6da4db3176926d23da45b48769035d48f6b410a7f6ffff7d813e5abe457cdaf955f3ef80df02be0d7c0ef825f12be0b7c1ef845f13be137c42f88e310c6858d071b563a2c795968f28d64bacb458feb2316d54c9d5b49f2456d53c855b3e3664ec99d8d3b0e7604ed28ca917c5ebe74ff18e72f8eda9dac3b467668ec89d883bfffef8f0d69bebd9e913d367a5be649e9f5beebad5780af695e0af8ddf14be2d7b5ef855f1abe2b7c62f8cdf1cbe3b7c7af8fdf20be457c86f91df24c6297c9b1e75f27c6258f4367cec98db0fb557692ed56dab3b60b6c0ed80fffefaecd4b3e657c7b3dcabe8cfa19fe73fbebe957ccafa15f52f92df28be557ca6f95df2ebe5b7cb2f97df30be817d0efa2df41be857d1efa25f46c62f8d1f1d26400db098f536d8e3a7daafb4b367becccd939b19f61e6c0cdb0b946efa457d3a0831ed1f6835d559ae8f5cd6b11d711aed705f5e7fff8f613e66bc257d6afb15fc67cd5f49be957d3afa5df4cbe9b7d42fa8df53be9f7d5afaa5f55bea57d62fabdf59beb77d6afaedf60beb98dd31b76371dab98dc31b96d29dab1b60f6c36d88db65b6cf6da6db5db70d74bfffbebf9fe13fcabed478cafef5f5efaf57f3be637d7efb2df61bec77d92fb55f62becf7dd6fb85f66bee57dcefba5f71beed7de2fbbe313c6878dcf1d1e3d1c803b6db2306db7db19b577696ecfcd99bb277636ec3dd81bb6e728edf7aafe5411a3d8bec26b84b3011e29ac6238c231a7ce7fff9f3d1cea7cfcf9b9f413f527d1cfa29fab3fd27facff79ff13fda7fccffa9f3b3fee815cffc9ffd3ff6813d026a0014092811d022a043408280fd01ea03b407280dd01aa033406280bd016a02b4052809d012a02340423d9d04ba0514113fffcfff9faf3e927bc4f4c9e393bb275e4e8a9cb938b26fe4dcc9b3935b269e4d0c99b932b263e4c4c98392fb25de4b8c96b92cb257e4acc953929b251e4a0c93b926b24be494c923923b245e488c90b920b36dee54abef35fd2814c73e7c7cd4f961f233e347c44f841f4e8f551cf23bfffce8b9d1b5e1abc3d789af117deefbf5f69beff7df6fbe5f81bf017e0afc2df84bf077e26fc3e377bf157e2320163d2c80f8c47202651cc8c395372a5e54fcaf595e72bc6577caed95d72ba6573cae595c72b82cd69f4b410df695f8ca0995fc2bfad7faaff17e1afc75f8bffff7e36fc7df90bf258d1afc8df94bf278c5afcadfa0bf438ddafd163d6c80798d323263a6cb43918f2a66519c9dd92f7247645ec85d90171e9e3a5c6eb8d1718aee10caf77e92bc54e8c8b18f2319c62a8c431862307c6068c8f1d40963dc7fffa0055fee81657f9af6b5ff2fcb5f97bf477e9afd2dfa7bf557ea2fd4dfabcaf995fb2bee54ecaff969731b65a6cc67969f2d4e637ccc398d767eee11ccc5999b7096e13db79b85370aee16dc2fb8677206e1cffff3e9e3c850488e794016bfb57fdaffd5ffefd6dfaebf597ec2fd9dfafbf697ec6fd96349c6338ea71bce465c7af90272606430c921947b31d6550c97d96a32c06e42dc3193c36dd6d89dab5b4ab67d6ccad935b1ab61d6c0adc839982fdbd820a08f1eddf69b5d659b08f60d6c11d811b140aabdb5800ffff1ecac015fb58f776086c11dfb9bf717eeafdddfb6bf797ef6fdfdfc0bf7d7f0afe0dfc4bfa37f4efea63d5c86590c70606435c86790d321bed8dd8d990db6c56de9dbd1b79f6f36de5dbc9b78f6f16de1dbc1fffe3e05045b0076092c1158278d596096fe85f32bf357f4afeadfd6bfb17f6efebdfd9bfb57f76fee5fdebfc17f7eff1634ac7558c6b203643ac7b58deb2616e45dc87b87b2336dbedb1db57b6976cfed99db27b6376c3ed81db7b331e5fe1b04d40b63e8bed46bbab3751ee9ad723ba2376800ffffa00760a68025006b05160baff35fe7bfc77f96ff4582abfc97faaff4dfebbfdb7fb2ff764c1c7b3800326364efc87393d3261e4c9c98994832d7e5aecb5596b32d5e63bcb6198e331ce63dcc7d99933366663ccd19997fffd04aa09b4142c15d82cb06380067bb5fefbfe161530016003c00f8013002e006c69180c318c600ec8118de304863a8c7b190e32346667cc81931f278e5b3cb07954f291e4f3c99b924f236e43dc8158f771d6e37dc69b8c776f6e66ac1856146803c7d07da2d76566ca3d935b2476446cffff7afc6b16c0358018cf56016ff8e00ac01180270066013b00980c7005e00dc0219037007e011c935926724c6497c92d925724a64f6c9259247262e63fccdd990f336e66fcd3599c3334e697cd2d9a5734a6693cd259a473481addffff804a3db5830b05b60bf00a3d7fc06780cac196039c06b80d301be091c0c78d2f18de3abc0c3902f1bde43bc9378f6f361e469ccd79907265e4f5cb6396072a8e51fc9e5933f24fe46bc87f903f1efe3afc6ff8d3f18fee46cd31830ec03d04f8f72faf9ae1acc3478e6b1c8e388c77c1f1c33fffd009a01760cec1ad834b0a58056ff96018c02f805b2e8e5d5c0c197432e965d3cba9975b2ec65d7cbb3976b2ee65ddcbc7977b2f0e5e0cbbfb91f70eee72cbb7b86b7266e48dc89b9cf724ee71dcf1b9c3750ee74ffff1ef6829d049b014f836c285837c083614f01b60c1c639806b01de3dcc6f9903321e634cc8cf8eb3235649cc99193df290e6c0cd3399c73236556cb0d96b773d6e4bdc37b7af6dded8bdab7b4af67deccbd937b1af61dec0bdd41979b0635856a1411f49f6ab5d759a28f44d6d11da11b5fffe82a2c6d46d76022828d836b0716036c05d839bf8760eac1e5fc6bf8f807300ce01dc0378c7b24ee01fc8d993e7237e4cac9f193ef2abe4facaa595576f76e75dcf3b9df6f56e76dc95ba9373e6ea5dd4fba8f7516ed1dd4c8f6966d5070ffff4286bd9d80cafb36162c1ed83eb0ab60ef01d6062c0cf80f30206065c1258d3b04a63dec18b8dfb1d7640ec999927b21f646ec9fb9553754ee7fdc9db87f6f7edbfdb1fb57f697ecffd99fb27f637ec3fd81fbb433616096b0b7416e3b4be666ad4b1a91b51a6a22d421abfffd85ab0bcfa46c20deaabf337da2ffbdf98bf8b7f26ff9dff4bff38086ffb6026c03d808301ee03ec07180ff021e066c08981a30216045c0c98257034e06ac12781af038e097c133826304e609bc189831f07860f1c1e58481f6b5857ffff81b6c2cd881c045827704d6121c1e98323052606cc093808effddfc8bf377daef9a5f0bbdb77aaef3dde4bbc3777aeedddd8bbab774aee7ddccbb93771aee1ddc0bb7b76eaedbddb4bb6376baed5dda8bb4b768af755669bc24765c6838c7917d20d65d64ba396352e465c44bffff6b80d719f61d0a2a011428ebdbd0a4af715ee6f99d83fbe757cd6f9cdf37be6d7ce2f9de4fccab393ff27f6558cab595732d965b4cb7796df2daee4fdd59b937756eeabdda5bb4f7546ed4ddadbc1776bef03de05bc077807fff6b88fa2dab5cf77a0e5610e7d55882a0a5620ecb86024c14383270246070c13d8553079e600cce79b13362e6cdcd3b9bc3363e720cfc19e034086ed5dd5db9ef7286e20dbe1b7036c86d60da61b4036686ca0d8e1b1036086f04cea18492c4250748fa6fb5daedacdb47b66b6c8ed88dbffff40bec445880c145832f0656122c19d84970a86676c13f9a73360e6a1cd939b2b36466f4cdeb9bc736366f2cde79be737ee6fbcded9bdf37f6e7edd5fbc1b76ceed8ddb9bc3379cef38de0fbc23784ef34de67bccb798ef30ffff5f568175887c14181bb051e126c2a5849f09460ccca45960b2dce5e2cce598073506642cd979c8738166a3cf619b333a8e840cf03a1c7408ef0dddb7bac373eee54dc49b7d36e26d94dac9b4d36826cd4d949b1d36226c14de6ba1070a8d8b1a0e71f51f6cb5d859b88f70d6e11dc11b9fffdf6d5809a0f11eeac07d810b01d980b0536074cb6d82972936603cc0d9813302e607cc11983f304e60ccc15983b308660ddd09984f309660bddc1bc2f7876edede15bceb79e6f3bde7dbcdb79eef65de6fbd8f7b16f61dec1fffe3e150757ccf6442bc5d7dbb10b829f067e12acb1194a32f46678cd3d96e3308e6cfcc919beb36966f8cea59c8b3d8e7e2cf659e0b3f0ef3fde23bb77758ee81dca3b8876f8edc1db23b587698ed01d9a3b287638ec41d823bd9b4096182b22542a23eabedd6bbeb37d1ef9adf23be237ffffd8429ef33dd6c2ec7d6b0c1618ac2fe072c05181cf023606fc0f381d7297e52eca5b94b3295e52aca539863293e616ca4b9493369e6cecd3f9b43380e6ffce079bf33dde7bace019ee33dbe7b6cf6b9ed33d9e8a0d085a1c3fffd7dc8f276453068d8b09fb361727bd5916c1eb83db095e211d26384b30c068a1d0e5a11340a67e4cf739e133aa6724ce099b533526674cc8998532f265bccb09956f2996502c99d928b2396442c8258f8b1d96382c6a58c8b74068d1c2ab622683dc7d77dbcd77966f23de35bc477846f7fffa06740c2c08c73bafbb604b05460f8c15582af07be0f9cac583f707de5bfcabd95772f665becb7596f735465e7cd4d979736c67bccd459b473e067bdcf7da1373e0e7c2d095a1274246847d08da11743a6843d1a1a70746950768f7d80a68537fffb10d618706a57dfc25f860707f6157c361a4cb0c368d3d147a1cf425e813cfc79f133c1e753ce479c1b36b66a9ccf3992730ce5e9cb8196272afe530ca0193432506470c88190431f063b0c7018d431906f64d3818842c89d0318e7ef8fda9fac3f467e68fc89f883f6bb56237fffd88ab117372ac47588cc15382b703c60acc19b934b05865c2cbd597bb2f5e5edcc97992b384e708cc8f9cdb322e734ce679ccb398e730ce5f9cbb396e72cce579cab394e728ce4f9c9b392e8a4d2c7a28b4986960ffff5f826e6d911c1a162c9a6ed864b2e784a70c2e9c2c2a7860f499e1b2d1a9a2a743ce84cd0339fa73e1e789ceb39cd7382e6d5cd4b99d7326e615cbe397072c2e561ca639407268e4a1c8e39107208e3e1c7638e071a8e321decfa587120d890a0ef1f65f6e35dc59c28f84d7091e111c3fffd635b56da01b5d6ebf0d7deafd15f9ebf357e4b0295f8ebf15813b02f6056c0c5845b0c76102c225867b08d611ec32d866b16d61b2c3458b7b16962d6c47d8b3b1d963aec5d58e9b1d1639ec7358e5b1c9638ec7158e1b1c1fffdae3d97658d9645e82758b9b12361a6c255816afcb5eeabc6575cae595bf2b66569cacd958f2b0655dcab5955f2aa6551ca9d952f2a46545ca8594ff29e6539ca6d94cf298652dca55949f2926521ca3d946f28c6515ca259bb6b46ce1b1b1d5429e3ec3ed86bc6b38d1f19ae323c6238ffffc7dda0af4166c4958edc1a563bb39ce0d3c15d9d633aae75aceb79d5b3abe75dcebd9d733b0675fcec99da33b0e766cecbbad33b1e762ddbfbb87787ef68ded3bc437b56f6bdedbbdb37b8f026deddc093811f022e043c083fffc7bfa0f94156c77d86ab2e984030d9e58ac25b993333d661acdb59aab3856738cf7fa13b3f46769d0f1a2a346c6938d031a7133c46f70de81bc577726eb5dd0bb957712edf5db8bb6576b2ed35da0bb357652ec75d88bb057812e964c4276466852c7da7db6d78167023e035c047804707fff7d8962e2c7ad8f08ec5835706b60d8c1af836f06ce0dacbdf98872b0661fcc3d987730e661bce759e673cc6617cf2d9e573ca6793cf259e473c8678fcf1d9e373c6678bcf15a4274846787cf0d9e174826903d205a4074803edfffff83723edd8bcb129837707d5915c26184bb4e1e0fcd2cda4d309a68d6d14da1db4286816cfcd9f1b3cbe767ce6f9c1f36be6a7ccef993f311e5f2cb87961f2b1e533ca07934f251e473c887904f1f1e3b3c7078d4f191ef6fd20d8566c79d0ac8f88fb21ae42cc647906b208e408c8a0fb61aec0cd972b235ffff06f5979c15f84df098e135cb27964b2c8e590cb1f963b2c6e58ccb179e6b3e2e7c8cf8f9fdb3fae7f4cfe79fcb3f8e7f0cfdf9fbb3f6e7eccfd79fab49ce968cfcfa4db3f2e9c6d391a58b4e4ea50b03562f7fffd918c2b563ca7ed61b4b0df82c70c269c5c429a59749ae905d1aba29743ae84fd02b9fe33e4e79eced59cfb38766decd5d99fb3276620cbe997132ca6564ca69941326a64a4c8e9911320a63e4c7698e131aa6324ddcba94f1205977a0fd1e55f46b59859308e5cd4c1198113165e3fffd97dc2ad861f0c4e76ec3159f3b10ce212cffda05f40d67f7cff3a06f40e681ed03ba07f410e820d049a0974136f75dee9a08f4116fa1df41be7f7cf6f9ddf39be6f7cd6f99df31be5f7cb6f95df29be4f7c96f91df2163dac8dffffc26d862f0db6103c487856f328667ccd599b6738667face799e733b667ccd0a5a1eb41468dad2d3a4eb813e8aad395a42b7b96f42de25bb8b7596e82dca5b88b6f96dc2db25b58b6996d02d9a5b28b6396c42d825be8b52a6216b2eb41ea3cc3e926b38b2711cc1a9c233822727d35893b12ad2b3fffd896c04b625f09cd899c1bf84cb099e13bc31f8623329618cc31b84f339ee653cca99cef3a0673fde8bbc533a0ef41df4bc0037ffeffedffbbff37fdeffadff3bfe37fbeff6dfebbfd37f9eff2dfe3bfc3fffd8f8a0ff65eac38e027b176d2aec4c6138c0a1838b059e076c1ff857b0c761b9d0a3885743de8abd217a5af46df02ad4a5a72f7d36f76de89bc5b7736eb6dd0db95b7136df6db8db65b6b36d36da0db35b6536c76d88db05b800e93bc485647a85547dc7dc4d78967123e235c447884717fff59891ef2856bec5b17f42a6c25d0abb09362faffadfcac08f80ab2f9e5f0c0958137025e622cc49994736de6dcde8dbf577d266dddfa5bf477e86fcfdf9dbf377e66fcbdf95bf277e46fc7df8dbf177e26fc3df85bf077e07fff5982fb0682d5034a0f362723e0d8c5b1f3648b0266077c2b984070c86877c42fa1730dbe8d7d14fa41f4b3e937e051c00b4e3efa3dee7bd0f789eee3dd67ba0f729ee23dbe7b70f6c9ed63da67b40f669eca3d8e7b10f609efd3d4ab8912cbe50af8fbefb99af0ace647cc6b988f308e6ffff416282b57bcaf775faabf4d7ebafd961b6c0dd874b0dd61cec4d5870b137627ec4ed8c1b18163c6c7d58c4b1e963fac7bd91cb1fb63f2c8fd950b29f653aca6d94cb297652aca4d948b28f651aca2d944b287650aca0d940a10142bacbf7fffb23b63eec61d8a0b0ed6132c0ed7edaf7b5e36baed72dadfb5b36b4ed66dac7b5836aeed5adaafb5536a8ed4eda97b5236a2ed42da7fb4f369ced36da67b4c3696ed2ada4fb493690ed1eda37b46368aed12de05ba9471235953a0bf1da1f34356858d08da0d34116810d1fffe841e191c439886b122e827c48fa15742b624ecf95a0b336fe853d0fba1fb42ce87fd0f9a217441e880d103a2137eb7005e007c0a7803702be05dc47f88f711de239c46f88d7119e231c45f88b7115e229c44f8897111e221fffe858613ac20588770dae15dc3279ab733ee70dcedba20b3cee7fdcdc59f37416e8dcd0a9a4f3456690cd2d9a733817f004dfa9be9f7bbef47de2fbb9f75bee87dcafb89f6fbedc7db2fb59f69bed07d9afb29f63bec47d82fc48352b6249b2a342063ef3ee06bcab3951f29ae523ca2395af37fffb0e561d6c3bd878b0f362a2c53d8a6b14b6292c51d8a2b143631ac63d89eb18563fec6458cbb2036326c805902b2076492c905952b243648ecbfd928b2ad6552caad97bb3b36602cebd982b3ab6752ce9d9d2b3a36743fffb5c5b307655ec93d904b19562a6c3ed848b03d5fbabdf578eaebd5cbab7f56cead3d59bab1f560eabbd56baabf554eaa3d53baa5f548ea8bd50ba9ff53cea73d4dba99f530ea5bd4aba93f524ea43d47ba8df518ea2bd44bb8166a57c499675a85a47e07dc8d79167223e435c847904723ec68f87fffe7d44fa9c27b886ec3de21ec43f88633426683cd059a07340667fd055a1773fe667bd0afa21b444e8b7d10fa16345a68b3d165a2c745868afd15da2b74ce699bd335a6674cc6997d32da6574ca6993d325a6474c847e2ffff4211f35e13fa0bb63370ac6a58c32589234e6e1b8d2dba4f7486e8ddd16ba22f42de82bcff79f2f3cde76bce859c2f37266abcd0d995b31365f6cb8d965b2b36536ca0d935b2536476c88d905b1f363b6c70d8d5b1937121d33b8886cc0d0b28f90fb29ae52cc7478c6b288e508ca8e1ffffec83478fbf97814702ce058c057815b02ae054c0a7814b070e0e0c09f813b071e0e5c0b7815f084e108c1c9841b082e104c27d86530a061f0c32b87bb0f6e1ecc3d787ab0f4e1e8c3cf879b0f2e1e4c3c7878b0f0e1e0b3b11f1bfffe24bc4411c3b0dde197c2bf8507085e0eac16581ef02d602ebffd7f3afcf5f6ebe7d7c3af6f5eaebcfd793af0f5deebb7d763aeaf5d2eb9fd733ae4f5c6eb87d703adef5baeb6fd6d3ad8f5aeeb57d6a3ad2f5a2ee065a96b0f7d984a1051e49f4a359a59348e68d4d119a1135402bfffc797a0c0fa4ec0e505eb1a36422c83dff8c0f5820f040607cce879dbf03f607dce899dc33b96746cee3c0df818f035e069c0cf87970f1e061c3bf87770ede1d9c3af87570e9e1d1c39f87370e5e1c9c38f87170e1e1c1fffec663e95a0b940da80659588f298212cc3d92ac20f858b0de6196c445a4ff414e8dfc3e5c493487e96fd33fa73f81d7007dfafbeab7bd6f4ade35bbab75d6e8adcb5b8ab6fd6dcadb35b5ab69d6d0ad9b5b2ab63d6c4ad835c3c352de24db3b742163f0bee16bceb39d1f39ae723ce239e3f1e88ab24b3f73fffd988d05d662742d688cc1d1a2e345b68b9d175a2f74876910d225a44748befdad229a44f833f066e0cbc193831f00ae0c3c18382ff05ee0bbc17382df05ae0b3c16382bf056e0abc153829f052e0a3c143fffd0b1b19d1daac95d98ac37d9c4b35966e6cf45a00b41967d2d0c5a2ef49f6a59d125a45789170f6d1bda5bb4e77036e017bf6f7d5ef7bde97bc6f775eebbdd17b96f715edfbdb97b66f6b5ed3bda17b36f655ec7bd897b06f831699ec44967727ec47e87dc6d7a167423e835d047a04747fff7d2d1b7a7eed87cb1a582d70b1e1609fb7850f05a6164c2c383a7357e6b0c2cf9acf358f123e1f59ad335b70f7e24dc3cf87a7153e2a5c5478a8714fe29dc5378a6714be295c5278a47147e28dc5178a27143e285c5078a07fffa0c4fa5ecacd086c16d1e5b0cc5985c285839b111e165c37b842b0f8e91bd4b9a38b4b97127e1eba74b4a17069e073c0277ecefa9def3bd2778ceee9dd73ba2772cee29dbf3b7276cced69da73b42766ceca9d8f3b12760cf154d345893ecf050b38fc8fba5af4ace947d26ba48f488e9ffffa2fb0dd61bfc381870b45e61c1d111a45b446e91ad231a30b4d0691cd343a6974d1e9a4e077c26b84ce91de12fc25b84af094e127c24b848f090e11fc23b846f08ce117c22b844f088e10fc21b842f084e107c20b840f080ffff86670f9e251c44f9c430b366e0cf41a0c340068c0d0c19f43448691ed1c7a50f4b9f155e24bc3e74e9e9a6e0d5c0f38066fdcdf59bdf37a66f1cddd9baf37466e5cdc59b7f36e66d9cdad9b4f36866cdcd959b1f36266c1ce139a97b0e1d9dea1751f99f73b5ea59d48fa8d7511ea11d51f9ec2750b6ffff62ae81bd8cfb1a77feac6a60b8c0bd82df05ce0bbcdc3a17f3ba6773e0d7c32f86570c9ceedc31f86370c5e189c30f86170c1e181c2ff85f70bde179c2ef85d70b9e171c2df85b70b5e169c2cf85970b1e161fffe819479ab2bb421ecc5e081b1558432c685929c2d187d70e2e8e1c44ba50752ee96ae2afc4a387c69d1e131c1a381c7008dfb1bea37bc6f48de31bba375c6e88dcb1b8a36fc6dc8db31b5a369c6d08d9b1b2a363c6c48d831c3234d4624ab3b542e63f2bee56bd8b3b11f61aec23d823b3fffe920a16f4222c82d926d233a69f4d4e9acd355a7434eae9d8d3ada7674ea69d7d3b5c33387df0fce257c4ab8ae7158e60bcc13981f302e603c56797ff2fee5fbcbf397df2fae5f3cbe397bf2f6e5ebcbd3979f2f2e5e3cbc281affffa119656acefe714cf49a19344a6834d009a3134d6e7d4d1c9a4934a26a5fd2e3c57b894f0fee19dc26f836703ee01dbf7b7d76f7ede9dbc7b7776ebedd1db97b7176dfedb9db67b6b76d3eda1db37b6576c7ed89db07b983e9dbc4a164b285dc7c57d8ed73566423cd359a4734466ffff46d8f9aa81c5039b2156136c8760bac1d785170a46146cdc7852f3e7e7d1e13d9f5b8c6715be315c6278c47187e30dc6178c27183e305c6078c0717fe2fdc5f78be717be2f5c5e78bc7177e2edc5d78ba7173e2e5c5c78b87fffb212fa711b34f7cb25d81fe7d6610fb31bcc270b4e1f9c393a3a31296922d291a5d38ad712ce1fbc33784ef06de07bc0377eeefaddefbbd3778eeeeddd7bba3772eee2ddbfbb7376ceed6dda7bb43766eecadd8fbb13760ef18bd4c588a6ceed08b8fd2fbadaf5aceb47d66bac8f588ebffff6356844d08db1b564b6c97e0e7c3e987db0fbe1f8ce279c470fde70fce2dc1bb8c6f12de31dc6eb8dcf1b8e36fc55b8daf1b4e367c6cb8d8f1b0e35fc6bb8d6f1ace357c6ab8d4f1a8e34fc69b8d2f1a4e347c68b8d0f1a0a07542d7fffd95eb261678b04158aec21b85ab985622bc3898953472e945d2eba7738c8715de261c40386870a0e0e1c1038086fe0df61be037a86f20dde1bb037486e60dc61b8036e86da0dae1b5036886ce0d961b2036286c20e36da9970fed986a11d1e6df4c359b59368e6cd4d919b1137403ffffbe6da0c984430d0e19bb217851f3d36088d3099e8f4c167a1d3019e7f42f697dd2f9a5ef4bd6979d2f1a5df4bb6a05d409a80f5016a01d2e1a7ff4ff69fdd3f9a7ef4fd69f9d3f1a7df4fb69f5d3e9a7cf4f969f1d3e1ffff0b5d08a7cd9889a831d8d6c33ba98f0fe6253d3bba6bb4bf6947d243a39f460e88ed0c3a0c7400e7d8cf519de33a46718cdd19ae33446658cc5197e32e46598cad194e328464d8c95191e32246418c7d18ee31c46358c651cc23503e1c6b3c742e23f53eea6bdcb3b91f71aee23dc23ba8337fff8fd740eec98d932c10b823b044e086c10f822f3e9e808cfffc6ef40371eee37bc7b38f5f1eae3d3c7a38f3f1e6e3cbc7938f1f1e2e3c3c7838eff1dee3bbc7738edf1dae3b3c7638ebf1d6e3abc7538e9f1d2e3a3c743fffd0678f39663281e6111b26b86730b66149e617872f116e8ebd297a993505f1bce325c58b8977102e1a5c28b8397042e025bf8b7d96f82dea5bc8b7796ec2dd25b98b7196e02dba5b68b6b96d42da25b38b6596c82d8a5b08b8f869abc4ab679285ec7ec7dd0d7b5676a3ed35da47b4476ffffd123656e830e8e0b2b9a3a747368f2d1d5a3c347a68ece381a3bb8f968ede37dc7b790e721be435c86790c7217e42dc85790a7213e425c847908720fe41dc837906720be415c8279047207e40dc8179027203e405c80790050bed05f663ffffd9e6d0c7a23f48fe946d2ffcc1b4ef69afd40da2ff53371efe37fc63f8aff12fe1ffc33f84ff06fe07fc03f7efefafdeffbd3f78feeefdd7fba3f72fee2fdbffb73f6cfed6fda7fb43f66fecafd8ffb13f60ff21dd1df895acb0d0658ed6f9b9ab72c6e46dc69b88b7086effff61fac86d8d9b26761eac9b5937b2c1658ecb2d964b31d657ece0d962b32366facded9bcb37766eacdcd9b8b36f66dacdad9b4b36766cacd8d9b0b35f66bacd6d9acb35766aacd4d9a8b34f669acd2d9a4b347668acd0d9a0b3cbfffecc85966b2696432c6dd8afb0ff613ec0fd7efaf7f5e3ebafd72fadff5b3eb4fd66fac7f583eaefd5afaaff553ea8fd4efa97f523ea2fd42fa7ff4f3e9cfd36fa67f4c3e96fd2afa4ff493e90fd1efa37f463e8afd12fe43da99f12dd9bfa1791f1df64b5c959928f24d6491c91192fbb3fffd967a0d1635f0b7619ac38f87230e6e1ccd007a3238996866e441c87f93f727de4f9c9ef93d7279e4f1c9df93b7275e4e9c9cf9397271e4e1c9bf937726de4d9c9af9357269e4d1c99f9337265e4c9c98f9317261e4c1fffdf66d090b32782fb08758d8c34185c30e5730cc455a987504e949e443c7c78e0f191e2c1c4c7880f0d1e143c1c7820f011dfc3bec77c0ef51de43bbc7760ee91dcc3b8c7700edd1db43b5c76a0ed11d9c3b2c7640ec51d843c9ff478e257b3c342fe3f6beed6be0b3c11f81af023e023c3fffe11eb3288e73089611ac233846308be116c22b8453089e144c29d85bf0b8e16dc2e785cb145e1a2c4b385e71146286c50b8a13141e282c503867f13fe27ec4fb89f313de27ac4f389e313be276c4eb89d3139e272c4e389c2cf3a3caffff897711761fec39d867b0bae14ac23983b305e608ac0b980b2ffe5fccbf397db2f9e5f0cbdb97ab2f3e5e4cbc3977b2ede5d8cbab974b2e7e5cccb93971b2e1e5c0cb7b96eb2dbe5b4cb6396bb2d5e5a8cb4b968b38e16a68c50f664a847c7997d32d66564ca3993532466444cffff8fdd424eccae1a4c4598a2341c6289d06d868f4aa6833d2a5a5474a8694fd29da5374a66a3bd295a8e751c6a37d46da8d751a6a33d465a8c74a06a2fd45da8b75166a2bd455a8a75146a27d44da8975126a23d445a8875107fffc2f542463b7622fc3f563770e86a69c4b5a82b4f069b2d303a54f491e8f3d187a24f432e835d00b9f573d2e775ce8b9c57372e6b5cd0b9957312e5f5cb8b96572b2e535ca0b9357252e475c88b90571f2e3b5c70b8d57192f30fd4758a32cf4d0c08fe0fbb9afa2cf447e86bd08fa08f4ffff85eece16174c3ab873f0ffe1d2c2ed875b10061d4c3a7881b100e230c40588c7146e235c5778aeb15ce232c56f8adb15ae2b4c5678acb158e280c55f8abb156e2acc5578aab154e2a8c54f8a9b152e2a4c5478a8b150e2a0b3d5ffff145625cc46988130e8e1a5c2f1853708ee0edc17b823302ee02dbffb7f36fcedf6dbe7b7c36f6edeadbcfb7936f0eddedbb7b7636eaedd2db9fb7336e4edc6db87b7036deedbadb6fb6d36d8edaedb57b6a36d2eda2de623a9ab15e59c3a1831f31f6635cc59948f30d6611cc1199ffff4efbef4b271a8375006a11d41da8335046a0fd429a84f91173d1e61dcf3f989730de799cf2f9e573c9e791cf1f9e373c5e789cf0f9e173c1e601ceff9df73bde779ceef9dd73b9e771cedf9db73b5e769cecf9d973b1e761ffff4633e9bd12d64e747b6926d2ada6cf4c1f310d3c3a8439416a3de449c7d38e27194e2c3c4d388270d4e149c1d38227014dfc9bed37c26f54de49bbd37626e94dcc9b8d37026dd4db49b5d36a26d14d9c9b2d36426c54d849cf37535e2bdb3d7430a3f8bef16be2b3c51f89af123e223c7fffe17ec11b85f308de20ac35586a30bbe1a6c3af880f102e207c4738a3b147e293c5238bb3175e2eac5d38ae3173e2e6c5cb8b93171e2e2c5c38ac316fe2dec5bb8b7316de2dac5b38b6316be2d6c5ab8b53169e2d2c5a38b43fffe2bec5258963119e209c3b1869f0bee14fc23f83bf05fe08fc0bf80befffdfcfbf3f7dbef9fdf0fbdbf7abef3fde4fbc3f77beedfdd8fbabf74bee7fdccfb93f71bee1fdc0fb7bf6ebedbfdb4fb63f6bbed5fda8fb4bf68bf9406a12c5d167a281fc7ef7dded7bd677a3ef35de47bc477ffffa0dafbc2cb4506ab2d9897b105e895c2ff897f92a6898e4a5c947928724fe49dc937926724be495c9279247247e48dc9179227243e485c907920723fe47dc8f791e723be475c8e791c7237e46dc8d791a7233e465c8c79187fffb388fa6a7bfd996c411cf027d7e264c581cc5b14b6a60e503a79391371f6e38dc65b8b27136e20dc35b8537076e08dc05b7f36fb6df0dbd5b7936ef6dd8dba5b7336e36dc0db75b6d36d76da8db45b6736cb6d90db15b6137256d4618b82cf650968fe4fbc9af92cf247e46bc88f908f2c35f1aba7bed8acffff62b70a660eed1ebca130d4f2e4d1f1cb8b970f2e0e5bfcb7b96ef2dce5b7cb6b96cf2d8e5afcb5b96af2d4e5a7cb4b968f2d0e59fcb3b966f2cce597cb2b964f2c8e58fcb1b962f2c4e587cb0b960f2c0ffff671a8496261b27788eb9e746abd47d8b07989e294d4ddca0f929f223e3e7c70f8c9f163e267c40f869f0a3e0e7c10f809efe3df67be0f7a9ef23dde7bb0f749ee63dc67b80f6e9eda3dae7b50f689ece3d967b20f629ec23e5c7a6c317759ee9ef71fd9f7b35f659ec8fd8d7b11f611ed67c74db69e3ffffa6c75366a71d4dba9c38b36a6fe50dcacf95972b1e561cabf95772ade559caaf95572a9e551ca9f95372a5e549ca8f95172a1e541ca7f94f729de539ca6f94d7299e531ca5f94b7295e529ca4f9497291e521ffff4345997d251a6234ac73d2d369a85b4f37314e5cba907942f255e44bc7d78e2f195e2cbc4d7882f0d5e14bc1d7822f015dfcbbed77c2ef55de4bbbd7762ee95dccbb8d7702edd5db4bb5d76a2ed15d9cbb2d7642ec55d84bcad353962f1b3e5431a3fbbef76beeb3dd1fb9af723ee23dffffd8dec3bb63730ede1dac3b3a6e30ee6986d18ba9db4f16aa2d543aa8354fea9ed53baa7354dea9ad533aa6354bea96d52baa53549ea92d523aa43547ea8ed51baa33545ea8ad513aa23543ea86d50baa13541ea82d503aa02cf7e2bfc5df65a711be20cffff899b53aea3cd42ba7974dae985d2aba49747be8c7d12fa19f41be807cfaf9e9f3bbe747ce2f9b9f35be687ccaf989f2fbe5c7cb2f959f29be507c9af929f23be447c82f8f9f1dbe387c6af8c9f9eaeaa3c3bd637e7efc6df7bbed37d5efa2df33be437c3efffffb2796717107d96b8f93883b50c6957d48da9175226a43d485ac075206a3fd5fdabf757e6afbd5f5abe757c6af7d5edabd757a6af3d5e5abc75786aefd5ddabb75766aebd5d5aba75746ae7d5cdab975726ae3d5c5ab875707fff8f958a42cb6d9c0b21f8983554ea73d493a8674f469b9d313a567494e8f9d193a267434e839d0139f673d4e779ce939c67374e6b9cd139967314e5f9cb9396672b4e539ca139367254e479c89390671f4e3b9c7138d67194f3d0d6018bc2cf850c38fe8fbe1afc2cf847f06be08fc08f8c46d64fbfffacccb39388e311e623bd30fcad7a02f3d3e7a9d00ba00f400e7ffcffb9fef3fce7f7cfeb9fcf3f8e7efcfdb9faf3f4e7e7cfcb9f8f3f0e7dfcfbb9f6f3ece7d7cfab9f4f3e8e7cfcf9b9f2f3e4e7c7cf8b9f0f3e0fffeb336ccc6262b27b88379eb6295d5ff8b0b98af2e6e571ca2392c7228e3f1c7238cc7168e271c42386c70a8e0f1c12380c6fe8df71be237ac6f28ddf1bb2374c6e68dc71b8236ec6da8daf1b52368c6ce8d971b22362c6c28e809a7a7176d9eda07b1fd5f7ab5f559ea8fd4d7a91f511ebfffe834e263c4d18997133ea78d491a79f5526aa5d4e9aaa35696ad1d5a1ab3f5676acdd599ab2f5656ac9d591ab1f5636ac5d589ab0f5616ac1d581aaff55f6abdd579aaef55d6ab9d571aadf55b6ab5d569aacf5596ab1d561431316262f2ffff88ff58261dfd559a9f35266a1cd3d9a6f34c6695cd259a3f3466689cd0d9a0f340667dccf599df33a6671ccdd99af3346665ccc5997f32e6659ccad994f328664dcc95991f3226641cc7d98ef31c6635cc659cf6356a6269b2df41b23b7be6f6adeb1bd1b79a6f22de21bffffd96eb333427311ee26ac4d9cba350bf318e6ebcdd39b9f372e6e3cdc39b7f36ee6dbcdb39b5f36ae6d3cda39b3f366e6cbcd939b1f362e6c3cd839aff35ee6bbcd739adf35ae6b3cd639abf356e6abcd539a9f352e6a3cd43fffd9c7a133666b161f403e7b38a63569e26be633cba795cf289e4b3c8a78fcf1c9e333c5a789cf109e1b3c2a783cf049e033bfa77dcef89deb3bca777ceec9dd33b9a771cee09dbb3b6a76bced49da33b3a765cec89d8b3b0a79bb6b03c5e767ce862c7f37de6d7cd679a3f335e647cc479d095ffff86b6ccde297c533cd279a46927e56dcd179a27343e685cd079a0733fe67dccf799e733be675cce799c7337e66dccd799a7333e665ccc7998732fe65dccb7996732be655cca79947327e64dcc979927323e645cc8799059f6a18fffff1636aa6e80fcf5f0d77377c5edcc5f973f2b7e50fc95f913f1f7e38fc65f8b3f137e20fc35f853f077e08fc05f7f3efb7df0fbd5f793eef7dd8fba5f733ee37dc0fb75f6d3ed77da8fb45f673ecb7d90fb15f613f347d6058a6accf50948f3cfa79acf2c9e473c6a788cf089ec537425ffffd99cc539a6dfa1cf408e86fd01ba1af434e867d0cba18f430e85fd0bba16f42ce857d0aba14f428e84fd09ba12f424e847d08ba10f420e83fd07ba0ef41ce837d06ba0cf418e82fd05ba0af414e827d04ba08f4109f5767d3fffe2c9d4f3d0279eee2f4e6f1cd3798ef2ede57bca3792ef22de3fbc7378cef16de27bc43786ef0ade0fbc13780eefeddf7bbe377aeef2dddfbbb3774eee6ddc7bb8376eeedaddafbb53768eecedd97bb23762eec2de87bac2714ed99da1311e75f4eb59d593a8e74d4e919d113bffff11f47f8d5b9426ec9d6ad9d5b1ab5f56b6ad5d669accf5996b31d661acbf5976b2dd659acaf5956b29d651ac9f5936b25d649ac8f5916b21d641ac7f58f6b1dd639ac6f58d6b19d631ac5f58b6b15d629ac4f5896b11d621fffe3e6e2c5a19b64ff582eaddd55ba9f7526ea1dd3dba6f74c6e95dd25ba3f7466e89dd0dba0f7406e7ddcf5b9df73a6e71dcddb9af7346e65dcc5b97f72e6e59dcadb94f7286e4ddc95b91f7226e41dc7db8ef71c6e35dc65bd0db59ae2f5b3eb42763ffbeff6bfeb3fd1ff9aff23fe23fecfbe29ed61bac32cfc7fffd733ac23523eb06d72bae535c9eb92d723ae435c7eb8ed71bae335c5eb8ad713ae235c3eb86d70bae135c1eb82d703ae035bfeb7ed6fbadf35bdeb7ad6f3ade35bbeb76d6ebadd35b9eb72d6e3adc3fffd9c8c58f65ab59b6b0ad5b5aaab53d6a4ad435a7ab4dd698ad2b5a4ab47d68cad135a1ab41d680acfb59eab3bd674ace359bab35d668accb598ab2fd65cacb3595ab29d650ac9b592ab23d644ac8358fab1dd638ac6b58cab9a36b96c5ef67ea84d47fa7df4d7e967d23fa35f447e847d7fffd73bcde759e6b38d675d267a1c740de92dd257a4a7493e925d247a48748fe91dd237a46748be915d227a447487e90dd217a427483e905d207a40747fe8fdd1f7a3e747be8f5d1e7a3c7477e8edd1d7a3a7473e8e5d1c7a386a77d60fffff59bf43ae815cf6b553f37ae695cc6b97572bae515c96b91571fae395c66b8b5713ae215c36b855707ae095c06b7f56fbadf15bd6b7956efadd95ba6b7356e3adc15b76b6d56d7ada95b46b6756cbad915b16b6157497d72f8a7eccfd09f8f3efa7dacfac9f473e6a7c8cf889fc4df67379beffffc357ceab9d4f3a8e74fce9b9d2f3a4e747ce8b9d0f3a0e73fce7b9cef39ce737ce6b9ccf398e72fce5b9caf394e727ce4b9c8f390e71fce3b9c6f38ce717ce2b9c4f388e70fce1b9c2f384e707ce0b9c0f380ffff672ba4d62cae877d02f9ede1ace6f7cd2f98df2ebe577ca2f92df22be3f7c72f8cdf16be277c42f86df0abe0f7c12f80defebdf77be2f7adef2bddf7bb2f74dee6bdc77b82f6ededabdaf7b52f68decebd977b22f62dec2be757ae6b17d59fba1951fedf7db5fb59f68fecd7d91fb11f78be3fffeb3dd7398bef5fd6b39d7f1afdf5fb6bf5d7e9afcf5f96bf1d7e1afbf5f76bedd7d9afaf5f56be9d7d1af9f5f36be5d7c9af8f5f16be1d7c1af7f5ef6bddd7b9af6f5ed6bd9d7b1af5f5eb6bd5d7a9af4f5e96bd1d7a1ffff1646b98c4dbacfb5876aded55da9fb5276a1ed3dda6fb4c7695ed25da3fb467689ed0dda0fb40767decf5d9dfb3a7671ecddd9afb347665ecc5d97fb2e7659ecadd94fb28764dec95d91fb227641ec7dd8efb1c7635ec65dd2635fce2f9b3f343223fcbef96bf2b3e51fc9af923f223e687fffff9f5b433287dd0faa1f343e287bd0f6a1eb43d2879d0f2a1e343c2877d0eea1db43b2875d0eaa1d343a2873d0e6a1cb4392871d0e2a1c3438286fd0dea1bb437286dd0daa1b3436286bd0d6a1ab4352869d0d2a1a34343fffd0c9a13d41ba81f500e9fbd3eba7bf4f4e9e3d3bba75f4e8e9cbd38ba6ff4dce9b3d35ba69f4d0e99bd32ba63f4c4e983d2fba5df4b8e96bd2cba57f4ace953d29ba51f4a0e93bd26ba4bf494e923d23ba45f488e90bd20bb9d6ebfdc5fb67f687ec7fd7dfad7f567ea3fd35fa47f447ed06fd6ddadb75b67fffd6d5ada75b46b67d6cdad975b26b63d6c5ad875b06b5fd6bdad775ae6b5bd6b5ad675ac6b57d6adad575aa6b53d6a5ad475a86b4fd69dad375a66b4bd695ad275a46b47d68dad175a26b43d685ad075a06bfbffffae6e835eb3bd617ab6f555ea7bd497a86f4f5e9bbd317a56f495e8fbd197a26f435e83bd0179f6f3d5e77bce979c6f375e6bbcd17996f315e5fbcb97966f2b5e53bca17936f255e47bc897906f1f5e3bbc7178d6f195f49bd6d78b2ece5d0cb8f96fb2dae5accb47966b2c8e588cbc5ffffffa36e2cce8d7d1aba34f468e8cfd19ba32f464e8c7d18ba30f460e8bfd17ba2ef45ce8b7d16ba2cf458e8afd15ba2af454e8a7d14ba28f450e89fd13ba26f44ce897d12ba24f448e88fd11ba22f444e887d10ba20f440ffff8b37a4ee26ee87dd03b9ef73aee6fdcd3b98f72eee57dca3b92f722ee3fdc73b8cf716ee27dc43b86f70aee0fdc13b80f6feedf7dbe3b7af6f2eddfdbb3b74f6e6edc7db83b6ef6daedafdb53b68f6ceed97db23b62f6c2ee8ddaffb17f59fea1fd1ff9f7f35fe59fc8ff8d7f11fe11fdffffa4f74cdb399d32fa6574c9e991d31fa6374c5e989d30fa6174c1e981d2ffa5f74bde979d2efa5d74b9e971d2dfa5b74b5e969d2cfa5974b1e961d2bfa5774ade959d2afa5574a9e951d29fa5374a5e949d28fa5174a1e94167ffffff49fe8dfd0ffa07f3dfe75fcdff9a7f31fe5dfcaff947f25fe45fc7ff8e7f19fe2dfc4ff887f0dfe15fc1ff827f01fdfdfbeff7c7ef5fde5fbbff767ee9fdcdfb8ff707eddfdb5fb5ff6a7ed1fd9dfb2ff647ec5fd85fd33b5cf62ceb39d433a3e73ece6b9cb3391e71ace239c233bfffebced79baf335e5ebcad793af235e3ebc6d78baf135e1ebc2d783af035dfebbed77baef35ddebbad773aee35dbebb6d76baed35d9ebb2d763aec35d7ebaed75baeb35d5ebaad753aea35d3eba6d74bae935d1eba2d743ae835ffffffd73fadbf59feb0fd5bfaabf53fea4fd43fa7bf4dfe98fd2bfa4bf47fe8cfd13fa1bf41fe80fcfbf9ebf3bfe74fce3f9bbf35fe68fccbf98bf2ffe5cfcb3f95bf29fe50fc9bf92bf23fe44fc83f8fbf1dfe38fc6bf8cbfa67ebcfc59f673e867c7cf7d9ed73d667a3cf359e473c467f4ffe9fdd3f7ffff4fbe9f5d3e7a7c74f7e9edd3d7a7a74f3e9e5d3c7a7874efe9ddd3b7a7674ebe9d5d3a7a7474e7e9cdd397a7274e3e9c5d387a7074dfe9bdd377a6e74dbe9b5d367a6c74d7e9add357a6a74d3e9a5d347a687fffe999d273a36743ce819cf739d6737ce699cc7397672bce519c97391671fce399c6738b6713ce219c373856707ce099c0737f66fbcdf19bd737966efcdd99ba737366e3cdc19b7736d66d7cda99b4736766cbcd919b17361674fcd7f98bf2cfe50fc8ff8fbf1afe2cfc47f86bf08fe08fc
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 29952 30520)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 29952 30520 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n119 := eval% (catRows 29952 (row 13 48 48 P) 119 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n119eq : catRows 29952 (row 13 48 48 P) 119 0 = block0n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block119n119 := eval% (catRows 29952 (row 13 48 48 P) 119 119)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block119n119eq : catRows 29952 (row 13 48 48 P) 119 119 = block119n119 := by decide +kernel
def block0n238 := block0n119 + (block119n119 <<< 3564288)
theorem block0n238eq : catRows 29952 (row 13 48 48 P) 238 0 = block0n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 0 block0n119 block119n119 block0n119eq block119n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block238n119 := eval% (catRows 29952 (row 13 48 48 P) 119 238)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block238n119eq : catRows 29952 (row 13 48 48 P) 119 238 = block238n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block357n119 := eval% (catRows 29952 (row 13 48 48 P) 119 357)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block357n119eq : catRows 29952 (row 13 48 48 P) 119 357 = block357n119 := by decide +kernel
def block238n238 := block238n119 + (block357n119 <<< 3564288)
theorem block238n238eq : catRows 29952 (row 13 48 48 P) 238 238 = block238n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 238 block238n119 block357n119 block238n119eq block357n119eq
def block0n476 := block0n238 + (block238n238 <<< 7128576)
theorem block0n476eq : catRows 29952 (row 13 48 48 P) 476 0 = block0n476 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 238 0 block0n238 block238n238 block0n238eq block238n238eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block476n119 := eval% (catRows 29952 (row 13 48 48 P) 119 476)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block476n119eq : catRows 29952 (row 13 48 48 P) 119 476 = block476n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block595n119 := eval% (catRows 29952 (row 13 48 48 P) 119 595)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block595n119eq : catRows 29952 (row 13 48 48 P) 119 595 = block595n119 := by decide +kernel
def block476n238 := block476n119 + (block595n119 <<< 3564288)
theorem block476n238eq : catRows 29952 (row 13 48 48 P) 238 476 = block476n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 476 block476n119 block595n119 block476n119eq block595n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block714n119 := eval% (catRows 29952 (row 13 48 48 P) 119 714)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block714n119eq : catRows 29952 (row 13 48 48 P) 119 714 = block714n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block833n120 := eval% (catRows 29952 (row 13 48 48 P) 120 833)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block833n120eq : catRows 29952 (row 13 48 48 P) 120 833 = block833n120 := by decide +kernel
def block714n239 := block714n119 + (block833n120 <<< 3564288)
theorem block714n239eq : catRows 29952 (row 13 48 48 P) 239 714 = block714n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 714 block714n119 block833n120 block714n119eq block833n120eq
def block476n477 := block476n238 + (block714n239 <<< 7128576)
theorem block476n477eq : catRows 29952 (row 13 48 48 P) 477 476 = block476n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 476 block476n238 block714n239 block476n238eq block714n239eq
def block0n953 := block0n476 + (block476n477 <<< 14257152)
theorem block0n953eq : catRows 29952 (row 13 48 48 P) 953 0 = block0n953 :=
  PivotSteps.join 29952 (row 13 48 48 P) 476 477 0 block0n476 block476n477 block0n476eq block476n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block953n119 := eval% (catRows 29952 (row 13 48 48 P) 119 953)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block953n119eq : catRows 29952 (row 13 48 48 P) 119 953 = block953n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1072n119 := eval% (catRows 29952 (row 13 48 48 P) 119 1072)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1072n119eq : catRows 29952 (row 13 48 48 P) 119 1072 = block1072n119 := by decide +kernel
def block953n238 := block953n119 + (block1072n119 <<< 3564288)
theorem block953n238eq : catRows 29952 (row 13 48 48 P) 238 953 = block953n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 953 block953n119 block1072n119 block953n119eq block1072n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1191n119 := eval% (catRows 29952 (row 13 48 48 P) 119 1191)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1191n119eq : catRows 29952 (row 13 48 48 P) 119 1191 = block1191n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1310n120 := eval% (catRows 29952 (row 13 48 48 P) 120 1310)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1310n120eq : catRows 29952 (row 13 48 48 P) 120 1310 = block1310n120 := by decide +kernel
def block1191n239 := block1191n119 + (block1310n120 <<< 3564288)
theorem block1191n239eq : catRows 29952 (row 13 48 48 P) 239 1191 = block1191n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 1191 block1191n119 block1310n120 block1191n119eq block1310n120eq
def block953n477 := block953n238 + (block1191n239 <<< 7128576)
theorem block953n477eq : catRows 29952 (row 13 48 48 P) 477 953 = block953n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 953 block953n238 block1191n239 block953n238eq block1191n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1430n119 := eval% (catRows 29952 (row 13 48 48 P) 119 1430)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1430n119eq : catRows 29952 (row 13 48 48 P) 119 1430 = block1430n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1549n119 := eval% (catRows 29952 (row 13 48 48 P) 119 1549)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1549n119eq : catRows 29952 (row 13 48 48 P) 119 1549 = block1549n119 := by decide +kernel
def block1430n238 := block1430n119 + (block1549n119 <<< 3564288)
theorem block1430n238eq : catRows 29952 (row 13 48 48 P) 238 1430 = block1430n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 1430 block1430n119 block1549n119 block1430n119eq block1549n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1668n119 := eval% (catRows 29952 (row 13 48 48 P) 119 1668)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1668n119eq : catRows 29952 (row 13 48 48 P) 119 1668 = block1668n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1787n120 := eval% (catRows 29952 (row 13 48 48 P) 120 1787)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1787n120eq : catRows 29952 (row 13 48 48 P) 120 1787 = block1787n120 := by decide +kernel
def block1668n239 := block1668n119 + (block1787n120 <<< 3564288)
theorem block1668n239eq : catRows 29952 (row 13 48 48 P) 239 1668 = block1668n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 1668 block1668n119 block1787n120 block1668n119eq block1787n120eq
def block1430n477 := block1430n238 + (block1668n239 <<< 7128576)
theorem block1430n477eq : catRows 29952 (row 13 48 48 P) 477 1430 = block1430n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 1430 block1430n238 block1668n239 block1430n238eq block1668n239eq
def block953n954 := block953n477 + (block1430n477 <<< 14287104)
theorem block953n954eq : catRows 29952 (row 13 48 48 P) 954 953 = block953n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 953 block953n477 block1430n477 block953n477eq block1430n477eq
def block0n1907 := block0n953 + (block953n954 <<< 28544256)
theorem block0n1907eq : catRows 29952 (row 13 48 48 P) 1907 0 = block0n1907 :=
  PivotSteps.join 29952 (row 13 48 48 P) 953 954 0 block0n953 block953n954 block0n953eq block953n954eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1907n119 := eval% (catRows 29952 (row 13 48 48 P) 119 1907)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1907n119eq : catRows 29952 (row 13 48 48 P) 119 1907 = block1907n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2026n119 := eval% (catRows 29952 (row 13 48 48 P) 119 2026)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2026n119eq : catRows 29952 (row 13 48 48 P) 119 2026 = block2026n119 := by decide +kernel
def block1907n238 := block1907n119 + (block2026n119 <<< 3564288)
theorem block1907n238eq : catRows 29952 (row 13 48 48 P) 238 1907 = block1907n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 1907 block1907n119 block2026n119 block1907n119eq block2026n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2145n119 := eval% (catRows 29952 (row 13 48 48 P) 119 2145)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2145n119eq : catRows 29952 (row 13 48 48 P) 119 2145 = block2145n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2264n120 := eval% (catRows 29952 (row 13 48 48 P) 120 2264)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2264n120eq : catRows 29952 (row 13 48 48 P) 120 2264 = block2264n120 := by decide +kernel
def block2145n239 := block2145n119 + (block2264n120 <<< 3564288)
theorem block2145n239eq : catRows 29952 (row 13 48 48 P) 239 2145 = block2145n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 2145 block2145n119 block2264n120 block2145n119eq block2264n120eq
def block1907n477 := block1907n238 + (block2145n239 <<< 7128576)
theorem block1907n477eq : catRows 29952 (row 13 48 48 P) 477 1907 = block1907n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 1907 block1907n238 block2145n239 block1907n238eq block2145n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2384n119 := eval% (catRows 29952 (row 13 48 48 P) 119 2384)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2384n119eq : catRows 29952 (row 13 48 48 P) 119 2384 = block2384n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2503n119 := eval% (catRows 29952 (row 13 48 48 P) 119 2503)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2503n119eq : catRows 29952 (row 13 48 48 P) 119 2503 = block2503n119 := by decide +kernel
def block2384n238 := block2384n119 + (block2503n119 <<< 3564288)
theorem block2384n238eq : catRows 29952 (row 13 48 48 P) 238 2384 = block2384n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 2384 block2384n119 block2503n119 block2384n119eq block2503n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2622n119 := eval% (catRows 29952 (row 13 48 48 P) 119 2622)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2622n119eq : catRows 29952 (row 13 48 48 P) 119 2622 = block2622n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2741n120 := eval% (catRows 29952 (row 13 48 48 P) 120 2741)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2741n120eq : catRows 29952 (row 13 48 48 P) 120 2741 = block2741n120 := by decide +kernel
def block2622n239 := block2622n119 + (block2741n120 <<< 3564288)
theorem block2622n239eq : catRows 29952 (row 13 48 48 P) 239 2622 = block2622n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 2622 block2622n119 block2741n120 block2622n119eq block2741n120eq
def block2384n477 := block2384n238 + (block2622n239 <<< 7128576)
theorem block2384n477eq : catRows 29952 (row 13 48 48 P) 477 2384 = block2384n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 2384 block2384n238 block2622n239 block2384n238eq block2622n239eq
def block1907n954 := block1907n477 + (block2384n477 <<< 14287104)
theorem block1907n954eq : catRows 29952 (row 13 48 48 P) 954 1907 = block1907n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 1907 block1907n477 block2384n477 block1907n477eq block2384n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2861n119 := eval% (catRows 29952 (row 13 48 48 P) 119 2861)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2861n119eq : catRows 29952 (row 13 48 48 P) 119 2861 = block2861n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2980n119 := eval% (catRows 29952 (row 13 48 48 P) 119 2980)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2980n119eq : catRows 29952 (row 13 48 48 P) 119 2980 = block2980n119 := by decide +kernel
def block2861n238 := block2861n119 + (block2980n119 <<< 3564288)
theorem block2861n238eq : catRows 29952 (row 13 48 48 P) 238 2861 = block2861n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 2861 block2861n119 block2980n119 block2861n119eq block2980n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3099n119 := eval% (catRows 29952 (row 13 48 48 P) 119 3099)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3099n119eq : catRows 29952 (row 13 48 48 P) 119 3099 = block3099n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3218n120 := eval% (catRows 29952 (row 13 48 48 P) 120 3218)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3218n120eq : catRows 29952 (row 13 48 48 P) 120 3218 = block3218n120 := by decide +kernel
def block3099n239 := block3099n119 + (block3218n120 <<< 3564288)
theorem block3099n239eq : catRows 29952 (row 13 48 48 P) 239 3099 = block3099n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 3099 block3099n119 block3218n120 block3099n119eq block3218n120eq
def block2861n477 := block2861n238 + (block3099n239 <<< 7128576)
theorem block2861n477eq : catRows 29952 (row 13 48 48 P) 477 2861 = block2861n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 2861 block2861n238 block3099n239 block2861n238eq block3099n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3338n119 := eval% (catRows 29952 (row 13 48 48 P) 119 3338)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3338n119eq : catRows 29952 (row 13 48 48 P) 119 3338 = block3338n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3457n119 := eval% (catRows 29952 (row 13 48 48 P) 119 3457)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3457n119eq : catRows 29952 (row 13 48 48 P) 119 3457 = block3457n119 := by decide +kernel
def block3338n238 := block3338n119 + (block3457n119 <<< 3564288)
theorem block3338n238eq : catRows 29952 (row 13 48 48 P) 238 3338 = block3338n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 3338 block3338n119 block3457n119 block3338n119eq block3457n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3576n119 := eval% (catRows 29952 (row 13 48 48 P) 119 3576)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3576n119eq : catRows 29952 (row 13 48 48 P) 119 3576 = block3576n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3695n120 := eval% (catRows 29952 (row 13 48 48 P) 120 3695)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3695n120eq : catRows 29952 (row 13 48 48 P) 120 3695 = block3695n120 := by decide +kernel
def block3576n239 := block3576n119 + (block3695n120 <<< 3564288)
theorem block3576n239eq : catRows 29952 (row 13 48 48 P) 239 3576 = block3576n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 3576 block3576n119 block3695n120 block3576n119eq block3695n120eq
def block3338n477 := block3338n238 + (block3576n239 <<< 7128576)
theorem block3338n477eq : catRows 29952 (row 13 48 48 P) 477 3338 = block3338n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 3338 block3338n238 block3576n239 block3338n238eq block3576n239eq
def block2861n954 := block2861n477 + (block3338n477 <<< 14287104)
theorem block2861n954eq : catRows 29952 (row 13 48 48 P) 954 2861 = block2861n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 2861 block2861n477 block3338n477 block2861n477eq block3338n477eq
def block1907n1908 := block1907n954 + (block2861n954 <<< 28574208)
theorem block1907n1908eq : catRows 29952 (row 13 48 48 P) 1908 1907 = block1907n1908 :=
  PivotSteps.join 29952 (row 13 48 48 P) 954 954 1907 block1907n954 block2861n954 block1907n954eq block2861n954eq
def block0n3815 := block0n1907 + (block1907n1908 <<< 57118464)
theorem block0n3815eq : catRows 29952 (row 13 48 48 P) 3815 0 = block0n3815 :=
  PivotSteps.join 29952 (row 13 48 48 P) 1907 1908 0 block0n1907 block1907n1908 block0n1907eq block1907n1908eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3815n119 := eval% (catRows 29952 (row 13 48 48 P) 119 3815)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3815n119eq : catRows 29952 (row 13 48 48 P) 119 3815 = block3815n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3934n119 := eval% (catRows 29952 (row 13 48 48 P) 119 3934)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3934n119eq : catRows 29952 (row 13 48 48 P) 119 3934 = block3934n119 := by decide +kernel
def block3815n238 := block3815n119 + (block3934n119 <<< 3564288)
theorem block3815n238eq : catRows 29952 (row 13 48 48 P) 238 3815 = block3815n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 3815 block3815n119 block3934n119 block3815n119eq block3934n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4053n119 := eval% (catRows 29952 (row 13 48 48 P) 119 4053)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4053n119eq : catRows 29952 (row 13 48 48 P) 119 4053 = block4053n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4172n119 := eval% (catRows 29952 (row 13 48 48 P) 119 4172)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4172n119eq : catRows 29952 (row 13 48 48 P) 119 4172 = block4172n119 := by decide +kernel
def block4053n238 := block4053n119 + (block4172n119 <<< 3564288)
theorem block4053n238eq : catRows 29952 (row 13 48 48 P) 238 4053 = block4053n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 4053 block4053n119 block4172n119 block4053n119eq block4172n119eq
def block3815n476 := block3815n238 + (block4053n238 <<< 7128576)
theorem block3815n476eq : catRows 29952 (row 13 48 48 P) 476 3815 = block3815n476 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 238 3815 block3815n238 block4053n238 block3815n238eq block4053n238eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4291n119 := eval% (catRows 29952 (row 13 48 48 P) 119 4291)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4291n119eq : catRows 29952 (row 13 48 48 P) 119 4291 = block4291n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4410n119 := eval% (catRows 29952 (row 13 48 48 P) 119 4410)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4410n119eq : catRows 29952 (row 13 48 48 P) 119 4410 = block4410n119 := by decide +kernel
def block4291n238 := block4291n119 + (block4410n119 <<< 3564288)
theorem block4291n238eq : catRows 29952 (row 13 48 48 P) 238 4291 = block4291n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 4291 block4291n119 block4410n119 block4291n119eq block4410n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4529n119 := eval% (catRows 29952 (row 13 48 48 P) 119 4529)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4529n119eq : catRows 29952 (row 13 48 48 P) 119 4529 = block4529n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4648n120 := eval% (catRows 29952 (row 13 48 48 P) 120 4648)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4648n120eq : catRows 29952 (row 13 48 48 P) 120 4648 = block4648n120 := by decide +kernel
def block4529n239 := block4529n119 + (block4648n120 <<< 3564288)
theorem block4529n239eq : catRows 29952 (row 13 48 48 P) 239 4529 = block4529n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 4529 block4529n119 block4648n120 block4529n119eq block4648n120eq
def block4291n477 := block4291n238 + (block4529n239 <<< 7128576)
theorem block4291n477eq : catRows 29952 (row 13 48 48 P) 477 4291 = block4291n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 4291 block4291n238 block4529n239 block4291n238eq block4529n239eq
def block3815n953 := block3815n476 + (block4291n477 <<< 14257152)
theorem block3815n953eq : catRows 29952 (row 13 48 48 P) 953 3815 = block3815n953 :=
  PivotSteps.join 29952 (row 13 48 48 P) 476 477 3815 block3815n476 block4291n477 block3815n476eq block4291n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4768n119 := eval% (catRows 29952 (row 13 48 48 P) 119 4768)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4768n119eq : catRows 29952 (row 13 48 48 P) 119 4768 = block4768n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4887n119 := eval% (catRows 29952 (row 13 48 48 P) 119 4887)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4887n119eq : catRows 29952 (row 13 48 48 P) 119 4887 = block4887n119 := by decide +kernel
def block4768n238 := block4768n119 + (block4887n119 <<< 3564288)
theorem block4768n238eq : catRows 29952 (row 13 48 48 P) 238 4768 = block4768n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 4768 block4768n119 block4887n119 block4768n119eq block4887n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5006n119 := eval% (catRows 29952 (row 13 48 48 P) 119 5006)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5006n119eq : catRows 29952 (row 13 48 48 P) 119 5006 = block5006n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5125n120 := eval% (catRows 29952 (row 13 48 48 P) 120 5125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5125n120eq : catRows 29952 (row 13 48 48 P) 120 5125 = block5125n120 := by decide +kernel
def block5006n239 := block5006n119 + (block5125n120 <<< 3564288)
theorem block5006n239eq : catRows 29952 (row 13 48 48 P) 239 5006 = block5006n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 5006 block5006n119 block5125n120 block5006n119eq block5125n120eq
def block4768n477 := block4768n238 + (block5006n239 <<< 7128576)
theorem block4768n477eq : catRows 29952 (row 13 48 48 P) 477 4768 = block4768n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 4768 block4768n238 block5006n239 block4768n238eq block5006n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5245n119 := eval% (catRows 29952 (row 13 48 48 P) 119 5245)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5245n119eq : catRows 29952 (row 13 48 48 P) 119 5245 = block5245n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5364n119 := eval% (catRows 29952 (row 13 48 48 P) 119 5364)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5364n119eq : catRows 29952 (row 13 48 48 P) 119 5364 = block5364n119 := by decide +kernel
def block5245n238 := block5245n119 + (block5364n119 <<< 3564288)
theorem block5245n238eq : catRows 29952 (row 13 48 48 P) 238 5245 = block5245n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 5245 block5245n119 block5364n119 block5245n119eq block5364n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5483n119 := eval% (catRows 29952 (row 13 48 48 P) 119 5483)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5483n119eq : catRows 29952 (row 13 48 48 P) 119 5483 = block5483n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5602n120 := eval% (catRows 29952 (row 13 48 48 P) 120 5602)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5602n120eq : catRows 29952 (row 13 48 48 P) 120 5602 = block5602n120 := by decide +kernel
def block5483n239 := block5483n119 + (block5602n120 <<< 3564288)
theorem block5483n239eq : catRows 29952 (row 13 48 48 P) 239 5483 = block5483n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 5483 block5483n119 block5602n120 block5483n119eq block5602n120eq
def block5245n477 := block5245n238 + (block5483n239 <<< 7128576)
theorem block5245n477eq : catRows 29952 (row 13 48 48 P) 477 5245 = block5245n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 5245 block5245n238 block5483n239 block5245n238eq block5483n239eq
def block4768n954 := block4768n477 + (block5245n477 <<< 14287104)
theorem block4768n954eq : catRows 29952 (row 13 48 48 P) 954 4768 = block4768n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 4768 block4768n477 block5245n477 block4768n477eq block5245n477eq
def block3815n1907 := block3815n953 + (block4768n954 <<< 28544256)
theorem block3815n1907eq : catRows 29952 (row 13 48 48 P) 1907 3815 = block3815n1907 :=
  PivotSteps.join 29952 (row 13 48 48 P) 953 954 3815 block3815n953 block4768n954 block3815n953eq block4768n954eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5722n119 := eval% (catRows 29952 (row 13 48 48 P) 119 5722)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5722n119eq : catRows 29952 (row 13 48 48 P) 119 5722 = block5722n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5841n119 := eval% (catRows 29952 (row 13 48 48 P) 119 5841)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5841n119eq : catRows 29952 (row 13 48 48 P) 119 5841 = block5841n119 := by decide +kernel
def block5722n238 := block5722n119 + (block5841n119 <<< 3564288)
theorem block5722n238eq : catRows 29952 (row 13 48 48 P) 238 5722 = block5722n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 5722 block5722n119 block5841n119 block5722n119eq block5841n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5960n119 := eval% (catRows 29952 (row 13 48 48 P) 119 5960)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5960n119eq : catRows 29952 (row 13 48 48 P) 119 5960 = block5960n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6079n120 := eval% (catRows 29952 (row 13 48 48 P) 120 6079)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6079n120eq : catRows 29952 (row 13 48 48 P) 120 6079 = block6079n120 := by decide +kernel
def block5960n239 := block5960n119 + (block6079n120 <<< 3564288)
theorem block5960n239eq : catRows 29952 (row 13 48 48 P) 239 5960 = block5960n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 5960 block5960n119 block6079n120 block5960n119eq block6079n120eq
def block5722n477 := block5722n238 + (block5960n239 <<< 7128576)
theorem block5722n477eq : catRows 29952 (row 13 48 48 P) 477 5722 = block5722n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 5722 block5722n238 block5960n239 block5722n238eq block5960n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6199n119 := eval% (catRows 29952 (row 13 48 48 P) 119 6199)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6199n119eq : catRows 29952 (row 13 48 48 P) 119 6199 = block6199n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6318n119 := eval% (catRows 29952 (row 13 48 48 P) 119 6318)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6318n119eq : catRows 29952 (row 13 48 48 P) 119 6318 = block6318n119 := by decide +kernel
def block6199n238 := block6199n119 + (block6318n119 <<< 3564288)
theorem block6199n238eq : catRows 29952 (row 13 48 48 P) 238 6199 = block6199n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 6199 block6199n119 block6318n119 block6199n119eq block6318n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6437n119 := eval% (catRows 29952 (row 13 48 48 P) 119 6437)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6437n119eq : catRows 29952 (row 13 48 48 P) 119 6437 = block6437n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6556n120 := eval% (catRows 29952 (row 13 48 48 P) 120 6556)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6556n120eq : catRows 29952 (row 13 48 48 P) 120 6556 = block6556n120 := by decide +kernel
def block6437n239 := block6437n119 + (block6556n120 <<< 3564288)
theorem block6437n239eq : catRows 29952 (row 13 48 48 P) 239 6437 = block6437n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 6437 block6437n119 block6556n120 block6437n119eq block6556n120eq
def block6199n477 := block6199n238 + (block6437n239 <<< 7128576)
theorem block6199n477eq : catRows 29952 (row 13 48 48 P) 477 6199 = block6199n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 6199 block6199n238 block6437n239 block6199n238eq block6437n239eq
def block5722n954 := block5722n477 + (block6199n477 <<< 14287104)
theorem block5722n954eq : catRows 29952 (row 13 48 48 P) 954 5722 = block5722n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 5722 block5722n477 block6199n477 block5722n477eq block6199n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6676n119 := eval% (catRows 29952 (row 13 48 48 P) 119 6676)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6676n119eq : catRows 29952 (row 13 48 48 P) 119 6676 = block6676n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6795n119 := eval% (catRows 29952 (row 13 48 48 P) 119 6795)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6795n119eq : catRows 29952 (row 13 48 48 P) 119 6795 = block6795n119 := by decide +kernel
def block6676n238 := block6676n119 + (block6795n119 <<< 3564288)
theorem block6676n238eq : catRows 29952 (row 13 48 48 P) 238 6676 = block6676n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 6676 block6676n119 block6795n119 block6676n119eq block6795n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6914n119 := eval% (catRows 29952 (row 13 48 48 P) 119 6914)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6914n119eq : catRows 29952 (row 13 48 48 P) 119 6914 = block6914n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7033n120 := eval% (catRows 29952 (row 13 48 48 P) 120 7033)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7033n120eq : catRows 29952 (row 13 48 48 P) 120 7033 = block7033n120 := by decide +kernel
def block6914n239 := block6914n119 + (block7033n120 <<< 3564288)
theorem block6914n239eq : catRows 29952 (row 13 48 48 P) 239 6914 = block6914n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 6914 block6914n119 block7033n120 block6914n119eq block7033n120eq
def block6676n477 := block6676n238 + (block6914n239 <<< 7128576)
theorem block6676n477eq : catRows 29952 (row 13 48 48 P) 477 6676 = block6676n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 6676 block6676n238 block6914n239 block6676n238eq block6914n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7153n119 := eval% (catRows 29952 (row 13 48 48 P) 119 7153)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7153n119eq : catRows 29952 (row 13 48 48 P) 119 7153 = block7153n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7272n119 := eval% (catRows 29952 (row 13 48 48 P) 119 7272)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7272n119eq : catRows 29952 (row 13 48 48 P) 119 7272 = block7272n119 := by decide +kernel
def block7153n238 := block7153n119 + (block7272n119 <<< 3564288)
theorem block7153n238eq : catRows 29952 (row 13 48 48 P) 238 7153 = block7153n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 7153 block7153n119 block7272n119 block7153n119eq block7272n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7391n119 := eval% (catRows 29952 (row 13 48 48 P) 119 7391)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7391n119eq : catRows 29952 (row 13 48 48 P) 119 7391 = block7391n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7510n120 := eval% (catRows 29952 (row 13 48 48 P) 120 7510)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7510n120eq : catRows 29952 (row 13 48 48 P) 120 7510 = block7510n120 := by decide +kernel
def block7391n239 := block7391n119 + (block7510n120 <<< 3564288)
theorem block7391n239eq : catRows 29952 (row 13 48 48 P) 239 7391 = block7391n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 7391 block7391n119 block7510n120 block7391n119eq block7510n120eq
def block7153n477 := block7153n238 + (block7391n239 <<< 7128576)
theorem block7153n477eq : catRows 29952 (row 13 48 48 P) 477 7153 = block7153n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 7153 block7153n238 block7391n239 block7153n238eq block7391n239eq
def block6676n954 := block6676n477 + (block7153n477 <<< 14287104)
theorem block6676n954eq : catRows 29952 (row 13 48 48 P) 954 6676 = block6676n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 6676 block6676n477 block7153n477 block6676n477eq block7153n477eq
def block5722n1908 := block5722n954 + (block6676n954 <<< 28574208)
theorem block5722n1908eq : catRows 29952 (row 13 48 48 P) 1908 5722 = block5722n1908 :=
  PivotSteps.join 29952 (row 13 48 48 P) 954 954 5722 block5722n954 block6676n954 block5722n954eq block6676n954eq
def block3815n3815 := block3815n1907 + (block5722n1908 <<< 57118464)
theorem block3815n3815eq : catRows 29952 (row 13 48 48 P) 3815 3815 = block3815n3815 :=
  PivotSteps.join 29952 (row 13 48 48 P) 1907 1908 3815 block3815n1907 block5722n1908 block3815n1907eq block5722n1908eq
def block0n7630 := block0n3815 + (block3815n3815 <<< 114266880)
theorem block0n7630eq : catRows 29952 (row 13 48 48 P) 7630 0 = block0n7630 :=
  PivotSteps.join 29952 (row 13 48 48 P) 3815 3815 0 block0n3815 block3815n3815 block0n3815eq block3815n3815eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7630n119 := eval% (catRows 29952 (row 13 48 48 P) 119 7630)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7630n119eq : catRows 29952 (row 13 48 48 P) 119 7630 = block7630n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7749n119 := eval% (catRows 29952 (row 13 48 48 P) 119 7749)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7749n119eq : catRows 29952 (row 13 48 48 P) 119 7749 = block7749n119 := by decide +kernel
def block7630n238 := block7630n119 + (block7749n119 <<< 3564288)
theorem block7630n238eq : catRows 29952 (row 13 48 48 P) 238 7630 = block7630n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 7630 block7630n119 block7749n119 block7630n119eq block7749n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7868n119 := eval% (catRows 29952 (row 13 48 48 P) 119 7868)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7868n119eq : catRows 29952 (row 13 48 48 P) 119 7868 = block7868n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7987n119 := eval% (catRows 29952 (row 13 48 48 P) 119 7987)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7987n119eq : catRows 29952 (row 13 48 48 P) 119 7987 = block7987n119 := by decide +kernel
def block7868n238 := block7868n119 + (block7987n119 <<< 3564288)
theorem block7868n238eq : catRows 29952 (row 13 48 48 P) 238 7868 = block7868n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 7868 block7868n119 block7987n119 block7868n119eq block7987n119eq
def block7630n476 := block7630n238 + (block7868n238 <<< 7128576)
theorem block7630n476eq : catRows 29952 (row 13 48 48 P) 476 7630 = block7630n476 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 238 7630 block7630n238 block7868n238 block7630n238eq block7868n238eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8106n119 := eval% (catRows 29952 (row 13 48 48 P) 119 8106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8106n119eq : catRows 29952 (row 13 48 48 P) 119 8106 = block8106n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8225n119 := eval% (catRows 29952 (row 13 48 48 P) 119 8225)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8225n119eq : catRows 29952 (row 13 48 48 P) 119 8225 = block8225n119 := by decide +kernel
def block8106n238 := block8106n119 + (block8225n119 <<< 3564288)
theorem block8106n238eq : catRows 29952 (row 13 48 48 P) 238 8106 = block8106n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 8106 block8106n119 block8225n119 block8106n119eq block8225n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8344n119 := eval% (catRows 29952 (row 13 48 48 P) 119 8344)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8344n119eq : catRows 29952 (row 13 48 48 P) 119 8344 = block8344n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8463n120 := eval% (catRows 29952 (row 13 48 48 P) 120 8463)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8463n120eq : catRows 29952 (row 13 48 48 P) 120 8463 = block8463n120 := by decide +kernel
def block8344n239 := block8344n119 + (block8463n120 <<< 3564288)
theorem block8344n239eq : catRows 29952 (row 13 48 48 P) 239 8344 = block8344n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 8344 block8344n119 block8463n120 block8344n119eq block8463n120eq
def block8106n477 := block8106n238 + (block8344n239 <<< 7128576)
theorem block8106n477eq : catRows 29952 (row 13 48 48 P) 477 8106 = block8106n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 8106 block8106n238 block8344n239 block8106n238eq block8344n239eq
def block7630n953 := block7630n476 + (block8106n477 <<< 14257152)
theorem block7630n953eq : catRows 29952 (row 13 48 48 P) 953 7630 = block7630n953 :=
  PivotSteps.join 29952 (row 13 48 48 P) 476 477 7630 block7630n476 block8106n477 block7630n476eq block8106n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8583n119 := eval% (catRows 29952 (row 13 48 48 P) 119 8583)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8583n119eq : catRows 29952 (row 13 48 48 P) 119 8583 = block8583n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8702n119 := eval% (catRows 29952 (row 13 48 48 P) 119 8702)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8702n119eq : catRows 29952 (row 13 48 48 P) 119 8702 = block8702n119 := by decide +kernel
def block8583n238 := block8583n119 + (block8702n119 <<< 3564288)
theorem block8583n238eq : catRows 29952 (row 13 48 48 P) 238 8583 = block8583n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 8583 block8583n119 block8702n119 block8583n119eq block8702n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8821n119 := eval% (catRows 29952 (row 13 48 48 P) 119 8821)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8821n119eq : catRows 29952 (row 13 48 48 P) 119 8821 = block8821n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8940n120 := eval% (catRows 29952 (row 13 48 48 P) 120 8940)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8940n120eq : catRows 29952 (row 13 48 48 P) 120 8940 = block8940n120 := by decide +kernel
def block8821n239 := block8821n119 + (block8940n120 <<< 3564288)
theorem block8821n239eq : catRows 29952 (row 13 48 48 P) 239 8821 = block8821n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 8821 block8821n119 block8940n120 block8821n119eq block8940n120eq
def block8583n477 := block8583n238 + (block8821n239 <<< 7128576)
theorem block8583n477eq : catRows 29952 (row 13 48 48 P) 477 8583 = block8583n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 8583 block8583n238 block8821n239 block8583n238eq block8821n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9060n119 := eval% (catRows 29952 (row 13 48 48 P) 119 9060)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9060n119eq : catRows 29952 (row 13 48 48 P) 119 9060 = block9060n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9179n119 := eval% (catRows 29952 (row 13 48 48 P) 119 9179)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9179n119eq : catRows 29952 (row 13 48 48 P) 119 9179 = block9179n119 := by decide +kernel
def block9060n238 := block9060n119 + (block9179n119 <<< 3564288)
theorem block9060n238eq : catRows 29952 (row 13 48 48 P) 238 9060 = block9060n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 9060 block9060n119 block9179n119 block9060n119eq block9179n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9298n119 := eval% (catRows 29952 (row 13 48 48 P) 119 9298)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9298n119eq : catRows 29952 (row 13 48 48 P) 119 9298 = block9298n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9417n120 := eval% (catRows 29952 (row 13 48 48 P) 120 9417)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9417n120eq : catRows 29952 (row 13 48 48 P) 120 9417 = block9417n120 := by decide +kernel
def block9298n239 := block9298n119 + (block9417n120 <<< 3564288)
theorem block9298n239eq : catRows 29952 (row 13 48 48 P) 239 9298 = block9298n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 9298 block9298n119 block9417n120 block9298n119eq block9417n120eq
def block9060n477 := block9060n238 + (block9298n239 <<< 7128576)
theorem block9060n477eq : catRows 29952 (row 13 48 48 P) 477 9060 = block9060n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 9060 block9060n238 block9298n239 block9060n238eq block9298n239eq
def block8583n954 := block8583n477 + (block9060n477 <<< 14287104)
theorem block8583n954eq : catRows 29952 (row 13 48 48 P) 954 8583 = block8583n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 8583 block8583n477 block9060n477 block8583n477eq block9060n477eq
def block7630n1907 := block7630n953 + (block8583n954 <<< 28544256)
theorem block7630n1907eq : catRows 29952 (row 13 48 48 P) 1907 7630 = block7630n1907 :=
  PivotSteps.join 29952 (row 13 48 48 P) 953 954 7630 block7630n953 block8583n954 block7630n953eq block8583n954eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9537n119 := eval% (catRows 29952 (row 13 48 48 P) 119 9537)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9537n119eq : catRows 29952 (row 13 48 48 P) 119 9537 = block9537n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9656n119 := eval% (catRows 29952 (row 13 48 48 P) 119 9656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9656n119eq : catRows 29952 (row 13 48 48 P) 119 9656 = block9656n119 := by decide +kernel
def block9537n238 := block9537n119 + (block9656n119 <<< 3564288)
theorem block9537n238eq : catRows 29952 (row 13 48 48 P) 238 9537 = block9537n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 9537 block9537n119 block9656n119 block9537n119eq block9656n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9775n119 := eval% (catRows 29952 (row 13 48 48 P) 119 9775)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9775n119eq : catRows 29952 (row 13 48 48 P) 119 9775 = block9775n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9894n120 := eval% (catRows 29952 (row 13 48 48 P) 120 9894)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9894n120eq : catRows 29952 (row 13 48 48 P) 120 9894 = block9894n120 := by decide +kernel
def block9775n239 := block9775n119 + (block9894n120 <<< 3564288)
theorem block9775n239eq : catRows 29952 (row 13 48 48 P) 239 9775 = block9775n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 9775 block9775n119 block9894n120 block9775n119eq block9894n120eq
def block9537n477 := block9537n238 + (block9775n239 <<< 7128576)
theorem block9537n477eq : catRows 29952 (row 13 48 48 P) 477 9537 = block9537n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 9537 block9537n238 block9775n239 block9537n238eq block9775n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10014n119 := eval% (catRows 29952 (row 13 48 48 P) 119 10014)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10014n119eq : catRows 29952 (row 13 48 48 P) 119 10014 = block10014n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10133n119 := eval% (catRows 29952 (row 13 48 48 P) 119 10133)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10133n119eq : catRows 29952 (row 13 48 48 P) 119 10133 = block10133n119 := by decide +kernel
def block10014n238 := block10014n119 + (block10133n119 <<< 3564288)
theorem block10014n238eq : catRows 29952 (row 13 48 48 P) 238 10014 = block10014n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 10014 block10014n119 block10133n119 block10014n119eq block10133n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10252n119 := eval% (catRows 29952 (row 13 48 48 P) 119 10252)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10252n119eq : catRows 29952 (row 13 48 48 P) 119 10252 = block10252n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10371n120 := eval% (catRows 29952 (row 13 48 48 P) 120 10371)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10371n120eq : catRows 29952 (row 13 48 48 P) 120 10371 = block10371n120 := by decide +kernel
def block10252n239 := block10252n119 + (block10371n120 <<< 3564288)
theorem block10252n239eq : catRows 29952 (row 13 48 48 P) 239 10252 = block10252n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 10252 block10252n119 block10371n120 block10252n119eq block10371n120eq
def block10014n477 := block10014n238 + (block10252n239 <<< 7128576)
theorem block10014n477eq : catRows 29952 (row 13 48 48 P) 477 10014 = block10014n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 10014 block10014n238 block10252n239 block10014n238eq block10252n239eq
def block9537n954 := block9537n477 + (block10014n477 <<< 14287104)
theorem block9537n954eq : catRows 29952 (row 13 48 48 P) 954 9537 = block9537n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 9537 block9537n477 block10014n477 block9537n477eq block10014n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10491n119 := eval% (catRows 29952 (row 13 48 48 P) 119 10491)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10491n119eq : catRows 29952 (row 13 48 48 P) 119 10491 = block10491n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10610n119 := eval% (catRows 29952 (row 13 48 48 P) 119 10610)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10610n119eq : catRows 29952 (row 13 48 48 P) 119 10610 = block10610n119 := by decide +kernel
def block10491n238 := block10491n119 + (block10610n119 <<< 3564288)
theorem block10491n238eq : catRows 29952 (row 13 48 48 P) 238 10491 = block10491n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 10491 block10491n119 block10610n119 block10491n119eq block10610n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10729n119 := eval% (catRows 29952 (row 13 48 48 P) 119 10729)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10729n119eq : catRows 29952 (row 13 48 48 P) 119 10729 = block10729n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10848n120 := eval% (catRows 29952 (row 13 48 48 P) 120 10848)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10848n120eq : catRows 29952 (row 13 48 48 P) 120 10848 = block10848n120 := by decide +kernel
def block10729n239 := block10729n119 + (block10848n120 <<< 3564288)
theorem block10729n239eq : catRows 29952 (row 13 48 48 P) 239 10729 = block10729n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 10729 block10729n119 block10848n120 block10729n119eq block10848n120eq
def block10491n477 := block10491n238 + (block10729n239 <<< 7128576)
theorem block10491n477eq : catRows 29952 (row 13 48 48 P) 477 10491 = block10491n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 10491 block10491n238 block10729n239 block10491n238eq block10729n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10968n119 := eval% (catRows 29952 (row 13 48 48 P) 119 10968)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10968n119eq : catRows 29952 (row 13 48 48 P) 119 10968 = block10968n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11087n119 := eval% (catRows 29952 (row 13 48 48 P) 119 11087)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11087n119eq : catRows 29952 (row 13 48 48 P) 119 11087 = block11087n119 := by decide +kernel
def block10968n238 := block10968n119 + (block11087n119 <<< 3564288)
theorem block10968n238eq : catRows 29952 (row 13 48 48 P) 238 10968 = block10968n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 10968 block10968n119 block11087n119 block10968n119eq block11087n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11206n119 := eval% (catRows 29952 (row 13 48 48 P) 119 11206)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11206n119eq : catRows 29952 (row 13 48 48 P) 119 11206 = block11206n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11325n120 := eval% (catRows 29952 (row 13 48 48 P) 120 11325)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11325n120eq : catRows 29952 (row 13 48 48 P) 120 11325 = block11325n120 := by decide +kernel
def block11206n239 := block11206n119 + (block11325n120 <<< 3564288)
theorem block11206n239eq : catRows 29952 (row 13 48 48 P) 239 11206 = block11206n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 11206 block11206n119 block11325n120 block11206n119eq block11325n120eq
def block10968n477 := block10968n238 + (block11206n239 <<< 7128576)
theorem block10968n477eq : catRows 29952 (row 13 48 48 P) 477 10968 = block10968n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 10968 block10968n238 block11206n239 block10968n238eq block11206n239eq
def block10491n954 := block10491n477 + (block10968n477 <<< 14287104)
theorem block10491n954eq : catRows 29952 (row 13 48 48 P) 954 10491 = block10491n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 10491 block10491n477 block10968n477 block10491n477eq block10968n477eq
def block9537n1908 := block9537n954 + (block10491n954 <<< 28574208)
theorem block9537n1908eq : catRows 29952 (row 13 48 48 P) 1908 9537 = block9537n1908 :=
  PivotSteps.join 29952 (row 13 48 48 P) 954 954 9537 block9537n954 block10491n954 block9537n954eq block10491n954eq
def block7630n3815 := block7630n1907 + (block9537n1908 <<< 57118464)
theorem block7630n3815eq : catRows 29952 (row 13 48 48 P) 3815 7630 = block7630n3815 :=
  PivotSteps.join 29952 (row 13 48 48 P) 1907 1908 7630 block7630n1907 block9537n1908 block7630n1907eq block9537n1908eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11445n119 := eval% (catRows 29952 (row 13 48 48 P) 119 11445)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11445n119eq : catRows 29952 (row 13 48 48 P) 119 11445 = block11445n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11564n119 := eval% (catRows 29952 (row 13 48 48 P) 119 11564)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11564n119eq : catRows 29952 (row 13 48 48 P) 119 11564 = block11564n119 := by decide +kernel
def block11445n238 := block11445n119 + (block11564n119 <<< 3564288)
theorem block11445n238eq : catRows 29952 (row 13 48 48 P) 238 11445 = block11445n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 11445 block11445n119 block11564n119 block11445n119eq block11564n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11683n119 := eval% (catRows 29952 (row 13 48 48 P) 119 11683)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11683n119eq : catRows 29952 (row 13 48 48 P) 119 11683 = block11683n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11802n119 := eval% (catRows 29952 (row 13 48 48 P) 119 11802)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11802n119eq : catRows 29952 (row 13 48 48 P) 119 11802 = block11802n119 := by decide +kernel
def block11683n238 := block11683n119 + (block11802n119 <<< 3564288)
theorem block11683n238eq : catRows 29952 (row 13 48 48 P) 238 11683 = block11683n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 11683 block11683n119 block11802n119 block11683n119eq block11802n119eq
def block11445n476 := block11445n238 + (block11683n238 <<< 7128576)
theorem block11445n476eq : catRows 29952 (row 13 48 48 P) 476 11445 = block11445n476 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 238 11445 block11445n238 block11683n238 block11445n238eq block11683n238eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11921n119 := eval% (catRows 29952 (row 13 48 48 P) 119 11921)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11921n119eq : catRows 29952 (row 13 48 48 P) 119 11921 = block11921n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12040n119 := eval% (catRows 29952 (row 13 48 48 P) 119 12040)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12040n119eq : catRows 29952 (row 13 48 48 P) 119 12040 = block12040n119 := by decide +kernel
def block11921n238 := block11921n119 + (block12040n119 <<< 3564288)
theorem block11921n238eq : catRows 29952 (row 13 48 48 P) 238 11921 = block11921n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 11921 block11921n119 block12040n119 block11921n119eq block12040n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12159n119 := eval% (catRows 29952 (row 13 48 48 P) 119 12159)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12159n119eq : catRows 29952 (row 13 48 48 P) 119 12159 = block12159n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12278n120 := eval% (catRows 29952 (row 13 48 48 P) 120 12278)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12278n120eq : catRows 29952 (row 13 48 48 P) 120 12278 = block12278n120 := by decide +kernel
def block12159n239 := block12159n119 + (block12278n120 <<< 3564288)
theorem block12159n239eq : catRows 29952 (row 13 48 48 P) 239 12159 = block12159n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 12159 block12159n119 block12278n120 block12159n119eq block12278n120eq
def block11921n477 := block11921n238 + (block12159n239 <<< 7128576)
theorem block11921n477eq : catRows 29952 (row 13 48 48 P) 477 11921 = block11921n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 11921 block11921n238 block12159n239 block11921n238eq block12159n239eq
def block11445n953 := block11445n476 + (block11921n477 <<< 14257152)
theorem block11445n953eq : catRows 29952 (row 13 48 48 P) 953 11445 = block11445n953 :=
  PivotSteps.join 29952 (row 13 48 48 P) 476 477 11445 block11445n476 block11921n477 block11445n476eq block11921n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12398n119 := eval% (catRows 29952 (row 13 48 48 P) 119 12398)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12398n119eq : catRows 29952 (row 13 48 48 P) 119 12398 = block12398n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12517n119 := eval% (catRows 29952 (row 13 48 48 P) 119 12517)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12517n119eq : catRows 29952 (row 13 48 48 P) 119 12517 = block12517n119 := by decide +kernel
def block12398n238 := block12398n119 + (block12517n119 <<< 3564288)
theorem block12398n238eq : catRows 29952 (row 13 48 48 P) 238 12398 = block12398n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 12398 block12398n119 block12517n119 block12398n119eq block12517n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12636n119 := eval% (catRows 29952 (row 13 48 48 P) 119 12636)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12636n119eq : catRows 29952 (row 13 48 48 P) 119 12636 = block12636n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12755n120 := eval% (catRows 29952 (row 13 48 48 P) 120 12755)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12755n120eq : catRows 29952 (row 13 48 48 P) 120 12755 = block12755n120 := by decide +kernel
def block12636n239 := block12636n119 + (block12755n120 <<< 3564288)
theorem block12636n239eq : catRows 29952 (row 13 48 48 P) 239 12636 = block12636n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 12636 block12636n119 block12755n120 block12636n119eq block12755n120eq
def block12398n477 := block12398n238 + (block12636n239 <<< 7128576)
theorem block12398n477eq : catRows 29952 (row 13 48 48 P) 477 12398 = block12398n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 12398 block12398n238 block12636n239 block12398n238eq block12636n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12875n119 := eval% (catRows 29952 (row 13 48 48 P) 119 12875)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12875n119eq : catRows 29952 (row 13 48 48 P) 119 12875 = block12875n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12994n119 := eval% (catRows 29952 (row 13 48 48 P) 119 12994)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12994n119eq : catRows 29952 (row 13 48 48 P) 119 12994 = block12994n119 := by decide +kernel
def block12875n238 := block12875n119 + (block12994n119 <<< 3564288)
theorem block12875n238eq : catRows 29952 (row 13 48 48 P) 238 12875 = block12875n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 12875 block12875n119 block12994n119 block12875n119eq block12994n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13113n119 := eval% (catRows 29952 (row 13 48 48 P) 119 13113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13113n119eq : catRows 29952 (row 13 48 48 P) 119 13113 = block13113n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13232n120 := eval% (catRows 29952 (row 13 48 48 P) 120 13232)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13232n120eq : catRows 29952 (row 13 48 48 P) 120 13232 = block13232n120 := by decide +kernel
def block13113n239 := block13113n119 + (block13232n120 <<< 3564288)
theorem block13113n239eq : catRows 29952 (row 13 48 48 P) 239 13113 = block13113n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 13113 block13113n119 block13232n120 block13113n119eq block13232n120eq
def block12875n477 := block12875n238 + (block13113n239 <<< 7128576)
theorem block12875n477eq : catRows 29952 (row 13 48 48 P) 477 12875 = block12875n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 12875 block12875n238 block13113n239 block12875n238eq block13113n239eq
def block12398n954 := block12398n477 + (block12875n477 <<< 14287104)
theorem block12398n954eq : catRows 29952 (row 13 48 48 P) 954 12398 = block12398n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 12398 block12398n477 block12875n477 block12398n477eq block12875n477eq
def block11445n1907 := block11445n953 + (block12398n954 <<< 28544256)
theorem block11445n1907eq : catRows 29952 (row 13 48 48 P) 1907 11445 = block11445n1907 :=
  PivotSteps.join 29952 (row 13 48 48 P) 953 954 11445 block11445n953 block12398n954 block11445n953eq block12398n954eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13352n119 := eval% (catRows 29952 (row 13 48 48 P) 119 13352)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13352n119eq : catRows 29952 (row 13 48 48 P) 119 13352 = block13352n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13471n119 := eval% (catRows 29952 (row 13 48 48 P) 119 13471)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13471n119eq : catRows 29952 (row 13 48 48 P) 119 13471 = block13471n119 := by decide +kernel
def block13352n238 := block13352n119 + (block13471n119 <<< 3564288)
theorem block13352n238eq : catRows 29952 (row 13 48 48 P) 238 13352 = block13352n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 13352 block13352n119 block13471n119 block13352n119eq block13471n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13590n119 := eval% (catRows 29952 (row 13 48 48 P) 119 13590)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13590n119eq : catRows 29952 (row 13 48 48 P) 119 13590 = block13590n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13709n120 := eval% (catRows 29952 (row 13 48 48 P) 120 13709)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13709n120eq : catRows 29952 (row 13 48 48 P) 120 13709 = block13709n120 := by decide +kernel
def block13590n239 := block13590n119 + (block13709n120 <<< 3564288)
theorem block13590n239eq : catRows 29952 (row 13 48 48 P) 239 13590 = block13590n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 13590 block13590n119 block13709n120 block13590n119eq block13709n120eq
def block13352n477 := block13352n238 + (block13590n239 <<< 7128576)
theorem block13352n477eq : catRows 29952 (row 13 48 48 P) 477 13352 = block13352n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 13352 block13352n238 block13590n239 block13352n238eq block13590n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13829n119 := eval% (catRows 29952 (row 13 48 48 P) 119 13829)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13829n119eq : catRows 29952 (row 13 48 48 P) 119 13829 = block13829n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13948n119 := eval% (catRows 29952 (row 13 48 48 P) 119 13948)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13948n119eq : catRows 29952 (row 13 48 48 P) 119 13948 = block13948n119 := by decide +kernel
def block13829n238 := block13829n119 + (block13948n119 <<< 3564288)
theorem block13829n238eq : catRows 29952 (row 13 48 48 P) 238 13829 = block13829n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 13829 block13829n119 block13948n119 block13829n119eq block13948n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14067n119 := eval% (catRows 29952 (row 13 48 48 P) 119 14067)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14067n119eq : catRows 29952 (row 13 48 48 P) 119 14067 = block14067n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14186n120 := eval% (catRows 29952 (row 13 48 48 P) 120 14186)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14186n120eq : catRows 29952 (row 13 48 48 P) 120 14186 = block14186n120 := by decide +kernel
def block14067n239 := block14067n119 + (block14186n120 <<< 3564288)
theorem block14067n239eq : catRows 29952 (row 13 48 48 P) 239 14067 = block14067n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 14067 block14067n119 block14186n120 block14067n119eq block14186n120eq
def block13829n477 := block13829n238 + (block14067n239 <<< 7128576)
theorem block13829n477eq : catRows 29952 (row 13 48 48 P) 477 13829 = block13829n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 13829 block13829n238 block14067n239 block13829n238eq block14067n239eq
def block13352n954 := block13352n477 + (block13829n477 <<< 14287104)
theorem block13352n954eq : catRows 29952 (row 13 48 48 P) 954 13352 = block13352n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 13352 block13352n477 block13829n477 block13352n477eq block13829n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14306n119 := eval% (catRows 29952 (row 13 48 48 P) 119 14306)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14306n119eq : catRows 29952 (row 13 48 48 P) 119 14306 = block14306n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14425n119 := eval% (catRows 29952 (row 13 48 48 P) 119 14425)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14425n119eq : catRows 29952 (row 13 48 48 P) 119 14425 = block14425n119 := by decide +kernel
def block14306n238 := block14306n119 + (block14425n119 <<< 3564288)
theorem block14306n238eq : catRows 29952 (row 13 48 48 P) 238 14306 = block14306n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 14306 block14306n119 block14425n119 block14306n119eq block14425n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14544n119 := eval% (catRows 29952 (row 13 48 48 P) 119 14544)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14544n119eq : catRows 29952 (row 13 48 48 P) 119 14544 = block14544n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14663n120 := eval% (catRows 29952 (row 13 48 48 P) 120 14663)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14663n120eq : catRows 29952 (row 13 48 48 P) 120 14663 = block14663n120 := by decide +kernel
def block14544n239 := block14544n119 + (block14663n120 <<< 3564288)
theorem block14544n239eq : catRows 29952 (row 13 48 48 P) 239 14544 = block14544n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 14544 block14544n119 block14663n120 block14544n119eq block14663n120eq
def block14306n477 := block14306n238 + (block14544n239 <<< 7128576)
theorem block14306n477eq : catRows 29952 (row 13 48 48 P) 477 14306 = block14306n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 14306 block14306n238 block14544n239 block14306n238eq block14544n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14783n119 := eval% (catRows 29952 (row 13 48 48 P) 119 14783)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14783n119eq : catRows 29952 (row 13 48 48 P) 119 14783 = block14783n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14902n119 := eval% (catRows 29952 (row 13 48 48 P) 119 14902)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14902n119eq : catRows 29952 (row 13 48 48 P) 119 14902 = block14902n119 := by decide +kernel
def block14783n238 := block14783n119 + (block14902n119 <<< 3564288)
theorem block14783n238eq : catRows 29952 (row 13 48 48 P) 238 14783 = block14783n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 14783 block14783n119 block14902n119 block14783n119eq block14902n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15021n119 := eval% (catRows 29952 (row 13 48 48 P) 119 15021)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15021n119eq : catRows 29952 (row 13 48 48 P) 119 15021 = block15021n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15140n120 := eval% (catRows 29952 (row 13 48 48 P) 120 15140)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15140n120eq : catRows 29952 (row 13 48 48 P) 120 15140 = block15140n120 := by decide +kernel
def block15021n239 := block15021n119 + (block15140n120 <<< 3564288)
theorem block15021n239eq : catRows 29952 (row 13 48 48 P) 239 15021 = block15021n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 15021 block15021n119 block15140n120 block15021n119eq block15140n120eq
def block14783n477 := block14783n238 + (block15021n239 <<< 7128576)
theorem block14783n477eq : catRows 29952 (row 13 48 48 P) 477 14783 = block14783n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 14783 block14783n238 block15021n239 block14783n238eq block15021n239eq
def block14306n954 := block14306n477 + (block14783n477 <<< 14287104)
theorem block14306n954eq : catRows 29952 (row 13 48 48 P) 954 14306 = block14306n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 14306 block14306n477 block14783n477 block14306n477eq block14783n477eq
def block13352n1908 := block13352n954 + (block14306n954 <<< 28574208)
theorem block13352n1908eq : catRows 29952 (row 13 48 48 P) 1908 13352 = block13352n1908 :=
  PivotSteps.join 29952 (row 13 48 48 P) 954 954 13352 block13352n954 block14306n954 block13352n954eq block14306n954eq
def block11445n3815 := block11445n1907 + (block13352n1908 <<< 57118464)
theorem block11445n3815eq : catRows 29952 (row 13 48 48 P) 3815 11445 = block11445n3815 :=
  PivotSteps.join 29952 (row 13 48 48 P) 1907 1908 11445 block11445n1907 block13352n1908 block11445n1907eq block13352n1908eq
def block7630n7630 := block7630n3815 + (block11445n3815 <<< 114266880)
theorem block7630n7630eq : catRows 29952 (row 13 48 48 P) 7630 7630 = block7630n7630 :=
  PivotSteps.join 29952 (row 13 48 48 P) 3815 3815 7630 block7630n3815 block11445n3815 block7630n3815eq block11445n3815eq
def block0n15260 := block0n7630 + (block7630n7630 <<< 228533760)
theorem block0n15260eq : catRows 29952 (row 13 48 48 P) 15260 0 = block0n15260 :=
  PivotSteps.join 29952 (row 13 48 48 P) 7630 7630 0 block0n7630 block7630n7630 block0n7630eq block7630n7630eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15260n119 := eval% (catRows 29952 (row 13 48 48 P) 119 15260)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15260n119eq : catRows 29952 (row 13 48 48 P) 119 15260 = block15260n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15379n119 := eval% (catRows 29952 (row 13 48 48 P) 119 15379)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15379n119eq : catRows 29952 (row 13 48 48 P) 119 15379 = block15379n119 := by decide +kernel
def block15260n238 := block15260n119 + (block15379n119 <<< 3564288)
theorem block15260n238eq : catRows 29952 (row 13 48 48 P) 238 15260 = block15260n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 15260 block15260n119 block15379n119 block15260n119eq block15379n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15498n119 := eval% (catRows 29952 (row 13 48 48 P) 119 15498)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15498n119eq : catRows 29952 (row 13 48 48 P) 119 15498 = block15498n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15617n119 := eval% (catRows 29952 (row 13 48 48 P) 119 15617)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15617n119eq : catRows 29952 (row 13 48 48 P) 119 15617 = block15617n119 := by decide +kernel
def block15498n238 := block15498n119 + (block15617n119 <<< 3564288)
theorem block15498n238eq : catRows 29952 (row 13 48 48 P) 238 15498 = block15498n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 15498 block15498n119 block15617n119 block15498n119eq block15617n119eq
def block15260n476 := block15260n238 + (block15498n238 <<< 7128576)
theorem block15260n476eq : catRows 29952 (row 13 48 48 P) 476 15260 = block15260n476 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 238 15260 block15260n238 block15498n238 block15260n238eq block15498n238eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15736n119 := eval% (catRows 29952 (row 13 48 48 P) 119 15736)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15736n119eq : catRows 29952 (row 13 48 48 P) 119 15736 = block15736n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15855n119 := eval% (catRows 29952 (row 13 48 48 P) 119 15855)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15855n119eq : catRows 29952 (row 13 48 48 P) 119 15855 = block15855n119 := by decide +kernel
def block15736n238 := block15736n119 + (block15855n119 <<< 3564288)
theorem block15736n238eq : catRows 29952 (row 13 48 48 P) 238 15736 = block15736n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 15736 block15736n119 block15855n119 block15736n119eq block15855n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15974n119 := eval% (catRows 29952 (row 13 48 48 P) 119 15974)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15974n119eq : catRows 29952 (row 13 48 48 P) 119 15974 = block15974n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16093n120 := eval% (catRows 29952 (row 13 48 48 P) 120 16093)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16093n120eq : catRows 29952 (row 13 48 48 P) 120 16093 = block16093n120 := by decide +kernel
def block15974n239 := block15974n119 + (block16093n120 <<< 3564288)
theorem block15974n239eq : catRows 29952 (row 13 48 48 P) 239 15974 = block15974n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 15974 block15974n119 block16093n120 block15974n119eq block16093n120eq
def block15736n477 := block15736n238 + (block15974n239 <<< 7128576)
theorem block15736n477eq : catRows 29952 (row 13 48 48 P) 477 15736 = block15736n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 15736 block15736n238 block15974n239 block15736n238eq block15974n239eq
def block15260n953 := block15260n476 + (block15736n477 <<< 14257152)
theorem block15260n953eq : catRows 29952 (row 13 48 48 P) 953 15260 = block15260n953 :=
  PivotSteps.join 29952 (row 13 48 48 P) 476 477 15260 block15260n476 block15736n477 block15260n476eq block15736n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16213n119 := eval% (catRows 29952 (row 13 48 48 P) 119 16213)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16213n119eq : catRows 29952 (row 13 48 48 P) 119 16213 = block16213n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16332n119 := eval% (catRows 29952 (row 13 48 48 P) 119 16332)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16332n119eq : catRows 29952 (row 13 48 48 P) 119 16332 = block16332n119 := by decide +kernel
def block16213n238 := block16213n119 + (block16332n119 <<< 3564288)
theorem block16213n238eq : catRows 29952 (row 13 48 48 P) 238 16213 = block16213n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 16213 block16213n119 block16332n119 block16213n119eq block16332n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16451n119 := eval% (catRows 29952 (row 13 48 48 P) 119 16451)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16451n119eq : catRows 29952 (row 13 48 48 P) 119 16451 = block16451n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16570n120 := eval% (catRows 29952 (row 13 48 48 P) 120 16570)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16570n120eq : catRows 29952 (row 13 48 48 P) 120 16570 = block16570n120 := by decide +kernel
def block16451n239 := block16451n119 + (block16570n120 <<< 3564288)
theorem block16451n239eq : catRows 29952 (row 13 48 48 P) 239 16451 = block16451n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 16451 block16451n119 block16570n120 block16451n119eq block16570n120eq
def block16213n477 := block16213n238 + (block16451n239 <<< 7128576)
theorem block16213n477eq : catRows 29952 (row 13 48 48 P) 477 16213 = block16213n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 16213 block16213n238 block16451n239 block16213n238eq block16451n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16690n119 := eval% (catRows 29952 (row 13 48 48 P) 119 16690)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16690n119eq : catRows 29952 (row 13 48 48 P) 119 16690 = block16690n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16809n119 := eval% (catRows 29952 (row 13 48 48 P) 119 16809)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16809n119eq : catRows 29952 (row 13 48 48 P) 119 16809 = block16809n119 := by decide +kernel
def block16690n238 := block16690n119 + (block16809n119 <<< 3564288)
theorem block16690n238eq : catRows 29952 (row 13 48 48 P) 238 16690 = block16690n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 16690 block16690n119 block16809n119 block16690n119eq block16809n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16928n119 := eval% (catRows 29952 (row 13 48 48 P) 119 16928)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16928n119eq : catRows 29952 (row 13 48 48 P) 119 16928 = block16928n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17047n120 := eval% (catRows 29952 (row 13 48 48 P) 120 17047)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17047n120eq : catRows 29952 (row 13 48 48 P) 120 17047 = block17047n120 := by decide +kernel
def block16928n239 := block16928n119 + (block17047n120 <<< 3564288)
theorem block16928n239eq : catRows 29952 (row 13 48 48 P) 239 16928 = block16928n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 16928 block16928n119 block17047n120 block16928n119eq block17047n120eq
def block16690n477 := block16690n238 + (block16928n239 <<< 7128576)
theorem block16690n477eq : catRows 29952 (row 13 48 48 P) 477 16690 = block16690n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 16690 block16690n238 block16928n239 block16690n238eq block16928n239eq
def block16213n954 := block16213n477 + (block16690n477 <<< 14287104)
theorem block16213n954eq : catRows 29952 (row 13 48 48 P) 954 16213 = block16213n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 16213 block16213n477 block16690n477 block16213n477eq block16690n477eq
def block15260n1907 := block15260n953 + (block16213n954 <<< 28544256)
theorem block15260n1907eq : catRows 29952 (row 13 48 48 P) 1907 15260 = block15260n1907 :=
  PivotSteps.join 29952 (row 13 48 48 P) 953 954 15260 block15260n953 block16213n954 block15260n953eq block16213n954eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17167n119 := eval% (catRows 29952 (row 13 48 48 P) 119 17167)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17167n119eq : catRows 29952 (row 13 48 48 P) 119 17167 = block17167n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17286n119 := eval% (catRows 29952 (row 13 48 48 P) 119 17286)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17286n119eq : catRows 29952 (row 13 48 48 P) 119 17286 = block17286n119 := by decide +kernel
def block17167n238 := block17167n119 + (block17286n119 <<< 3564288)
theorem block17167n238eq : catRows 29952 (row 13 48 48 P) 238 17167 = block17167n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 17167 block17167n119 block17286n119 block17167n119eq block17286n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17405n119 := eval% (catRows 29952 (row 13 48 48 P) 119 17405)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17405n119eq : catRows 29952 (row 13 48 48 P) 119 17405 = block17405n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17524n120 := eval% (catRows 29952 (row 13 48 48 P) 120 17524)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17524n120eq : catRows 29952 (row 13 48 48 P) 120 17524 = block17524n120 := by decide +kernel
def block17405n239 := block17405n119 + (block17524n120 <<< 3564288)
theorem block17405n239eq : catRows 29952 (row 13 48 48 P) 239 17405 = block17405n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 17405 block17405n119 block17524n120 block17405n119eq block17524n120eq
def block17167n477 := block17167n238 + (block17405n239 <<< 7128576)
theorem block17167n477eq : catRows 29952 (row 13 48 48 P) 477 17167 = block17167n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 17167 block17167n238 block17405n239 block17167n238eq block17405n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17644n119 := eval% (catRows 29952 (row 13 48 48 P) 119 17644)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17644n119eq : catRows 29952 (row 13 48 48 P) 119 17644 = block17644n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17763n119 := eval% (catRows 29952 (row 13 48 48 P) 119 17763)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17763n119eq : catRows 29952 (row 13 48 48 P) 119 17763 = block17763n119 := by decide +kernel
def block17644n238 := block17644n119 + (block17763n119 <<< 3564288)
theorem block17644n238eq : catRows 29952 (row 13 48 48 P) 238 17644 = block17644n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 17644 block17644n119 block17763n119 block17644n119eq block17763n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17882n119 := eval% (catRows 29952 (row 13 48 48 P) 119 17882)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17882n119eq : catRows 29952 (row 13 48 48 P) 119 17882 = block17882n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18001n120 := eval% (catRows 29952 (row 13 48 48 P) 120 18001)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18001n120eq : catRows 29952 (row 13 48 48 P) 120 18001 = block18001n120 := by decide +kernel
def block17882n239 := block17882n119 + (block18001n120 <<< 3564288)
theorem block17882n239eq : catRows 29952 (row 13 48 48 P) 239 17882 = block17882n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 17882 block17882n119 block18001n120 block17882n119eq block18001n120eq
def block17644n477 := block17644n238 + (block17882n239 <<< 7128576)
theorem block17644n477eq : catRows 29952 (row 13 48 48 P) 477 17644 = block17644n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 17644 block17644n238 block17882n239 block17644n238eq block17882n239eq
def block17167n954 := block17167n477 + (block17644n477 <<< 14287104)
theorem block17167n954eq : catRows 29952 (row 13 48 48 P) 954 17167 = block17167n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 17167 block17167n477 block17644n477 block17167n477eq block17644n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18121n119 := eval% (catRows 29952 (row 13 48 48 P) 119 18121)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18121n119eq : catRows 29952 (row 13 48 48 P) 119 18121 = block18121n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18240n119 := eval% (catRows 29952 (row 13 48 48 P) 119 18240)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18240n119eq : catRows 29952 (row 13 48 48 P) 119 18240 = block18240n119 := by decide +kernel
def block18121n238 := block18121n119 + (block18240n119 <<< 3564288)
theorem block18121n238eq : catRows 29952 (row 13 48 48 P) 238 18121 = block18121n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 18121 block18121n119 block18240n119 block18121n119eq block18240n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18359n119 := eval% (catRows 29952 (row 13 48 48 P) 119 18359)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18359n119eq : catRows 29952 (row 13 48 48 P) 119 18359 = block18359n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18478n120 := eval% (catRows 29952 (row 13 48 48 P) 120 18478)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18478n120eq : catRows 29952 (row 13 48 48 P) 120 18478 = block18478n120 := by decide +kernel
def block18359n239 := block18359n119 + (block18478n120 <<< 3564288)
theorem block18359n239eq : catRows 29952 (row 13 48 48 P) 239 18359 = block18359n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 18359 block18359n119 block18478n120 block18359n119eq block18478n120eq
def block18121n477 := block18121n238 + (block18359n239 <<< 7128576)
theorem block18121n477eq : catRows 29952 (row 13 48 48 P) 477 18121 = block18121n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 18121 block18121n238 block18359n239 block18121n238eq block18359n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18598n119 := eval% (catRows 29952 (row 13 48 48 P) 119 18598)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18598n119eq : catRows 29952 (row 13 48 48 P) 119 18598 = block18598n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18717n119 := eval% (catRows 29952 (row 13 48 48 P) 119 18717)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18717n119eq : catRows 29952 (row 13 48 48 P) 119 18717 = block18717n119 := by decide +kernel
def block18598n238 := block18598n119 + (block18717n119 <<< 3564288)
theorem block18598n238eq : catRows 29952 (row 13 48 48 P) 238 18598 = block18598n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 18598 block18598n119 block18717n119 block18598n119eq block18717n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18836n119 := eval% (catRows 29952 (row 13 48 48 P) 119 18836)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18836n119eq : catRows 29952 (row 13 48 48 P) 119 18836 = block18836n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18955n120 := eval% (catRows 29952 (row 13 48 48 P) 120 18955)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18955n120eq : catRows 29952 (row 13 48 48 P) 120 18955 = block18955n120 := by decide +kernel
def block18836n239 := block18836n119 + (block18955n120 <<< 3564288)
theorem block18836n239eq : catRows 29952 (row 13 48 48 P) 239 18836 = block18836n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 18836 block18836n119 block18955n120 block18836n119eq block18955n120eq
def block18598n477 := block18598n238 + (block18836n239 <<< 7128576)
theorem block18598n477eq : catRows 29952 (row 13 48 48 P) 477 18598 = block18598n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 18598 block18598n238 block18836n239 block18598n238eq block18836n239eq
def block18121n954 := block18121n477 + (block18598n477 <<< 14287104)
theorem block18121n954eq : catRows 29952 (row 13 48 48 P) 954 18121 = block18121n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 18121 block18121n477 block18598n477 block18121n477eq block18598n477eq
def block17167n1908 := block17167n954 + (block18121n954 <<< 28574208)
theorem block17167n1908eq : catRows 29952 (row 13 48 48 P) 1908 17167 = block17167n1908 :=
  PivotSteps.join 29952 (row 13 48 48 P) 954 954 17167 block17167n954 block18121n954 block17167n954eq block18121n954eq
def block15260n3815 := block15260n1907 + (block17167n1908 <<< 57118464)
theorem block15260n3815eq : catRows 29952 (row 13 48 48 P) 3815 15260 = block15260n3815 :=
  PivotSteps.join 29952 (row 13 48 48 P) 1907 1908 15260 block15260n1907 block17167n1908 block15260n1907eq block17167n1908eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19075n119 := eval% (catRows 29952 (row 13 48 48 P) 119 19075)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19075n119eq : catRows 29952 (row 13 48 48 P) 119 19075 = block19075n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19194n119 := eval% (catRows 29952 (row 13 48 48 P) 119 19194)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19194n119eq : catRows 29952 (row 13 48 48 P) 119 19194 = block19194n119 := by decide +kernel
def block19075n238 := block19075n119 + (block19194n119 <<< 3564288)
theorem block19075n238eq : catRows 29952 (row 13 48 48 P) 238 19075 = block19075n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 19075 block19075n119 block19194n119 block19075n119eq block19194n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19313n119 := eval% (catRows 29952 (row 13 48 48 P) 119 19313)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19313n119eq : catRows 29952 (row 13 48 48 P) 119 19313 = block19313n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19432n119 := eval% (catRows 29952 (row 13 48 48 P) 119 19432)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19432n119eq : catRows 29952 (row 13 48 48 P) 119 19432 = block19432n119 := by decide +kernel
def block19313n238 := block19313n119 + (block19432n119 <<< 3564288)
theorem block19313n238eq : catRows 29952 (row 13 48 48 P) 238 19313 = block19313n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 19313 block19313n119 block19432n119 block19313n119eq block19432n119eq
def block19075n476 := block19075n238 + (block19313n238 <<< 7128576)
theorem block19075n476eq : catRows 29952 (row 13 48 48 P) 476 19075 = block19075n476 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 238 19075 block19075n238 block19313n238 block19075n238eq block19313n238eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19551n119 := eval% (catRows 29952 (row 13 48 48 P) 119 19551)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19551n119eq : catRows 29952 (row 13 48 48 P) 119 19551 = block19551n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19670n119 := eval% (catRows 29952 (row 13 48 48 P) 119 19670)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19670n119eq : catRows 29952 (row 13 48 48 P) 119 19670 = block19670n119 := by decide +kernel
def block19551n238 := block19551n119 + (block19670n119 <<< 3564288)
theorem block19551n238eq : catRows 29952 (row 13 48 48 P) 238 19551 = block19551n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 19551 block19551n119 block19670n119 block19551n119eq block19670n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19789n119 := eval% (catRows 29952 (row 13 48 48 P) 119 19789)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19789n119eq : catRows 29952 (row 13 48 48 P) 119 19789 = block19789n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19908n120 := eval% (catRows 29952 (row 13 48 48 P) 120 19908)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19908n120eq : catRows 29952 (row 13 48 48 P) 120 19908 = block19908n120 := by decide +kernel
def block19789n239 := block19789n119 + (block19908n120 <<< 3564288)
theorem block19789n239eq : catRows 29952 (row 13 48 48 P) 239 19789 = block19789n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 19789 block19789n119 block19908n120 block19789n119eq block19908n120eq
def block19551n477 := block19551n238 + (block19789n239 <<< 7128576)
theorem block19551n477eq : catRows 29952 (row 13 48 48 P) 477 19551 = block19551n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 19551 block19551n238 block19789n239 block19551n238eq block19789n239eq
def block19075n953 := block19075n476 + (block19551n477 <<< 14257152)
theorem block19075n953eq : catRows 29952 (row 13 48 48 P) 953 19075 = block19075n953 :=
  PivotSteps.join 29952 (row 13 48 48 P) 476 477 19075 block19075n476 block19551n477 block19075n476eq block19551n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20028n119 := eval% (catRows 29952 (row 13 48 48 P) 119 20028)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20028n119eq : catRows 29952 (row 13 48 48 P) 119 20028 = block20028n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20147n119 := eval% (catRows 29952 (row 13 48 48 P) 119 20147)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20147n119eq : catRows 29952 (row 13 48 48 P) 119 20147 = block20147n119 := by decide +kernel
def block20028n238 := block20028n119 + (block20147n119 <<< 3564288)
theorem block20028n238eq : catRows 29952 (row 13 48 48 P) 238 20028 = block20028n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 20028 block20028n119 block20147n119 block20028n119eq block20147n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20266n119 := eval% (catRows 29952 (row 13 48 48 P) 119 20266)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20266n119eq : catRows 29952 (row 13 48 48 P) 119 20266 = block20266n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20385n120 := eval% (catRows 29952 (row 13 48 48 P) 120 20385)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20385n120eq : catRows 29952 (row 13 48 48 P) 120 20385 = block20385n120 := by decide +kernel
def block20266n239 := block20266n119 + (block20385n120 <<< 3564288)
theorem block20266n239eq : catRows 29952 (row 13 48 48 P) 239 20266 = block20266n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 20266 block20266n119 block20385n120 block20266n119eq block20385n120eq
def block20028n477 := block20028n238 + (block20266n239 <<< 7128576)
theorem block20028n477eq : catRows 29952 (row 13 48 48 P) 477 20028 = block20028n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 20028 block20028n238 block20266n239 block20028n238eq block20266n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20505n119 := eval% (catRows 29952 (row 13 48 48 P) 119 20505)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20505n119eq : catRows 29952 (row 13 48 48 P) 119 20505 = block20505n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20624n119 := eval% (catRows 29952 (row 13 48 48 P) 119 20624)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20624n119eq : catRows 29952 (row 13 48 48 P) 119 20624 = block20624n119 := by decide +kernel
def block20505n238 := block20505n119 + (block20624n119 <<< 3564288)
theorem block20505n238eq : catRows 29952 (row 13 48 48 P) 238 20505 = block20505n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 20505 block20505n119 block20624n119 block20505n119eq block20624n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20743n119 := eval% (catRows 29952 (row 13 48 48 P) 119 20743)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20743n119eq : catRows 29952 (row 13 48 48 P) 119 20743 = block20743n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20862n120 := eval% (catRows 29952 (row 13 48 48 P) 120 20862)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20862n120eq : catRows 29952 (row 13 48 48 P) 120 20862 = block20862n120 := by decide +kernel
def block20743n239 := block20743n119 + (block20862n120 <<< 3564288)
theorem block20743n239eq : catRows 29952 (row 13 48 48 P) 239 20743 = block20743n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 20743 block20743n119 block20862n120 block20743n119eq block20862n120eq
def block20505n477 := block20505n238 + (block20743n239 <<< 7128576)
theorem block20505n477eq : catRows 29952 (row 13 48 48 P) 477 20505 = block20505n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 20505 block20505n238 block20743n239 block20505n238eq block20743n239eq
def block20028n954 := block20028n477 + (block20505n477 <<< 14287104)
theorem block20028n954eq : catRows 29952 (row 13 48 48 P) 954 20028 = block20028n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 20028 block20028n477 block20505n477 block20028n477eq block20505n477eq
def block19075n1907 := block19075n953 + (block20028n954 <<< 28544256)
theorem block19075n1907eq : catRows 29952 (row 13 48 48 P) 1907 19075 = block19075n1907 :=
  PivotSteps.join 29952 (row 13 48 48 P) 953 954 19075 block19075n953 block20028n954 block19075n953eq block20028n954eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20982n119 := eval% (catRows 29952 (row 13 48 48 P) 119 20982)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20982n119eq : catRows 29952 (row 13 48 48 P) 119 20982 = block20982n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21101n119 := eval% (catRows 29952 (row 13 48 48 P) 119 21101)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21101n119eq : catRows 29952 (row 13 48 48 P) 119 21101 = block21101n119 := by decide +kernel
def block20982n238 := block20982n119 + (block21101n119 <<< 3564288)
theorem block20982n238eq : catRows 29952 (row 13 48 48 P) 238 20982 = block20982n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 20982 block20982n119 block21101n119 block20982n119eq block21101n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21220n119 := eval% (catRows 29952 (row 13 48 48 P) 119 21220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21220n119eq : catRows 29952 (row 13 48 48 P) 119 21220 = block21220n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21339n120 := eval% (catRows 29952 (row 13 48 48 P) 120 21339)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21339n120eq : catRows 29952 (row 13 48 48 P) 120 21339 = block21339n120 := by decide +kernel
def block21220n239 := block21220n119 + (block21339n120 <<< 3564288)
theorem block21220n239eq : catRows 29952 (row 13 48 48 P) 239 21220 = block21220n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 21220 block21220n119 block21339n120 block21220n119eq block21339n120eq
def block20982n477 := block20982n238 + (block21220n239 <<< 7128576)
theorem block20982n477eq : catRows 29952 (row 13 48 48 P) 477 20982 = block20982n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 20982 block20982n238 block21220n239 block20982n238eq block21220n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21459n119 := eval% (catRows 29952 (row 13 48 48 P) 119 21459)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21459n119eq : catRows 29952 (row 13 48 48 P) 119 21459 = block21459n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21578n119 := eval% (catRows 29952 (row 13 48 48 P) 119 21578)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21578n119eq : catRows 29952 (row 13 48 48 P) 119 21578 = block21578n119 := by decide +kernel
def block21459n238 := block21459n119 + (block21578n119 <<< 3564288)
theorem block21459n238eq : catRows 29952 (row 13 48 48 P) 238 21459 = block21459n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 21459 block21459n119 block21578n119 block21459n119eq block21578n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21697n119 := eval% (catRows 29952 (row 13 48 48 P) 119 21697)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21697n119eq : catRows 29952 (row 13 48 48 P) 119 21697 = block21697n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21816n120 := eval% (catRows 29952 (row 13 48 48 P) 120 21816)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21816n120eq : catRows 29952 (row 13 48 48 P) 120 21816 = block21816n120 := by decide +kernel
def block21697n239 := block21697n119 + (block21816n120 <<< 3564288)
theorem block21697n239eq : catRows 29952 (row 13 48 48 P) 239 21697 = block21697n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 21697 block21697n119 block21816n120 block21697n119eq block21816n120eq
def block21459n477 := block21459n238 + (block21697n239 <<< 7128576)
theorem block21459n477eq : catRows 29952 (row 13 48 48 P) 477 21459 = block21459n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 21459 block21459n238 block21697n239 block21459n238eq block21697n239eq
def block20982n954 := block20982n477 + (block21459n477 <<< 14287104)
theorem block20982n954eq : catRows 29952 (row 13 48 48 P) 954 20982 = block20982n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 20982 block20982n477 block21459n477 block20982n477eq block21459n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21936n119 := eval% (catRows 29952 (row 13 48 48 P) 119 21936)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21936n119eq : catRows 29952 (row 13 48 48 P) 119 21936 = block21936n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22055n119 := eval% (catRows 29952 (row 13 48 48 P) 119 22055)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22055n119eq : catRows 29952 (row 13 48 48 P) 119 22055 = block22055n119 := by decide +kernel
def block21936n238 := block21936n119 + (block22055n119 <<< 3564288)
theorem block21936n238eq : catRows 29952 (row 13 48 48 P) 238 21936 = block21936n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 21936 block21936n119 block22055n119 block21936n119eq block22055n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22174n119 := eval% (catRows 29952 (row 13 48 48 P) 119 22174)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22174n119eq : catRows 29952 (row 13 48 48 P) 119 22174 = block22174n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22293n120 := eval% (catRows 29952 (row 13 48 48 P) 120 22293)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22293n120eq : catRows 29952 (row 13 48 48 P) 120 22293 = block22293n120 := by decide +kernel
def block22174n239 := block22174n119 + (block22293n120 <<< 3564288)
theorem block22174n239eq : catRows 29952 (row 13 48 48 P) 239 22174 = block22174n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 22174 block22174n119 block22293n120 block22174n119eq block22293n120eq
def block21936n477 := block21936n238 + (block22174n239 <<< 7128576)
theorem block21936n477eq : catRows 29952 (row 13 48 48 P) 477 21936 = block21936n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 21936 block21936n238 block22174n239 block21936n238eq block22174n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22413n119 := eval% (catRows 29952 (row 13 48 48 P) 119 22413)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22413n119eq : catRows 29952 (row 13 48 48 P) 119 22413 = block22413n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22532n119 := eval% (catRows 29952 (row 13 48 48 P) 119 22532)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22532n119eq : catRows 29952 (row 13 48 48 P) 119 22532 = block22532n119 := by decide +kernel
def block22413n238 := block22413n119 + (block22532n119 <<< 3564288)
theorem block22413n238eq : catRows 29952 (row 13 48 48 P) 238 22413 = block22413n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 22413 block22413n119 block22532n119 block22413n119eq block22532n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22651n119 := eval% (catRows 29952 (row 13 48 48 P) 119 22651)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22651n119eq : catRows 29952 (row 13 48 48 P) 119 22651 = block22651n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22770n120 := eval% (catRows 29952 (row 13 48 48 P) 120 22770)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22770n120eq : catRows 29952 (row 13 48 48 P) 120 22770 = block22770n120 := by decide +kernel
def block22651n239 := block22651n119 + (block22770n120 <<< 3564288)
theorem block22651n239eq : catRows 29952 (row 13 48 48 P) 239 22651 = block22651n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 22651 block22651n119 block22770n120 block22651n119eq block22770n120eq
def block22413n477 := block22413n238 + (block22651n239 <<< 7128576)
theorem block22413n477eq : catRows 29952 (row 13 48 48 P) 477 22413 = block22413n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 22413 block22413n238 block22651n239 block22413n238eq block22651n239eq
def block21936n954 := block21936n477 + (block22413n477 <<< 14287104)
theorem block21936n954eq : catRows 29952 (row 13 48 48 P) 954 21936 = block21936n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 21936 block21936n477 block22413n477 block21936n477eq block22413n477eq
def block20982n1908 := block20982n954 + (block21936n954 <<< 28574208)
theorem block20982n1908eq : catRows 29952 (row 13 48 48 P) 1908 20982 = block20982n1908 :=
  PivotSteps.join 29952 (row 13 48 48 P) 954 954 20982 block20982n954 block21936n954 block20982n954eq block21936n954eq
def block19075n3815 := block19075n1907 + (block20982n1908 <<< 57118464)
theorem block19075n3815eq : catRows 29952 (row 13 48 48 P) 3815 19075 = block19075n3815 :=
  PivotSteps.join 29952 (row 13 48 48 P) 1907 1908 19075 block19075n1907 block20982n1908 block19075n1907eq block20982n1908eq
def block15260n7630 := block15260n3815 + (block19075n3815 <<< 114266880)
theorem block15260n7630eq : catRows 29952 (row 13 48 48 P) 7630 15260 = block15260n7630 :=
  PivotSteps.join 29952 (row 13 48 48 P) 3815 3815 15260 block15260n3815 block19075n3815 block15260n3815eq block19075n3815eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22890n119 := eval% (catRows 29952 (row 13 48 48 P) 119 22890)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22890n119eq : catRows 29952 (row 13 48 48 P) 119 22890 = block22890n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23009n119 := eval% (catRows 29952 (row 13 48 48 P) 119 23009)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23009n119eq : catRows 29952 (row 13 48 48 P) 119 23009 = block23009n119 := by decide +kernel
def block22890n238 := block22890n119 + (block23009n119 <<< 3564288)
theorem block22890n238eq : catRows 29952 (row 13 48 48 P) 238 22890 = block22890n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 22890 block22890n119 block23009n119 block22890n119eq block23009n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23128n119 := eval% (catRows 29952 (row 13 48 48 P) 119 23128)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23128n119eq : catRows 29952 (row 13 48 48 P) 119 23128 = block23128n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23247n119 := eval% (catRows 29952 (row 13 48 48 P) 119 23247)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23247n119eq : catRows 29952 (row 13 48 48 P) 119 23247 = block23247n119 := by decide +kernel
def block23128n238 := block23128n119 + (block23247n119 <<< 3564288)
theorem block23128n238eq : catRows 29952 (row 13 48 48 P) 238 23128 = block23128n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 23128 block23128n119 block23247n119 block23128n119eq block23247n119eq
def block22890n476 := block22890n238 + (block23128n238 <<< 7128576)
theorem block22890n476eq : catRows 29952 (row 13 48 48 P) 476 22890 = block22890n476 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 238 22890 block22890n238 block23128n238 block22890n238eq block23128n238eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23366n119 := eval% (catRows 29952 (row 13 48 48 P) 119 23366)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23366n119eq : catRows 29952 (row 13 48 48 P) 119 23366 = block23366n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23485n119 := eval% (catRows 29952 (row 13 48 48 P) 119 23485)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23485n119eq : catRows 29952 (row 13 48 48 P) 119 23485 = block23485n119 := by decide +kernel
def block23366n238 := block23366n119 + (block23485n119 <<< 3564288)
theorem block23366n238eq : catRows 29952 (row 13 48 48 P) 238 23366 = block23366n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 23366 block23366n119 block23485n119 block23366n119eq block23485n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23604n119 := eval% (catRows 29952 (row 13 48 48 P) 119 23604)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23604n119eq : catRows 29952 (row 13 48 48 P) 119 23604 = block23604n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23723n120 := eval% (catRows 29952 (row 13 48 48 P) 120 23723)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23723n120eq : catRows 29952 (row 13 48 48 P) 120 23723 = block23723n120 := by decide +kernel
def block23604n239 := block23604n119 + (block23723n120 <<< 3564288)
theorem block23604n239eq : catRows 29952 (row 13 48 48 P) 239 23604 = block23604n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 23604 block23604n119 block23723n120 block23604n119eq block23723n120eq
def block23366n477 := block23366n238 + (block23604n239 <<< 7128576)
theorem block23366n477eq : catRows 29952 (row 13 48 48 P) 477 23366 = block23366n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 23366 block23366n238 block23604n239 block23366n238eq block23604n239eq
def block22890n953 := block22890n476 + (block23366n477 <<< 14257152)
theorem block22890n953eq : catRows 29952 (row 13 48 48 P) 953 22890 = block22890n953 :=
  PivotSteps.join 29952 (row 13 48 48 P) 476 477 22890 block22890n476 block23366n477 block22890n476eq block23366n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23843n119 := eval% (catRows 29952 (row 13 48 48 P) 119 23843)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23843n119eq : catRows 29952 (row 13 48 48 P) 119 23843 = block23843n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23962n119 := eval% (catRows 29952 (row 13 48 48 P) 119 23962)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23962n119eq : catRows 29952 (row 13 48 48 P) 119 23962 = block23962n119 := by decide +kernel
def block23843n238 := block23843n119 + (block23962n119 <<< 3564288)
theorem block23843n238eq : catRows 29952 (row 13 48 48 P) 238 23843 = block23843n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 23843 block23843n119 block23962n119 block23843n119eq block23962n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24081n119 := eval% (catRows 29952 (row 13 48 48 P) 119 24081)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24081n119eq : catRows 29952 (row 13 48 48 P) 119 24081 = block24081n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24200n120 := eval% (catRows 29952 (row 13 48 48 P) 120 24200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24200n120eq : catRows 29952 (row 13 48 48 P) 120 24200 = block24200n120 := by decide +kernel
def block24081n239 := block24081n119 + (block24200n120 <<< 3564288)
theorem block24081n239eq : catRows 29952 (row 13 48 48 P) 239 24081 = block24081n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 24081 block24081n119 block24200n120 block24081n119eq block24200n120eq
def block23843n477 := block23843n238 + (block24081n239 <<< 7128576)
theorem block23843n477eq : catRows 29952 (row 13 48 48 P) 477 23843 = block23843n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 23843 block23843n238 block24081n239 block23843n238eq block24081n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24320n119 := eval% (catRows 29952 (row 13 48 48 P) 119 24320)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24320n119eq : catRows 29952 (row 13 48 48 P) 119 24320 = block24320n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24439n119 := eval% (catRows 29952 (row 13 48 48 P) 119 24439)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24439n119eq : catRows 29952 (row 13 48 48 P) 119 24439 = block24439n119 := by decide +kernel
def block24320n238 := block24320n119 + (block24439n119 <<< 3564288)
theorem block24320n238eq : catRows 29952 (row 13 48 48 P) 238 24320 = block24320n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 24320 block24320n119 block24439n119 block24320n119eq block24439n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24558n119 := eval% (catRows 29952 (row 13 48 48 P) 119 24558)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24558n119eq : catRows 29952 (row 13 48 48 P) 119 24558 = block24558n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24677n120 := eval% (catRows 29952 (row 13 48 48 P) 120 24677)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24677n120eq : catRows 29952 (row 13 48 48 P) 120 24677 = block24677n120 := by decide +kernel
def block24558n239 := block24558n119 + (block24677n120 <<< 3564288)
theorem block24558n239eq : catRows 29952 (row 13 48 48 P) 239 24558 = block24558n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 24558 block24558n119 block24677n120 block24558n119eq block24677n120eq
def block24320n477 := block24320n238 + (block24558n239 <<< 7128576)
theorem block24320n477eq : catRows 29952 (row 13 48 48 P) 477 24320 = block24320n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 24320 block24320n238 block24558n239 block24320n238eq block24558n239eq
def block23843n954 := block23843n477 + (block24320n477 <<< 14287104)
theorem block23843n954eq : catRows 29952 (row 13 48 48 P) 954 23843 = block23843n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 23843 block23843n477 block24320n477 block23843n477eq block24320n477eq
def block22890n1907 := block22890n953 + (block23843n954 <<< 28544256)
theorem block22890n1907eq : catRows 29952 (row 13 48 48 P) 1907 22890 = block22890n1907 :=
  PivotSteps.join 29952 (row 13 48 48 P) 953 954 22890 block22890n953 block23843n954 block22890n953eq block23843n954eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24797n119 := eval% (catRows 29952 (row 13 48 48 P) 119 24797)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24797n119eq : catRows 29952 (row 13 48 48 P) 119 24797 = block24797n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24916n119 := eval% (catRows 29952 (row 13 48 48 P) 119 24916)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24916n119eq : catRows 29952 (row 13 48 48 P) 119 24916 = block24916n119 := by decide +kernel
def block24797n238 := block24797n119 + (block24916n119 <<< 3564288)
theorem block24797n238eq : catRows 29952 (row 13 48 48 P) 238 24797 = block24797n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 24797 block24797n119 block24916n119 block24797n119eq block24916n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25035n119 := eval% (catRows 29952 (row 13 48 48 P) 119 25035)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25035n119eq : catRows 29952 (row 13 48 48 P) 119 25035 = block25035n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25154n120 := eval% (catRows 29952 (row 13 48 48 P) 120 25154)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25154n120eq : catRows 29952 (row 13 48 48 P) 120 25154 = block25154n120 := by decide +kernel
def block25035n239 := block25035n119 + (block25154n120 <<< 3564288)
theorem block25035n239eq : catRows 29952 (row 13 48 48 P) 239 25035 = block25035n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 25035 block25035n119 block25154n120 block25035n119eq block25154n120eq
def block24797n477 := block24797n238 + (block25035n239 <<< 7128576)
theorem block24797n477eq : catRows 29952 (row 13 48 48 P) 477 24797 = block24797n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 24797 block24797n238 block25035n239 block24797n238eq block25035n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25274n119 := eval% (catRows 29952 (row 13 48 48 P) 119 25274)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25274n119eq : catRows 29952 (row 13 48 48 P) 119 25274 = block25274n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25393n119 := eval% (catRows 29952 (row 13 48 48 P) 119 25393)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25393n119eq : catRows 29952 (row 13 48 48 P) 119 25393 = block25393n119 := by decide +kernel
def block25274n238 := block25274n119 + (block25393n119 <<< 3564288)
theorem block25274n238eq : catRows 29952 (row 13 48 48 P) 238 25274 = block25274n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 25274 block25274n119 block25393n119 block25274n119eq block25393n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25512n119 := eval% (catRows 29952 (row 13 48 48 P) 119 25512)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25512n119eq : catRows 29952 (row 13 48 48 P) 119 25512 = block25512n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25631n120 := eval% (catRows 29952 (row 13 48 48 P) 120 25631)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25631n120eq : catRows 29952 (row 13 48 48 P) 120 25631 = block25631n120 := by decide +kernel
def block25512n239 := block25512n119 + (block25631n120 <<< 3564288)
theorem block25512n239eq : catRows 29952 (row 13 48 48 P) 239 25512 = block25512n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 25512 block25512n119 block25631n120 block25512n119eq block25631n120eq
def block25274n477 := block25274n238 + (block25512n239 <<< 7128576)
theorem block25274n477eq : catRows 29952 (row 13 48 48 P) 477 25274 = block25274n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 25274 block25274n238 block25512n239 block25274n238eq block25512n239eq
def block24797n954 := block24797n477 + (block25274n477 <<< 14287104)
theorem block24797n954eq : catRows 29952 (row 13 48 48 P) 954 24797 = block24797n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 24797 block24797n477 block25274n477 block24797n477eq block25274n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25751n119 := eval% (catRows 29952 (row 13 48 48 P) 119 25751)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25751n119eq : catRows 29952 (row 13 48 48 P) 119 25751 = block25751n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25870n119 := eval% (catRows 29952 (row 13 48 48 P) 119 25870)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25870n119eq : catRows 29952 (row 13 48 48 P) 119 25870 = block25870n119 := by decide +kernel
def block25751n238 := block25751n119 + (block25870n119 <<< 3564288)
theorem block25751n238eq : catRows 29952 (row 13 48 48 P) 238 25751 = block25751n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 25751 block25751n119 block25870n119 block25751n119eq block25870n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block25989n119 := eval% (catRows 29952 (row 13 48 48 P) 119 25989)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25989n119eq : catRows 29952 (row 13 48 48 P) 119 25989 = block25989n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block26108n120 := eval% (catRows 29952 (row 13 48 48 P) 120 26108)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26108n120eq : catRows 29952 (row 13 48 48 P) 120 26108 = block26108n120 := by decide +kernel
def block25989n239 := block25989n119 + (block26108n120 <<< 3564288)
theorem block25989n239eq : catRows 29952 (row 13 48 48 P) 239 25989 = block25989n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 25989 block25989n119 block26108n120 block25989n119eq block26108n120eq
def block25751n477 := block25751n238 + (block25989n239 <<< 7128576)
theorem block25751n477eq : catRows 29952 (row 13 48 48 P) 477 25751 = block25751n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 25751 block25751n238 block25989n239 block25751n238eq block25989n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block26228n119 := eval% (catRows 29952 (row 13 48 48 P) 119 26228)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26228n119eq : catRows 29952 (row 13 48 48 P) 119 26228 = block26228n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block26347n119 := eval% (catRows 29952 (row 13 48 48 P) 119 26347)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26347n119eq : catRows 29952 (row 13 48 48 P) 119 26347 = block26347n119 := by decide +kernel
def block26228n238 := block26228n119 + (block26347n119 <<< 3564288)
theorem block26228n238eq : catRows 29952 (row 13 48 48 P) 238 26228 = block26228n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 26228 block26228n119 block26347n119 block26228n119eq block26347n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block26466n119 := eval% (catRows 29952 (row 13 48 48 P) 119 26466)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26466n119eq : catRows 29952 (row 13 48 48 P) 119 26466 = block26466n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block26585n120 := eval% (catRows 29952 (row 13 48 48 P) 120 26585)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26585n120eq : catRows 29952 (row 13 48 48 P) 120 26585 = block26585n120 := by decide +kernel
def block26466n239 := block26466n119 + (block26585n120 <<< 3564288)
theorem block26466n239eq : catRows 29952 (row 13 48 48 P) 239 26466 = block26466n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 26466 block26466n119 block26585n120 block26466n119eq block26585n120eq
def block26228n477 := block26228n238 + (block26466n239 <<< 7128576)
theorem block26228n477eq : catRows 29952 (row 13 48 48 P) 477 26228 = block26228n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 26228 block26228n238 block26466n239 block26228n238eq block26466n239eq
def block25751n954 := block25751n477 + (block26228n477 <<< 14287104)
theorem block25751n954eq : catRows 29952 (row 13 48 48 P) 954 25751 = block25751n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 25751 block25751n477 block26228n477 block25751n477eq block26228n477eq
def block24797n1908 := block24797n954 + (block25751n954 <<< 28574208)
theorem block24797n1908eq : catRows 29952 (row 13 48 48 P) 1908 24797 = block24797n1908 :=
  PivotSteps.join 29952 (row 13 48 48 P) 954 954 24797 block24797n954 block25751n954 block24797n954eq block25751n954eq
def block22890n3815 := block22890n1907 + (block24797n1908 <<< 57118464)
theorem block22890n3815eq : catRows 29952 (row 13 48 48 P) 3815 22890 = block22890n3815 :=
  PivotSteps.join 29952 (row 13 48 48 P) 1907 1908 22890 block22890n1907 block24797n1908 block22890n1907eq block24797n1908eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block26705n119 := eval% (catRows 29952 (row 13 48 48 P) 119 26705)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26705n119eq : catRows 29952 (row 13 48 48 P) 119 26705 = block26705n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block26824n119 := eval% (catRows 29952 (row 13 48 48 P) 119 26824)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26824n119eq : catRows 29952 (row 13 48 48 P) 119 26824 = block26824n119 := by decide +kernel
def block26705n238 := block26705n119 + (block26824n119 <<< 3564288)
theorem block26705n238eq : catRows 29952 (row 13 48 48 P) 238 26705 = block26705n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 26705 block26705n119 block26824n119 block26705n119eq block26824n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block26943n119 := eval% (catRows 29952 (row 13 48 48 P) 119 26943)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26943n119eq : catRows 29952 (row 13 48 48 P) 119 26943 = block26943n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block27062n119 := eval% (catRows 29952 (row 13 48 48 P) 119 27062)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27062n119eq : catRows 29952 (row 13 48 48 P) 119 27062 = block27062n119 := by decide +kernel
def block26943n238 := block26943n119 + (block27062n119 <<< 3564288)
theorem block26943n238eq : catRows 29952 (row 13 48 48 P) 238 26943 = block26943n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 26943 block26943n119 block27062n119 block26943n119eq block27062n119eq
def block26705n476 := block26705n238 + (block26943n238 <<< 7128576)
theorem block26705n476eq : catRows 29952 (row 13 48 48 P) 476 26705 = block26705n476 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 238 26705 block26705n238 block26943n238 block26705n238eq block26943n238eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block27181n119 := eval% (catRows 29952 (row 13 48 48 P) 119 27181)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27181n119eq : catRows 29952 (row 13 48 48 P) 119 27181 = block27181n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block27300n119 := eval% (catRows 29952 (row 13 48 48 P) 119 27300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27300n119eq : catRows 29952 (row 13 48 48 P) 119 27300 = block27300n119 := by decide +kernel
def block27181n238 := block27181n119 + (block27300n119 <<< 3564288)
theorem block27181n238eq : catRows 29952 (row 13 48 48 P) 238 27181 = block27181n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 27181 block27181n119 block27300n119 block27181n119eq block27300n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block27419n119 := eval% (catRows 29952 (row 13 48 48 P) 119 27419)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27419n119eq : catRows 29952 (row 13 48 48 P) 119 27419 = block27419n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block27538n120 := eval% (catRows 29952 (row 13 48 48 P) 120 27538)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27538n120eq : catRows 29952 (row 13 48 48 P) 120 27538 = block27538n120 := by decide +kernel
def block27419n239 := block27419n119 + (block27538n120 <<< 3564288)
theorem block27419n239eq : catRows 29952 (row 13 48 48 P) 239 27419 = block27419n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 27419 block27419n119 block27538n120 block27419n119eq block27538n120eq
def block27181n477 := block27181n238 + (block27419n239 <<< 7128576)
theorem block27181n477eq : catRows 29952 (row 13 48 48 P) 477 27181 = block27181n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 27181 block27181n238 block27419n239 block27181n238eq block27419n239eq
def block26705n953 := block26705n476 + (block27181n477 <<< 14257152)
theorem block26705n953eq : catRows 29952 (row 13 48 48 P) 953 26705 = block26705n953 :=
  PivotSteps.join 29952 (row 13 48 48 P) 476 477 26705 block26705n476 block27181n477 block26705n476eq block27181n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block27658n119 := eval% (catRows 29952 (row 13 48 48 P) 119 27658)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27658n119eq : catRows 29952 (row 13 48 48 P) 119 27658 = block27658n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block27777n119 := eval% (catRows 29952 (row 13 48 48 P) 119 27777)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27777n119eq : catRows 29952 (row 13 48 48 P) 119 27777 = block27777n119 := by decide +kernel
def block27658n238 := block27658n119 + (block27777n119 <<< 3564288)
theorem block27658n238eq : catRows 29952 (row 13 48 48 P) 238 27658 = block27658n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 27658 block27658n119 block27777n119 block27658n119eq block27777n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block27896n119 := eval% (catRows 29952 (row 13 48 48 P) 119 27896)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27896n119eq : catRows 29952 (row 13 48 48 P) 119 27896 = block27896n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block28015n120 := eval% (catRows 29952 (row 13 48 48 P) 120 28015)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28015n120eq : catRows 29952 (row 13 48 48 P) 120 28015 = block28015n120 := by decide +kernel
def block27896n239 := block27896n119 + (block28015n120 <<< 3564288)
theorem block27896n239eq : catRows 29952 (row 13 48 48 P) 239 27896 = block27896n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 27896 block27896n119 block28015n120 block27896n119eq block28015n120eq
def block27658n477 := block27658n238 + (block27896n239 <<< 7128576)
theorem block27658n477eq : catRows 29952 (row 13 48 48 P) 477 27658 = block27658n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 27658 block27658n238 block27896n239 block27658n238eq block27896n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block28135n119 := eval% (catRows 29952 (row 13 48 48 P) 119 28135)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28135n119eq : catRows 29952 (row 13 48 48 P) 119 28135 = block28135n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block28254n119 := eval% (catRows 29952 (row 13 48 48 P) 119 28254)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28254n119eq : catRows 29952 (row 13 48 48 P) 119 28254 = block28254n119 := by decide +kernel
def block28135n238 := block28135n119 + (block28254n119 <<< 3564288)
theorem block28135n238eq : catRows 29952 (row 13 48 48 P) 238 28135 = block28135n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 28135 block28135n119 block28254n119 block28135n119eq block28254n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block28373n119 := eval% (catRows 29952 (row 13 48 48 P) 119 28373)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28373n119eq : catRows 29952 (row 13 48 48 P) 119 28373 = block28373n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block28492n120 := eval% (catRows 29952 (row 13 48 48 P) 120 28492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28492n120eq : catRows 29952 (row 13 48 48 P) 120 28492 = block28492n120 := by decide +kernel
def block28373n239 := block28373n119 + (block28492n120 <<< 3564288)
theorem block28373n239eq : catRows 29952 (row 13 48 48 P) 239 28373 = block28373n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 28373 block28373n119 block28492n120 block28373n119eq block28492n120eq
def block28135n477 := block28135n238 + (block28373n239 <<< 7128576)
theorem block28135n477eq : catRows 29952 (row 13 48 48 P) 477 28135 = block28135n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 28135 block28135n238 block28373n239 block28135n238eq block28373n239eq
def block27658n954 := block27658n477 + (block28135n477 <<< 14287104)
theorem block27658n954eq : catRows 29952 (row 13 48 48 P) 954 27658 = block27658n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 27658 block27658n477 block28135n477 block27658n477eq block28135n477eq
def block26705n1907 := block26705n953 + (block27658n954 <<< 28544256)
theorem block26705n1907eq : catRows 29952 (row 13 48 48 P) 1907 26705 = block26705n1907 :=
  PivotSteps.join 29952 (row 13 48 48 P) 953 954 26705 block26705n953 block27658n954 block26705n953eq block27658n954eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block28612n119 := eval% (catRows 29952 (row 13 48 48 P) 119 28612)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28612n119eq : catRows 29952 (row 13 48 48 P) 119 28612 = block28612n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block28731n119 := eval% (catRows 29952 (row 13 48 48 P) 119 28731)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28731n119eq : catRows 29952 (row 13 48 48 P) 119 28731 = block28731n119 := by decide +kernel
def block28612n238 := block28612n119 + (block28731n119 <<< 3564288)
theorem block28612n238eq : catRows 29952 (row 13 48 48 P) 238 28612 = block28612n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 28612 block28612n119 block28731n119 block28612n119eq block28731n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block28850n119 := eval% (catRows 29952 (row 13 48 48 P) 119 28850)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28850n119eq : catRows 29952 (row 13 48 48 P) 119 28850 = block28850n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block28969n120 := eval% (catRows 29952 (row 13 48 48 P) 120 28969)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28969n120eq : catRows 29952 (row 13 48 48 P) 120 28969 = block28969n120 := by decide +kernel
def block28850n239 := block28850n119 + (block28969n120 <<< 3564288)
theorem block28850n239eq : catRows 29952 (row 13 48 48 P) 239 28850 = block28850n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 28850 block28850n119 block28969n120 block28850n119eq block28969n120eq
def block28612n477 := block28612n238 + (block28850n239 <<< 7128576)
theorem block28612n477eq : catRows 29952 (row 13 48 48 P) 477 28612 = block28612n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 28612 block28612n238 block28850n239 block28612n238eq block28850n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block29089n119 := eval% (catRows 29952 (row 13 48 48 P) 119 29089)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29089n119eq : catRows 29952 (row 13 48 48 P) 119 29089 = block29089n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block29208n119 := eval% (catRows 29952 (row 13 48 48 P) 119 29208)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29208n119eq : catRows 29952 (row 13 48 48 P) 119 29208 = block29208n119 := by decide +kernel
def block29089n238 := block29089n119 + (block29208n119 <<< 3564288)
theorem block29089n238eq : catRows 29952 (row 13 48 48 P) 238 29089 = block29089n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 29089 block29089n119 block29208n119 block29089n119eq block29208n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block29327n119 := eval% (catRows 29952 (row 13 48 48 P) 119 29327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29327n119eq : catRows 29952 (row 13 48 48 P) 119 29327 = block29327n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block29446n120 := eval% (catRows 29952 (row 13 48 48 P) 120 29446)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29446n120eq : catRows 29952 (row 13 48 48 P) 120 29446 = block29446n120 := by decide +kernel
def block29327n239 := block29327n119 + (block29446n120 <<< 3564288)
theorem block29327n239eq : catRows 29952 (row 13 48 48 P) 239 29327 = block29327n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 29327 block29327n119 block29446n120 block29327n119eq block29446n120eq
def block29089n477 := block29089n238 + (block29327n239 <<< 7128576)
theorem block29089n477eq : catRows 29952 (row 13 48 48 P) 477 29089 = block29089n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 29089 block29089n238 block29327n239 block29089n238eq block29327n239eq
def block28612n954 := block28612n477 + (block29089n477 <<< 14287104)
theorem block28612n954eq : catRows 29952 (row 13 48 48 P) 954 28612 = block28612n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 28612 block28612n477 block29089n477 block28612n477eq block29089n477eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block29566n119 := eval% (catRows 29952 (row 13 48 48 P) 119 29566)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29566n119eq : catRows 29952 (row 13 48 48 P) 119 29566 = block29566n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block29685n119 := eval% (catRows 29952 (row 13 48 48 P) 119 29685)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29685n119eq : catRows 29952 (row 13 48 48 P) 119 29685 = block29685n119 := by decide +kernel
def block29566n238 := block29566n119 + (block29685n119 <<< 3564288)
theorem block29566n238eq : catRows 29952 (row 13 48 48 P) 238 29566 = block29566n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 29566 block29566n119 block29685n119 block29566n119eq block29685n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block29804n119 := eval% (catRows 29952 (row 13 48 48 P) 119 29804)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29804n119eq : catRows 29952 (row 13 48 48 P) 119 29804 = block29804n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block29923n120 := eval% (catRows 29952 (row 13 48 48 P) 120 29923)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29923n120eq : catRows 29952 (row 13 48 48 P) 120 29923 = block29923n120 := by decide +kernel
def block29804n239 := block29804n119 + (block29923n120 <<< 3564288)
theorem block29804n239eq : catRows 29952 (row 13 48 48 P) 239 29804 = block29804n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 29804 block29804n119 block29923n120 block29804n119eq block29923n120eq
def block29566n477 := block29566n238 + (block29804n239 <<< 7128576)
theorem block29566n477eq : catRows 29952 (row 13 48 48 P) 477 29566 = block29566n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 29566 block29566n238 block29804n239 block29566n238eq block29804n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block30043n119 := eval% (catRows 29952 (row 13 48 48 P) 119 30043)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block30043n119eq : catRows 29952 (row 13 48 48 P) 119 30043 = block30043n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block30162n119 := eval% (catRows 29952 (row 13 48 48 P) 119 30162)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block30162n119eq : catRows 29952 (row 13 48 48 P) 119 30162 = block30162n119 := by decide +kernel
def block30043n238 := block30043n119 + (block30162n119 <<< 3564288)
theorem block30043n238eq : catRows 29952 (row 13 48 48 P) 238 30043 = block30043n238 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 119 30043 block30043n119 block30162n119 block30043n119eq block30162n119eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block30281n119 := eval% (catRows 29952 (row 13 48 48 P) 119 30281)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block30281n119eq : catRows 29952 (row 13 48 48 P) 119 30281 = block30281n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block30400n120 := eval% (catRows 29952 (row 13 48 48 P) 120 30400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block30400n120eq : catRows 29952 (row 13 48 48 P) 120 30400 = block30400n120 := by decide +kernel
def block30281n239 := block30281n119 + (block30400n120 <<< 3564288)
theorem block30281n239eq : catRows 29952 (row 13 48 48 P) 239 30281 = block30281n239 :=
  PivotSteps.join 29952 (row 13 48 48 P) 119 120 30281 block30281n119 block30400n120 block30281n119eq block30400n120eq
def block30043n477 := block30043n238 + (block30281n239 <<< 7128576)
theorem block30043n477eq : catRows 29952 (row 13 48 48 P) 477 30043 = block30043n477 :=
  PivotSteps.join 29952 (row 13 48 48 P) 238 239 30043 block30043n238 block30281n239 block30043n238eq block30281n239eq
def block29566n954 := block29566n477 + (block30043n477 <<< 14287104)
theorem block29566n954eq : catRows 29952 (row 13 48 48 P) 954 29566 = block29566n954 :=
  PivotSteps.join 29952 (row 13 48 48 P) 477 477 29566 block29566n477 block30043n477 block29566n477eq block30043n477eq
def block28612n1908 := block28612n954 + (block29566n954 <<< 28574208)
theorem block28612n1908eq : catRows 29952 (row 13 48 48 P) 1908 28612 = block28612n1908 :=
  PivotSteps.join 29952 (row 13 48 48 P) 954 954 28612 block28612n954 block29566n954 block28612n954eq block29566n954eq
def block26705n3815 := block26705n1907 + (block28612n1908 <<< 57118464)
theorem block26705n3815eq : catRows 29952 (row 13 48 48 P) 3815 26705 = block26705n3815 :=
  PivotSteps.join 29952 (row 13 48 48 P) 1907 1908 26705 block26705n1907 block28612n1908 block26705n1907eq block28612n1908eq
def block22890n7630 := block22890n3815 + (block26705n3815 <<< 114266880)
theorem block22890n7630eq : catRows 29952 (row 13 48 48 P) 7630 22890 = block22890n7630 :=
  PivotSteps.join 29952 (row 13 48 48 P) 3815 3815 22890 block22890n3815 block26705n3815 block22890n3815eq block26705n3815eq
def block15260n15260 := block15260n7630 + (block22890n7630 <<< 228533760)
theorem block15260n15260eq : catRows 29952 (row 13 48 48 P) 15260 15260 = block15260n15260 :=
  PivotSteps.join 29952 (row 13 48 48 P) 7630 7630 15260 block15260n7630 block22890n7630 block15260n7630eq block22890n7630eq
def block0n30520 := block0n15260 + (block15260n15260 <<< 457067520)
theorem block0n30520eq : catRows 29952 (row 13 48 48 P) 30520 0 = block0n30520 :=
  PivotSteps.join 29952 (row 13 48 48 P) 15260 15260 0 block0n15260 block15260n15260 block0n15260eq block15260n15260eq
def initialWord := block0n30520
theorem initialEq : catRows 29952 (row 13 48 48 P) 30520 0 = initialWord := block0n30520eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 29952 mask 47 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 29952 mask 47 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 29952 mask 47 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 29952 mask 47 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 29952 mask 47 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 29952 mask 47 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 29952 mask 47 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 29952 mask 47 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 29952 mask 47 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 29952 mask 47 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 29952 mask 47 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 29952 mask 47 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 29952 mask 47 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 29952 mask 47 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 29952 mask 47 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 29952 mask 47 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 29952 mask 47 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 29952 mask 47 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 29952 mask 47 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 29952 mask 47 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 29952 mask 47 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 29952 mask 47 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 29952 mask 47 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 29952 mask 47 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 29952 mask 48 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 29952 mask 48 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 29952 mask 48 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 29952 mask 48 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 29952 mask 48 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 29952 mask 48 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 29952 mask 48 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 29952 mask 48 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 29952 mask 48 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 29952 mask 48 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 29952 mask 48 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 29952 mask 48 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 29952 mask 48 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 29952 mask 48 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 29952 mask 48 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 29952 mask 48 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 29952 mask 48 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 29952 mask 48 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 29952 mask 48 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 29952 mask 48 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 29952 mask 48 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 29952 mask 48 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 29952 mask 48 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 29952 mask 48 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 29952 mask 48 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 29952 mask 48 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 29952 mask 49 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 29952 mask 49 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 29952 mask 49 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 29952 mask 49 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 29952 mask 49 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 29952 mask 49 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 29952 mask 49 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 29952 mask 49 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 29952 mask 49 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 29952 mask 49 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 29952 mask 49 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 29952 mask 49 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 29952 mask 49 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 29952 mask 49 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 29952 mask 49 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 29952 mask 49 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 29952 mask 49 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 29952 mask 49 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 29952 mask 49 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 29952 mask 49 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 29952 mask 49 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 29952 mask 49 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 29952 mask 49 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 29952 mask 49 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 29952 mask 50 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 29952 mask 50 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 29952 mask 50 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 29952 mask 50 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 29952 mask 50 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 29952 mask 50 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 29952 mask 50 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 29952 mask 50 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 29952 mask 50 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 29952 mask 50 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 29952 mask 50 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 29952 mask 50 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 29952 mask 50 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 29952 mask 50 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 29952 mask 50 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 29952 mask 50 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 29952 mask 50 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 29952 mask 50 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 29952 mask 50 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 29952 mask 50 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 29952 mask 50 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 29952 mask 50 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 29952 mask 51 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 29952 mask 51 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 29952 mask 51 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 29952 mask 51 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 29952 mask 51 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 29952 mask 51 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 29952 mask 51 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 29952 mask 51 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 29952 mask 51 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 29952 mask 51 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 29952 mask 51 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 29952 mask 51 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 29952 mask 51 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 29952 mask 51 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 29952 mask 51 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 29952 mask 51 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 29952 mask 51 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 29952 mask 51 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 29952 mask 51 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 29952 mask 51 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 29952 mask 51 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 29952 mask 51 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 29952 mask 52 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 29952 mask 52 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 29952 mask 52 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 29952 mask 52 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 29952 mask 52 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 29952 mask 52 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 29952 mask 52 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 29952 mask 52 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 29952 mask 52 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 29952 mask 52 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 29952 mask 52 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 29952 mask 52 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 29952 mask 52 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 29952 mask 52 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 29952 mask 52 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 29952 mask 52 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 29952 mask 52 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 29952 mask 52 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 29952 mask 52 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 29952 mask 52 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 29952 mask 53 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 29952 mask 53 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 29952 mask 53 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 29952 mask 53 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 29952 mask 53 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 29952 mask 53 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 29952 mask 53 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 29952 mask 53 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 29952 mask 53 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 29952 mask 53 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 29952 mask 53 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 29952 mask 53 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 29952 mask 53 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 29952 mask 53 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 29952 mask 53 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 29952 mask 53 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 29952 mask 53 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 29952 mask 53 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 29952 mask 53 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 29952 mask 53 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 29952 mask 54 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 29952 mask 54 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 29952 mask 54 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 29952 mask 54 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 29952 mask 54 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 29952 mask 54 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 29952 mask 54 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 29952 mask 54 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 29952 mask 54 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 29952 mask 54 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 29952 mask 54 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 29952 mask 54 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 29952 mask 54 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 29952 mask 54 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 29952 mask 54 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 29952 mask 54 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 29952 mask 54 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 29952 mask 54 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 29952 mask 55 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 29952 mask 55 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 29952 mask 55 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 29952 mask 55 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 29952 mask 55 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 29952 mask 55 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 29952 mask 55 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 29952 mask 55 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 29952 mask 55 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 29952 mask 55 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 29952 mask 55 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 29952 mask 55 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 29952 mask 55 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 29952 mask 55 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 29952 mask 55 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 29952 mask 55 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 29952 mask 56 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 29952 mask 56 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 29952 mask 56 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 29952 mask 56 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 29952 mask 56 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 29952 mask 56 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 29952 mask 56 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 29952 mask 56 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 29952 mask 56 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 29952 mask 56 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 29952 mask 56 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 29952 mask 56 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 29952 mask 56 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 29952 mask 56 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 29952 mask 56 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 29952 mask 56 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 29952 mask 57 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 29952 mask 57 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 29952 mask 57 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 29952 mask 57 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 29952 mask 57 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 29952 mask 57 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 29952 mask 57 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 29952 mask 57 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 29952 mask 57 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 29952 mask 57 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 29952 mask 57 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 29952 mask 57 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 29952 mask 57 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 29952 mask 57 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 29952 mask 57 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 29952 mask 57 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 29952 mask 58 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 29952 mask 58 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 29952 mask 58 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 29952 mask 58 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 29952 mask 58 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 29952 mask 58 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 29952 mask 58 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 29952 mask 58 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 29952 mask 58 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 29952 mask 58 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 29952 mask 58 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 29952 mask 58 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 29952 mask 58 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 29952 mask 58 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 29952 mask 59 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 29952 mask 59 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 29952 mask 59 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 29952 mask 59 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 29952 mask 59 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 29952 mask 59 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 29952 mask 59 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 29952 mask 59 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 29952 mask 59 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 29952 mask 59 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 29952 mask 59 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 29952 mask 59 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 29952 mask 59 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 29952 mask 59 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 29952 mask 60 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 29952 mask 60 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 29952 mask 60 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 29952 mask 60 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 29952 mask 60 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 29952 mask 60 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 29952 mask 60 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 29952 mask 60 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 29952 mask 60 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 29952 mask 60 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 29952 mask 60 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 29952 mask 60 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 29952 mask 60 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 29952 mask 60 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 29952 mask 61 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 29952 mask 61 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 29952 mask 61 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 29952 mask 61 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 29952 mask 61 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 29952 mask 61 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 29952 mask 61 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 29952 mask 61 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 29952 mask 61 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 29952 mask 61 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 29952 mask 61 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 29952 mask 61 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 29952 mask 62 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 29952 mask 62 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 29952 mask 62 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 29952 mask 62 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 29952 mask 62 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 29952 mask 62 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 29952 mask 62 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 29952 mask 62 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 29952 mask 62 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 29952 mask 62 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 29952 mask 62 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 29952 mask 62 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 29952 mask 63 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 29952 mask 63 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 29952 mask 63 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 29952 mask 63 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 29952 mask 63 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 29952 mask 63 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 29952 mask 63 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 29952 mask 63 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 29952 mask 63 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 29952 mask 63 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 29952 mask 64 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 29952 mask 64 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 29952 mask 64 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 29952 mask 64 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 29952 mask 64 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 29952 mask 64 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 29952 mask 64 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 29952 mask 64 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 29952 mask 64 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 29952 mask 64 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 29952 mask 64 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 29952 mask 64 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 29952 mask 65 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 29952 mask 65 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 29952 mask 65 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 29952 mask 65 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 29952 mask 65 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 29952 mask 65 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 29952 mask 65 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 29952 mask 65 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 29952 mask 65 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 29952 mask 65 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 29952 mask 66 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 29952 mask 66 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 29952 mask 66 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 29952 mask 66 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 29952 mask 66 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 29952 mask 66 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 29952 mask 66 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 29952 mask 66 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 29952 mask 66 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 29952 mask 66 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 29952 mask 67 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 29952 mask 67 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 29952 mask 67 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 29952 mask 67 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 29952 mask 67 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 29952 mask 67 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 29952 mask 67 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 29952 mask 67 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 29952 mask 67 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 29952 mask 67 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 29952 mask 68 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 29952 mask 68 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 29952 mask 68 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 29952 mask 68 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 29952 mask 68 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 29952 mask 68 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 29952 mask 68 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 29952 mask 68 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 29952 mask 69 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 29952 mask 69 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 29952 mask 69 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 29952 mask 69 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 29952 mask 69 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 29952 mask 69 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 29952 mask 69 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 29952 mask 69 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 29952 mask 70 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 29952 mask 70 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 29952 mask 70 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 29952 mask 70 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 29952 mask 70 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 29952 mask 70 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 29952 mask 70 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 29952 mask 70 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 29952 mask 70 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 29952 mask 70 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 29952 mask 71 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 29952 mask 71 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 29952 mask 71 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 29952 mask 71 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 29952 mask 71 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 29952 mask 71 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 29952 mask 71 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 29952 mask 71 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 29952 mask 72 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 29952 mask 72 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 29952 mask 72 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 29952 mask 72 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 29952 mask 72 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 29952 mask 72 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 29952 mask 73 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 29952 mask 73 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 29952 mask 73 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 29952 mask 73 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 29952 mask 73 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 29952 mask 73 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 29952 mask 73 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 29952 mask 73 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 29952 mask 74 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 29952 mask 74 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 29952 mask 74 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 29952 mask 74 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 29952 mask 74 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 29952 mask 74 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 29952 mask 74 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 29952 mask 74 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 29952 mask 75 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 29952 mask 75 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 29952 mask 75 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 29952 mask 75 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 29952 mask 75 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 29952 mask 75 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 29952 mask 76 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 29952 mask 76 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 29952 mask 76 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 29952 mask 76 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 29952 mask 76 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 29952 mask 76 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 29952 mask 77 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 29952 mask 77 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 29952 mask 77 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 29952 mask 77 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 29952 mask 77 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 29952 mask 77 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 29952 mask 78 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 29952 mask 78 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 29952 mask 78 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 29952 mask 78 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 29952 mask 78 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 29952 mask 78 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 29952 mask 79 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 29952 mask 79 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 29952 mask 79 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 29952 mask 79 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 29952 mask 79 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 29952 mask 79 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 29952 mask 80 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 29952 mask 80 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 29952 mask 80 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 29952 mask 80 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 29952 mask 80 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 29952 mask 80 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 29952 mask 81 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 29952 mask 81 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 29952 mask 81 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 29952 mask 81 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 29952 mask 81 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 29952 mask 81 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 29952 mask 82 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 29952 mask 82 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 29952 mask 82 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 29952 mask 82 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 29952 mask 83 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 29952 mask 83 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 29952 mask 83 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 29952 mask 83 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 29952 mask 83 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 29952 mask 83 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 29952 mask 84 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 29952 mask 84 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 29952 mask 84 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 29952 mask 84 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 29952 mask 85 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 29952 mask 85 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 29952 mask 85 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 29952 mask 85 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 29952 mask 86 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 29952 mask 86 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 29952 mask 86 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 29952 mask 86 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 29952 mask 86 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 29952 mask 86 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 29952 mask 87 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 29952 mask 87 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 29952 mask 87 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 29952 mask 87 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 29952 mask 88 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 29952 mask 88 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 29952 mask 88 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 29952 mask 88 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 29952 mask 89 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 29952 mask 89 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 29952 mask 89 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 29952 mask 89 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 29952 mask 90 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 29952 mask 90 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 29952 mask 90 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 29952 mask 90 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 29952 mask 91 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 29952 mask 91 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 29952 mask 91 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 29952 mask 91 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 29952 mask 92 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 29952 mask 92 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 29952 mask 92 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 29952 mask 92 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 29952 mask 93 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 29952 mask 93 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 29952 mask 94 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 29952 mask 94 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 29952 mask 94 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 29952 mask 94 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 29952 mask 95 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 29952 mask 95 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 29952 mask 95 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 29952 mask 95 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 29952 mask 96 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 29952 mask 96 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 29952 mask 97 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 29952 mask 97 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 29952 mask 97 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 29952 mask 97 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 29952 mask 98 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 29952 mask 98 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 29952 mask 99 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 29952 mask 99 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 29952 mask 99 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 29952 mask 99 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 29952 mask 100 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 29952 mask 100 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 29952 mask 101 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 29952 mask 101 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 29952 mask 101 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 29952 mask 101 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 29952 mask 102 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 29952 mask 102 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 29952 mask 103 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 29952 mask 103 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 29952 mask 104 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 29952 mask 104 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 29952 mask 104 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 29952 mask 104 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 29952 mask 105 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 29952 mask 105 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 29952 mask 106 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 29952 mask 106 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 29952 mask 107 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 29952 mask 107 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 29952 mask 108 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 29952 mask 108 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 29952 mask 109 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 29952 mask 109 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 29952 mask 110 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 29952 mask 110 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 29952 mask 110 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 29952 mask 110 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 29952 mask 111 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 29952 mask 111 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 29952 mask 112 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 29952 mask 112 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 29952 mask 113 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 29952 mask 113 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 29952 mask 114 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 29952 mask 114 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 29952 mask 115 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 29952 mask 115 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 29952 mask 117 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 29952 mask 117 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 29952 mask 118 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 29952 mask 118 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 29952 mask 119 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 29952 mask 119 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 29952 mask 120 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 29952 mask 120 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 29952 mask 121 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 29952 mask 121 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 29952 mask 123 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 29952 mask 123 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 29952 mask 124 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 29952 mask 124 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 29952 mask 125 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 29952 mask 125 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 29952 mask 127 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 29952 mask 127 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 29952 mask 128 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 29952 mask 128 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 29952 mask 129 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 29952 mask 129 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 29952 mask 131 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 29952 mask 131 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 29952 mask 133 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 29952 mask 133 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 29952 mask 134 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 29952 mask 134 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 29952 mask 136 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 29952 mask 136 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 29952 mask 138 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 29952 mask 138 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 29952 mask 140 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 29952 mask 140 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 29952 mask 142 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 29952 mask 142 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 29952 mask 144 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 29952 mask 144 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 29952 mask 146 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 29952 mask 146 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 29952 mask 148 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 29952 mask 148 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 29952 mask 150 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 29952 mask 150 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 29952 mask 153 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 29952 mask 153 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 29952 mask 155 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 29952 mask 155 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 29952 mask 158 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 29952 mask 158 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 29952 mask 161 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 29952 mask 161 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 29952 mask 164 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 29952 mask 164 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 29952 mask 167 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 29952 mask 167 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 29952 mask 170 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 29952 mask 170 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 29952 mask 174 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 29952 mask 174 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 29952 mask 177 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 29952 mask 177 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 29952 mask 181 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 29952 mask 181 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 29952 mask 185 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 29952 mask 185 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 29952 mask 190 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 29952 mask 190 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 29952 mask 195 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 29952 mask 195 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 29952 mask 200 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 29952 mask 200 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 29952 mask 206 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 29952 mask 206 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 29952 mask 212 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 29952 mask 212 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 29952 mask 219 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 29952 mask 219 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 29952 mask 227 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 29952 mask 227 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 29952 mask 235 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 29952 mask 235 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 29952 mask 245 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 29952 mask 245 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 29952 mask 256 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 29952 mask 256 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 29952 mask 268 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 29952 mask 268 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 29952 mask 282 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 29952 mask 282 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 29952 mask 298 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 29952 mask 298 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 29952 mask 318 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 29952 mask 318 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 29952 mask 342 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 29952 mask 342 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 29952 mask 373 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 29952 mask 373 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 29952 mask 413 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 29952 mask 413 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 29952 mask 468 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 29952 mask 468 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 29952 mask 553 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 29952 mask 553 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 29952 mask 703 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 29952 mask 703 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 29952 mask 1071 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 29952 mask 1071 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 29952 mask 270 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 29952 mask 270 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 29952 mask 1 z329 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 48 48 280 P 30515 ops=true :=
  PivotSteps.verify_of_pass 13 48 48 280 P 30515 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 29952 mask 47 30468 z0 z1 step0 (PivotSteps.append 29952 mask 47 30421 z1 z2 step1 (PivotSteps.append 29952 mask 47 30374 z2 z3 step2 (PivotSteps.append 29952 mask 47 30327 z3 z4 step3 (PivotSteps.append 29952 mask 47 30280 z4 z5 step4 (PivotSteps.append 29952 mask 47 30233 z5 z6 step5 (PivotSteps.append 29952 mask 47 30186 z6 z7 step6 (PivotSteps.append 29952 mask 47 30139 z7 z8 step7 (PivotSteps.append 29952 mask 47 30092 z8 z9 step8 (PivotSteps.append 29952 mask 47 30045 z9 z10 step9 (PivotSteps.append 29952 mask 47 29998 z10 z11 step10 (PivotSteps.append 29952 mask 47 29951 z11 z12 step11 (PivotSteps.append 29952 mask 48 29903 z12 z13 step12 (PivotSteps.append 29952 mask 48 29855 z13 z14 step13 (PivotSteps.append 29952 mask 48 29807 z14 z15 step14 (PivotSteps.append 29952 mask 48 29759 z15 z16 step15 (PivotSteps.append 29952 mask 48 29711 z16 z17 step16 (PivotSteps.append 29952 mask 48 29663 z17 z18 step17 (PivotSteps.append 29952 mask 48 29615 z18 z19 step18 (PivotSteps.append 29952 mask 48 29567 z19 z20 step19 (PivotSteps.append 29952 mask 48 29519 z20 z21 step20 (PivotSteps.append 29952 mask 48 29471 z21 z22 step21 (PivotSteps.append 29952 mask 48 29423 z22 z23 step22 (PivotSteps.append 29952 mask 48 29375 z23 z24 step23 (PivotSteps.append 29952 mask 48 29327 z24 z25 step24 (PivotSteps.append 29952 mask 49 29278 z25 z26 step25 (PivotSteps.append 29952 mask 49 29229 z26 z27 step26 (PivotSteps.append 29952 mask 49 29180 z27 z28 step27 (PivotSteps.append 29952 mask 49 29131 z28 z29 step28 (PivotSteps.append 29952 mask 49 29082 z29 z30 step29 (PivotSteps.append 29952 mask 49 29033 z30 z31 step30 (PivotSteps.append 29952 mask 49 28984 z31 z32 step31 (PivotSteps.append 29952 mask 49 28935 z32 z33 step32 (PivotSteps.append 29952 mask 49 28886 z33 z34 step33 (PivotSteps.append 29952 mask 49 28837 z34 z35 step34 (PivotSteps.append 29952 mask 49 28788 z35 z36 step35 (PivotSteps.append 29952 mask 49 28739 z36 z37 step36 (PivotSteps.append 29952 mask 50 28689 z37 z38 step37 (PivotSteps.append 29952 mask 50 28639 z38 z39 step38 (PivotSteps.append 29952 mask 50 28589 z39 z40 step39 (PivotSteps.append 29952 mask 50 28539 z40 z41 step40 (PivotSteps.append 29952 mask 50 28489 z41 z42 step41 (PivotSteps.append 29952 mask 50 28439 z42 z43 step42 (PivotSteps.append 29952 mask 50 28389 z43 z44 step43 (PivotSteps.append 29952 mask 50 28339 z44 z45 step44 (PivotSteps.append 29952 mask 50 28289 z45 z46 step45 (PivotSteps.append 29952 mask 50 28239 z46 z47 step46 (PivotSteps.append 29952 mask 50 28189 z47 z48 step47 (PivotSteps.append 29952 mask 51 28138 z48 z49 step48 (PivotSteps.append 29952 mask 51 28087 z49 z50 step49 (PivotSteps.append 29952 mask 51 28036 z50 z51 step50 (PivotSteps.append 29952 mask 51 27985 z51 z52 step51 (PivotSteps.append 29952 mask 51 27934 z52 z53 step52 (PivotSteps.append 29952 mask 51 27883 z53 z54 step53 (PivotSteps.append 29952 mask 51 27832 z54 z55 step54 (PivotSteps.append 29952 mask 51 27781 z55 z56 step55 (PivotSteps.append 29952 mask 51 27730 z56 z57 step56 (PivotSteps.append 29952 mask 51 27679 z57 z58 step57 (PivotSteps.append 29952 mask 51 27628 z58 z59 step58 (PivotSteps.append 29952 mask 52 27576 z59 z60 step59 (PivotSteps.append 29952 mask 52 27524 z60 z61 step60 (PivotSteps.append 29952 mask 52 27472 z61 z62 step61 (PivotSteps.append 29952 mask 52 27420 z62 z63 step62 (PivotSteps.append 29952 mask 52 27368 z63 z64 step63 (PivotSteps.append 29952 mask 52 27316 z64 z65 step64 (PivotSteps.append 29952 mask 52 27264 z65 z66 step65 (PivotSteps.append 29952 mask 52 27212 z66 z67 step66 (PivotSteps.append 29952 mask 52 27160 z67 z68 step67 (PivotSteps.append 29952 mask 52 27108 z68 z69 step68 (PivotSteps.append 29952 mask 53 27055 z69 z70 step69 (PivotSteps.append 29952 mask 53 27002 z70 z71 step70 (PivotSteps.append 29952 mask 53 26949 z71 z72 step71 (PivotSteps.append 29952 mask 53 26896 z72 z73 step72 (PivotSteps.append 29952 mask 53 26843 z73 z74 step73 (PivotSteps.append 29952 mask 53 26790 z74 z75 step74 (PivotSteps.append 29952 mask 53 26737 z75 z76 step75 (PivotSteps.append 29952 mask 53 26684 z76 z77 step76 (PivotSteps.append 29952 mask 53 26631 z77 z78 step77 (PivotSteps.append 29952 mask 53 26578 z78 z79 step78 (PivotSteps.append 29952 mask 54 26524 z79 z80 step79 (PivotSteps.append 29952 mask 54 26470 z80 z81 step80 (PivotSteps.append 29952 mask 54 26416 z81 z82 step81 (PivotSteps.append 29952 mask 54 26362 z82 z83 step82 (PivotSteps.append 29952 mask 54 26308 z83 z84 step83 (PivotSteps.append 29952 mask 54 26254 z84 z85 step84 (PivotSteps.append 29952 mask 54 26200 z85 z86 step85 (PivotSteps.append 29952 mask 54 26146 z86 z87 step86 (PivotSteps.append 29952 mask 54 26092 z87 z88 step87 (PivotSteps.append 29952 mask 55 26037 z88 z89 step88 (PivotSteps.append 29952 mask 55 25982 z89 z90 step89 (PivotSteps.append 29952 mask 55 25927 z90 z91 step90 (PivotSteps.append 29952 mask 55 25872 z91 z92 step91 (PivotSteps.append 29952 mask 55 25817 z92 z93 step92 (PivotSteps.append 29952 mask 55 25762 z93 z94 step93 (PivotSteps.append 29952 mask 55 25707 z94 z95 step94 (PivotSteps.append 29952 mask 55 25652 z95 z96 step95 (PivotSteps.append 29952 mask 56 25596 z96 z97 step96 (PivotSteps.append 29952 mask 56 25540 z97 z98 step97 (PivotSteps.append 29952 mask 56 25484 z98 z99 step98 (PivotSteps.append 29952 mask 56 25428 z99 z100 step99 (PivotSteps.append 29952 mask 56 25372 z100 z101 step100 (PivotSteps.append 29952 mask 56 25316 z101 z102 step101 (PivotSteps.append 29952 mask 56 25260 z102 z103 step102 (PivotSteps.append 29952 mask 56 25204 z103 z104 step103 (PivotSteps.append 29952 mask 57 25147 z104 z105 step104 (PivotSteps.append 29952 mask 57 25090 z105 z106 step105 (PivotSteps.append 29952 mask 57 25033 z106 z107 step106 (PivotSteps.append 29952 mask 57 24976 z107 z108 step107 (PivotSteps.append 29952 mask 57 24919 z108 z109 step108 (PivotSteps.append 29952 mask 57 24862 z109 z110 step109 (PivotSteps.append 29952 mask 57 24805 z110 z111 step110 (PivotSteps.append 29952 mask 57 24748 z111 z112 step111 (PivotSteps.append 29952 mask 58 24690 z112 z113 step112 (PivotSteps.append 29952 mask 58 24632 z113 z114 step113 (PivotSteps.append 29952 mask 58 24574 z114 z115 step114 (PivotSteps.append 29952 mask 58 24516 z115 z116 step115 (PivotSteps.append 29952 mask 58 24458 z116 z117 step116 (PivotSteps.append 29952 mask 58 24400 z117 z118 step117 (PivotSteps.append 29952 mask 58 24342 z118 z119 step118 (PivotSteps.append 29952 mask 59 24283 z119 z120 step119 (PivotSteps.append 29952 mask 59 24224 z120 z121 step120 (PivotSteps.append 29952 mask 59 24165 z121 z122 step121 (PivotSteps.append 29952 mask 59 24106 z122 z123 step122 (PivotSteps.append 29952 mask 59 24047 z123 z124 step123 (PivotSteps.append 29952 mask 59 23988 z124 z125 step124 (PivotSteps.append 29952 mask 59 23929 z125 z126 step125 (PivotSteps.append 29952 mask 60 23869 z126 z127 step126 (PivotSteps.append 29952 mask 60 23809 z127 z128 step127 (PivotSteps.append 29952 mask 60 23749 z128 z129 step128 (PivotSteps.append 29952 mask 60 23689 z129 z130 step129 (PivotSteps.append 29952 mask 60 23629 z130 z131 step130 (PivotSteps.append 29952 mask 60 23569 z131 z132 step131 (PivotSteps.append 29952 mask 60 23509 z132 z133 step132 (PivotSteps.append 29952 mask 61 23448 z133 z134 step133 (PivotSteps.append 29952 mask 61 23387 z134 z135 step134 (PivotSteps.append 29952 mask 61 23326 z135 z136 step135 (PivotSteps.append 29952 mask 61 23265 z136 z137 step136 (PivotSteps.append 29952 mask 61 23204 z137 z138 step137 (PivotSteps.append 29952 mask 61 23143 z138 z139 step138 (PivotSteps.append 29952 mask 62 23081 z139 z140 step139 (PivotSteps.append 29952 mask 62 23019 z140 z141 step140 (PivotSteps.append 29952 mask 62 22957 z141 z142 step141 (PivotSteps.append 29952 mask 62 22895 z142 z143 step142 (PivotSteps.append 29952 mask 62 22833 z143 z144 step143 (PivotSteps.append 29952 mask 62 22771 z144 z145 step144 (PivotSteps.append 29952 mask 63 22708 z145 z146 step145 (PivotSteps.append 29952 mask 63 22645 z146 z147 step146 (PivotSteps.append 29952 mask 63 22582 z147 z148 step147 (PivotSteps.append 29952 mask 63 22519 z148 z149 step148 (PivotSteps.append 29952 mask 63 22456 z149 z150 step149 (PivotSteps.append 29952 mask 64 22392 z150 z151 step150 (PivotSteps.append 29952 mask 64 22328 z151 z152 step151 (PivotSteps.append 29952 mask 64 22264 z152 z153 step152 (PivotSteps.append 29952 mask 64 22200 z153 z154 step153 (PivotSteps.append 29952 mask 64 22136 z154 z155 step154 (PivotSteps.append 29952 mask 64 22072 z155 z156 step155 (PivotSteps.append 29952 mask 65 22007 z156 z157 step156 (PivotSteps.append 29952 mask 65 21942 z157 z158 step157 (PivotSteps.append 29952 mask 65 21877 z158 z159 step158 (PivotSteps.append 29952 mask 65 21812 z159 z160 step159 (PivotSteps.append 29952 mask 65 21747 z160 z161 step160 (PivotSteps.append 29952 mask 66 21681 z161 z162 step161 (PivotSteps.append 29952 mask 66 21615 z162 z163 step162 (PivotSteps.append 29952 mask 66 21549 z163 z164 step163 (PivotSteps.append 29952 mask 66 21483 z164 z165 step164 (PivotSteps.append 29952 mask 66 21417 z165 z166 step165 (PivotSteps.append 29952 mask 67 21350 z166 z167 step166 (PivotSteps.append 29952 mask 67 21283 z167 z168 step167 (PivotSteps.append 29952 mask 67 21216 z168 z169 step168 (PivotSteps.append 29952 mask 67 21149 z169 z170 step169 (PivotSteps.append 29952 mask 67 21082 z170 z171 step170 (PivotSteps.append 29952 mask 68 21014 z171 z172 step171 (PivotSteps.append 29952 mask 68 20946 z172 z173 step172 (PivotSteps.append 29952 mask 68 20878 z173 z174 step173 (PivotSteps.append 29952 mask 68 20810 z174 z175 step174 (PivotSteps.append 29952 mask 69 20741 z175 z176 step175 (PivotSteps.append 29952 mask 69 20672 z176 z177 step176 (PivotSteps.append 29952 mask 69 20603 z177 z178 step177 (PivotSteps.append 29952 mask 69 20534 z178 z179 step178 (PivotSteps.append 29952 mask 70 20464 z179 z180 step179 (PivotSteps.append 29952 mask 70 20394 z180 z181 step180 (PivotSteps.append 29952 mask 70 20324 z181 z182 step181 (PivotSteps.append 29952 mask 70 20254 z182 z183 step182 (PivotSteps.append 29952 mask 70 20184 z183 z184 step183 (PivotSteps.append 29952 mask 71 20113 z184 z185 step184 (PivotSteps.append 29952 mask 71 20042 z185 z186 step185 (PivotSteps.append 29952 mask 71 19971 z186 z187 step186 (PivotSteps.append 29952 mask 71 19900 z187 z188 step187 (PivotSteps.append 29952 mask 72 19828 z188 z189 step188 (PivotSteps.append 29952 mask 72 19756 z189 z190 step189 (PivotSteps.append 29952 mask 72 19684 z190 z191 step190 (PivotSteps.append 29952 mask 73 19611 z191 z192 step191 (PivotSteps.append 29952 mask 73 19538 z192 z193 step192 (PivotSteps.append 29952 mask 73 19465 z193 z194 step193 (PivotSteps.append 29952 mask 73 19392 z194 z195 step194 (PivotSteps.append 29952 mask 74 19318 z195 z196 step195 (PivotSteps.append 29952 mask 74 19244 z196 z197 step196 (PivotSteps.append 29952 mask 74 19170 z197 z198 step197 (PivotSteps.append 29952 mask 74 19096 z198 z199 step198 (PivotSteps.append 29952 mask 75 19021 z199 z200 step199 (PivotSteps.append 29952 mask 75 18946 z200 z201 step200 (PivotSteps.append 29952 mask 75 18871 z201 z202 step201 (PivotSteps.append 29952 mask 76 18795 z202 z203 step202 (PivotSteps.append 29952 mask 76 18719 z203 z204 step203 (PivotSteps.append 29952 mask 76 18643 z204 z205 step204 (PivotSteps.append 29952 mask 77 18566 z205 z206 step205 (PivotSteps.append 29952 mask 77 18489 z206 z207 step206 (PivotSteps.append 29952 mask 77 18412 z207 z208 step207 (PivotSteps.append 29952 mask 78 18334 z208 z209 step208 (PivotSteps.append 29952 mask 78 18256 z209 z210 step209 (PivotSteps.append 29952 mask 78 18178 z210 z211 step210 (PivotSteps.append 29952 mask 79 18099 z211 z212 step211 (PivotSteps.append 29952 mask 79 18020 z212 z213 step212 (PivotSteps.append 29952 mask 79 17941 z213 z214 step213 (PivotSteps.append 29952 mask 80 17861 z214 z215 step214 (PivotSteps.append 29952 mask 80 17781 z215 z216 step215 (PivotSteps.append 29952 mask 80 17701 z216 z217 step216 (PivotSteps.append 29952 mask 81 17620 z217 z218 step217 (PivotSteps.append 29952 mask 81 17539 z218 z219 step218 (PivotSteps.append 29952 mask 81 17458 z219 z220 step219 (PivotSteps.append 29952 mask 82 17376 z220 z221 step220 (PivotSteps.append 29952 mask 82 17294 z221 z222 step221 (PivotSteps.append 29952 mask 83 17211 z222 z223 step222 (PivotSteps.append 29952 mask 83 17128 z223 z224 step223 (PivotSteps.append 29952 mask 83 17045 z224 z225 step224 (PivotSteps.append 29952 mask 84 16961 z225 z226 step225 (PivotSteps.append 29952 mask 84 16877 z226 z227 step226 (PivotSteps.append 29952 mask 85 16792 z227 z228 step227 (PivotSteps.append 29952 mask 85 16707 z228 z229 step228 (PivotSteps.append 29952 mask 86 16621 z229 z230 step229 (PivotSteps.append 29952 mask 86 16535 z230 z231 step230 (PivotSteps.append 29952 mask 86 16449 z231 z232 step231 (PivotSteps.append 29952 mask 87 16362 z232 z233 step232 (PivotSteps.append 29952 mask 87 16275 z233 z234 step233 (PivotSteps.append 29952 mask 88 16187 z234 z235 step234 (PivotSteps.append 29952 mask 88 16099 z235 z236 step235 (PivotSteps.append 29952 mask 89 16010 z236 z237 step236 (PivotSteps.append 29952 mask 89 15921 z237 z238 step237 (PivotSteps.append 29952 mask 90 15831 z238 z239 step238 (PivotSteps.append 29952 mask 90 15741 z239 z240 step239 (PivotSteps.append 29952 mask 91 15650 z240 z241 step240 (PivotSteps.append 29952 mask 91 15559 z241 z242 step241 (PivotSteps.append 29952 mask 92 15467 z242 z243 step242 (PivotSteps.append 29952 mask 92 15375 z243 z244 step243 (PivotSteps.append 29952 mask 93 15282 z244 z245 step244 (PivotSteps.append 29952 mask 94 15188 z245 z246 step245 (PivotSteps.append 29952 mask 94 15094 z246 z247 step246 (PivotSteps.append 29952 mask 95 14999 z247 z248 step247 (PivotSteps.append 29952 mask 95 14904 z248 z249 step248 (PivotSteps.append 29952 mask 96 14808 z249 z250 step249 (PivotSteps.append 29952 mask 97 14711 z250 z251 step250 (PivotSteps.append 29952 mask 97 14614 z251 z252 step251 (PivotSteps.append 29952 mask 98 14516 z252 z253 step252 (PivotSteps.append 29952 mask 99 14417 z253 z254 step253 (PivotSteps.append 29952 mask 99 14318 z254 z255 step254 (PivotSteps.append 29952 mask 100 14218 z255 z256 step255 (PivotSteps.append 29952 mask 101 14117 z256 z257 step256 (PivotSteps.append 29952 mask 101 14016 z257 z258 step257 (PivotSteps.append 29952 mask 102 13914 z258 z259 step258 (PivotSteps.append 29952 mask 103 13811 z259 z260 step259 (PivotSteps.append 29952 mask 104 13707 z260 z261 step260 (PivotSteps.append 29952 mask 104 13603 z261 z262 step261 (PivotSteps.append 29952 mask 105 13498 z262 z263 step262 (PivotSteps.append 29952 mask 106 13392 z263 z264 step263 (PivotSteps.append 29952 mask 107 13285 z264 z265 step264 (PivotSteps.append 29952 mask 108 13177 z265 z266 step265 (PivotSteps.append 29952 mask 109 13068 z266 z267 step266 (PivotSteps.append 29952 mask 110 12958 z267 z268 step267 (PivotSteps.append 29952 mask 110 12848 z268 z269 step268 (PivotSteps.append 29952 mask 111 12737 z269 z270 step269 (PivotSteps.append 29952 mask 112 12625 z270 z271 step270 (PivotSteps.append 29952 mask 113 12512 z271 z272 step271 (PivotSteps.append 29952 mask 114 12398 z272 z273 step272 (PivotSteps.append 29952 mask 115 12283 z273 z274 step273 (PivotSteps.append 29952 mask 117 12166 z274 z275 step274 (PivotSteps.append 29952 mask 118 12048 z275 z276 step275 (PivotSteps.append 29952 mask 119 11929 z276 z277 step276 (PivotSteps.append 29952 mask 120 11809 z277 z278 step277 (PivotSteps.append 29952 mask 121 11688 z278 z279 step278 (PivotSteps.append 29952 mask 123 11565 z279 z280 step279 (PivotSteps.append 29952 mask 124 11441 z280 z281 step280 (PivotSteps.append 29952 mask 125 11316 z281 z282 step281 (PivotSteps.append 29952 mask 127 11189 z282 z283 step282 (PivotSteps.append 29952 mask 128 11061 z283 z284 step283 (PivotSteps.append 29952 mask 129 10932 z284 z285 step284 (PivotSteps.append 29952 mask 131 10801 z285 z286 step285 (PivotSteps.append 29952 mask 133 10668 z286 z287 step286 (PivotSteps.append 29952 mask 134 10534 z287 z288 step287 (PivotSteps.append 29952 mask 136 10398 z288 z289 step288 (PivotSteps.append 29952 mask 138 10260 z289 z290 step289 (PivotSteps.append 29952 mask 140 10120 z290 z291 step290 (PivotSteps.append 29952 mask 142 9978 z291 z292 step291 (PivotSteps.append 29952 mask 144 9834 z292 z293 step292 (PivotSteps.append 29952 mask 146 9688 z293 z294 step293 (PivotSteps.append 29952 mask 148 9540 z294 z295 step294 (PivotSteps.append 29952 mask 150 9390 z295 z296 step295 (PivotSteps.append 29952 mask 153 9237 z296 z297 step296 (PivotSteps.append 29952 mask 155 9082 z297 z298 step297 (PivotSteps.append 29952 mask 158 8924 z298 z299 step298 (PivotSteps.append 29952 mask 161 8763 z299 z300 step299 (PivotSteps.append 29952 mask 164 8599 z300 z301 step300 (PivotSteps.append 29952 mask 167 8432 z301 z302 step301 (PivotSteps.append 29952 mask 170 8262 z302 z303 step302 (PivotSteps.append 29952 mask 174 8088 z303 z304 step303 (PivotSteps.append 29952 mask 177 7911 z304 z305 step304 (PivotSteps.append 29952 mask 181 7730 z305 z306 step305 (PivotSteps.append 29952 mask 185 7545 z306 z307 step306 (PivotSteps.append 29952 mask 190 7355 z307 z308 step307 (PivotSteps.append 29952 mask 195 7160 z308 z309 step308 (PivotSteps.append 29952 mask 200 6960 z309 z310 step309 (PivotSteps.append 29952 mask 206 6754 z310 z311 step310 (PivotSteps.append 29952 mask 212 6542 z311 z312 step311 (PivotSteps.append 29952 mask 219 6323 z312 z313 step312 (PivotSteps.append 29952 mask 227 6096 z313 z314 step313 (PivotSteps.append 29952 mask 235 5861 z314 z315 step314 (PivotSteps.append 29952 mask 245 5616 z315 z316 step315 (PivotSteps.append 29952 mask 256 5360 z316 z317 step316 (PivotSteps.append 29952 mask 268 5092 z317 z318 step317 (PivotSteps.append 29952 mask 282 4810 z318 z319 step318 (PivotSteps.append 29952 mask 298 4512 z319 z320 step319 (PivotSteps.append 29952 mask 318 4194 z320 z321 step320 (PivotSteps.append 29952 mask 342 3852 z321 z322 step321 (PivotSteps.append 29952 mask 373 3479 z322 z323 step322 (PivotSteps.append 29952 mask 413 3066 z323 z324 step323 (PivotSteps.append 29952 mask 468 2598 z324 z325 step324 (PivotSteps.append 29952 mask 553 2045 z325 z326 step325 (PivotSteps.append 29952 mask 703 1342 z326 z327 step326 (PivotSteps.append 29952 mask 1071 271 z327 z328 step327 (PivotSteps.append 29952 mask 270 1 z328 z329 step328 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex29952

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness29952 : BoundedSquare 13 48 :=
  LiftTwo.bounded 13 48 Ex29952.P 30515 Ex29952.ops (by decide) (by decide) Ex29952.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness29952
