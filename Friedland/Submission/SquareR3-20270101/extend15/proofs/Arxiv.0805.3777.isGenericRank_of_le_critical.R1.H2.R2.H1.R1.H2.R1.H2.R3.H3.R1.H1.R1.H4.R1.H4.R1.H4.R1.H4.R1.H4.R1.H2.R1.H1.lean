import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
namespace Friedland.Binary.Ex21853
def P : Array Point := #[(6918,1827965304449,2047023377717),(3156,264466704160,18119492506),(6210,199248727254,1551944428963),(7293,1831245807039,1644811698537),(3446,257614357410,699645912068),(332,1331596164372,707888428239),(2122,425294690424,1151203570350),(7910,2134431376706,1920487612222),(4189,1577047446059,1323953226586),(3981,1052799113211,342670386172),(3318,1598632253339,836841449533),(7523,136583166620,646748837775),(6421,1494377903609,1553567545805),(6799,1194098758708,1034258427505),(2485,1363332651798,1756926634366),(7929,1834386975518,1134234905634),(3905,151440202787,2013776571468),(2934,155567277178,141903210488),(4780,664203488409,284434598544),(7305,959282208153,657304509519),(7440,133918445670,1666512960003),(1790,1028660286063,987172268573),(4135,1310134155531,1895500469510),(1141,1538031745393,1757331782617),(2309,863237896834,1907604654266),(1145,572086876975,1012135172445),(6192,1990109841343,820203884160),(777,1033934341836,839687579893),(5066,1983580508611,1167806291359),(6549,1253780333559,75172358436),(2053,1534030997811,200033259146),(8088,449565568019,1746671163958),(7453,1687778475961,1141624254507),(4363,1731121147180,1321809885308),(8051,350796615521,171758029533),(5777,355818389266,939511062460),(6638,1165406358386,1661747674841),(4931,258774731696,636540373323),(7391,2025492795910,1982279518961),(1204,1462188604934,917399062727),(2541,26520647770,2138145086058),(810,1496674234742,1857496963340),(5979,1977445486432,2137996237936),(605,1922294701918,1337403719734),(7364,2016524082724,513619627472),(6968,1427266792641,1902031921804),(5604,851937479400,46377312290),(2705,1446706738793,1948441912236),(3868,336085196676,1627793638974),(4586,1518531215096,662206514155),(825,1005075760843,1252012420761),(2899,174983729564,731237335132),(3557,1624940388495,1082613597970),(2591,1194197173233,579218788834),(5005,297559127444,1816526125529),(5247,1676068597666,1697812618950),(7480,1060655614168,843566250924),(1676,1341542593628,845292674724),(7919,1478705176046,356749684921),(4527,1298622880773,2055747376496),(3908,1962572016555,524532848850),(3627,1879622634654,1603255836443),(7089,290430313573,738003975737),(4271,681678394480,2070412723495),(2134,1646638995704,1056716289463),(511,1822846045213,311032366305),(6595,178888964998,1956322517557),(7525,1305676604464,1326557880577),(4495,1534129287864,179173961359),(7504,349328595318,1536196173305),(116,490654555474,1778766605928),(765,986285120368,777331982970),(5896,1560699409522,79075245032),(6883,1481228664657,1024829752308),(3268,1922290573067,1006683138133),(5819,70499338670,219245336936),(6758,1917283137930,1711419437559),(6432,1248554851117,43599792517),(5474,1698308351291,1314399430682),(5123,1561917238114,290414523484),(10,360978170096,711375288474),(5013,139351726564,1538050521216),(4044,1543006630401,1428287696793),(6784,979929802165,426690689951),(7108,1947886094413,1723928636605),(2730,1994957615142,1712731681869),(1999,1329556110252,242624075558),(5983,3244782400,132634073144),(2665,85400593505,1540218736299),(5765,715088787536,1350626289891),(7131,1839586282651,2055710129576),(516,109379469286,1431675230307),(1566,1811656057105,2130837745416),(7513,2142651879910,1570594505425),(4650,914022362334,651211692181),(1817,1203398302301,1867402673733),(1955,2121711354679,2105079904575),(6582,2154497710790,854319604144),(7927,1838604490930,647678238773),(1168,286584073774,1640320541212),(6580,34303137079,2108281483129),(4449,2089079895957,2163293450283),(3670,917742233804,269767973267),(748,5652937772,1892014729658),(660,30981852533,2189512003860),(8137,1660938259979,82416674930),(2622,2151788740956,862352613702),(7169,1485297321620,817953241109),(4162,1346593992338,419861469637),(8176,417031808278,783640277645),(7642,1336245517395,1390665565518),(4009,436580270685,2100562588795),(894,665177278190,1980171654674),(2470,1513031004919,89912089145),(4516,403634649280,560433811699),(2385,1044107325724,59704647051),(5789,2030892199960,1146519113920),(1023,1380388299135,1252698126743),(4485,47594016189,1926601197279),(2726,2006929614177,503438798026),(6673,1758587150553,1705503493809),(7556,256806151445,1944844489149),(4427,566340228392,1382501748968),(1665,1435092113774,1107154074169),(7896,1797533430123,1154051280446),(4942,1420134300385,1114200893171),(4483,250598684535,2080075474549),(4814,343047043070,318314822037),(2357,1869506534815,1960334615236),(3646,90274089347,930143943138),(751,451146213519,188647335671),(4885,569860541952,231652302833),(6537,693887854293,139224118820),(3154,807224081881,910959174710),(2598,1249571079787,342625942559),(4716,1867923587508,2099097746178),(1984,1859901247246,1739593614002),(2379,2116341419178,946811446902),(1507,1338746996220,917776177353),(1552,1089441483656,1091051118735),(6730,1416103793191,1902323832474),(1530,1008899457827,717097371148),(271,956232125244,557154078780),(5020,1917155071414,773431433756),(8039,393152410473,266590035115),(5380,825526404474,1521961404023),(2131,642471811960,756040419544),(3904,300685923424,392336147419),(566,593354126438,1825403896876),(736,740166353030,510990828548),(5561,810845257294,806676491359),(6207,204949394461,1310267896103),(1067,1715144749437,317369887112),(7183,79974602227,5188226183),(1226,592882452168,1448283548543),(7565,327121290184,1609211542195),(317,1284117543015,1984009729210),(6902,791517508024,1641206596023),(658,2174949070423,644275951876),(7358,285823563664,1517708857405),(5729,250368276670,2048805271182),(7562,1608371040815,513698911632),(6795,2054023897277,312927776466),(4429,674517124976,997235535926),(5600,1881966995272,1048454736033),(3206,1604269285034,1556257560947),(6864,661729317351,571055293391),(5778,1835682633690,60688565192),(4298,658540982013,459417701999),(2258,238004417025,735995216001),(4275,1233082535140,2110862052726),(6649,1060464609302,649796906514),(1930,740770209386,1932465245025),(6959,1755958072842,1219590958627),(1763,1786604301413,719990775609),(7333,272058912031,1302165560304),(5567,255460731417,180358354622),(4832,1093926432077,1172966651434),(6761,83436333899,676804594590),(7781,735736071645,825305466863),(3436,1510689252364,325978033319),(4749,343143834207,278939564717),(2255,369022253670,493081101787),(3692,1243937385121,1118048240275),(4036,1771139592602,520734027071),(5409,2181734124632,406969018032),(5253,191722523389,817293877355),(8162,1774104251030,1457796877810),(5737,434155349922,1889984276848),(7512,488551969743,1319122899757),(8049,846371220998,863376686454),(6499,214782084637,1542227927933),(2928,1221462104340,288077248352),(675,637884263847,658934877706),(2657,2024856079454,917193604018),(945,1732970422058,2038996548603),(3985,1570175140878,1297691226269),(4810,479658952170,654648315847),(5163,182205561142,780124828894),(2747,482618308707,545824010541),(6923,2198973687567,1389184885978),(1560,1285315849502,1401745281115),(1991,368409839924,1163716801506),(133,422758875204,824882215260),(5993,250647936492,18934905446),(2221,1804160532109,2114915879404),(960,1876314784359,1983107434896),(5779,63144627032,967744913080),(1807,1159224604088,816919917797),(3048,1655502066825,2092908837093),(6510,445288984918,199590942239),(1397,1091432408986,407808297234),(2725,564349913492,239644215872),(3491,1409639327630,246002714030),(6684,2190614145205,1333837233411),(510,1756418119776,337963246893),(6416,1371021826661,1545310580714),(1199,228261854449,2042025727009),(7007,1005872622113,405439659612),(5716,796192584686,926714960526),(1793,1819117898815,384106297579),(371,228283242869,2109893912393),(6694,1314211416015,749271849677),(4702,1073668763226,1150781101852),(5196,1237587963071,778001403288),(7455,1401902695268,1389260581325),(7672,930633210825,191715758825),(4377,1146230807068,1659933082354),(4933,1492481403952,645119721136),(5576,1953853837829,1825369017107),(607,1831041024578,986549657338),(219,2196869075572,1016269730669),(1020,1398006041995,476774770329),(5202,1922728302086,250390409148),(1545,1190573487055,2155079874300)]
def ops : ℕ := 0x8000ffff00000010003000700060014004800800160034007000a001e0040009000c0022005000a8013002c006400c001b0034005c00e001d003c007c0108020004600980128022fffe009c014002c005600a40168024006000a80178031005c00c801d8033006800d401c0036006e00e801c803c007a00f8021003f008001140208043008c011c022004800960128024804d00980138027805000a40144029805400ac016802b805500b0017402d805c00c1fffc02c805e00be0188033806300c20194032006900cc01ac034006a00d801b8037807000e201d0036807500e601c803b007a00ee01e403e807800f601f803e007f010202080427fff0100020c04380860112022c042808a0110023404700900118024804780950130024404b00930128026404b809a0136027004e80a1013c027c05200a20140028c05380a8014c02a405500a5015602b405600ae017202bc05880b0016402cc05a80b8016802d805dffff016e030805e00ba017a031005f00bf0180030c06080c7018a031806680c80196032406880ce0194034006600cf01aa034c06b80d401ac034806c80d801bc036806e00dd01c2037ffff80e001b6038807180e401ca039807380e801d203b007680eb01d403d807780f001dc03c407980f201ea03e407a00fb01ee03e807f00f801fa03f008080ff02040418080010302080414083810802180428084810b021a043808781100222044c08a0117022dfffc0890115023c047008c8118023a046808d811f024204980900122024604900938129024a04b8094012a025604b0099812d026204c009b812f026404d009b0138026a04e409d013b0279fffc0a0013e028604f409f8142028205180a20147029405140a4014c029a05240a58150029e05380a8815602a605480aa015502b005640ae015702ba056c0b1015e02c205680af816402c005940b3016802c605a40b3816a02de05ac0b6016e02e205b40b80174fffe05c80bb017502e605e00bb817b02f805e80bc817d02fc05fc0c001810308060c0c10185030e06200c4818d031406180c60190032206380c9018b0328063c0cb019a0330066c0ce0197fffe06740c98195033c067c0d00199034206940d101a3034806a00d481a60356069c0d501b0035806b40d901b4037006cc0d701b6035e06c40da81b7037406e40df01bd037606f00e081bf038807240e001c6038607140e101c8039407300e381cd0396073bfff81d1039e07400ea01d703a4074c0ea81dc03bc07580ec81d803b407800ee81df03c2076c0f181e203cc079c0f201e503d807a00f481ee03da07a80f781eb03e607c00fa81f103e407d80fa7fff03ee07e00fe01f903f407ec10081fe03fe07f41010200040a080c1020206040e0838104020904160828106020d041e084010902140422085410b82130430087010d02160432086c10e8223043c087c1110220044208941130224045208a8113822b045008b3fff822d045c08bc1180231046408d81198234046a08e411b823a047808e011d823d047c091011f8240048609081208248048c0928123824904980914125824d049c093c129025004ac0953fff825104a6095412c025704b4096412e025b04bc097412f826204c00984131826804c80994133026704d209b0136826b04d409c4138026e04e409bc13a027504e609d813c027704f209ec13d027d04fe09f013f028005020a0c1410284050a0a18143828afffe0a24145828f05100a30147029005220a3414b0292052e0a4c14c0294052a0a6414d029b053e0a7014e82a005440a7815082a5054c0a8c15382a405520ab815402ab055e0ab415902aa0561fffc15882b4056c0ab015a82b305700aec15d02b705720af015e82be05840afc16002c105860b1416202c705940b1816682c905960b2016602d1059c0b3c16902d305b00b4016a02d505ac0b5c16c82da05b80b6c17102de05ba0b7c17002e105c60b9017302e505d00bcbfff82e705d20ba817602ef05d60bb817802f105da0bcc17a82f805e80bd817c82fc05f40bdc17f82fb05fa0bf8180030206080c041818306060a0c20186030b06140c24183830d061dfffc188030f06220c4818b8313062a0c5818c031406340c6c18e031d06420c7818c8320063e0c88192032606460c94193832a06500cac1978329065a0cb0197033206620cc019a8334066e0ccc19b033b06700ce419e033a067a0d0019f034606820cfffff834306840d101a38349068a0d201a7034a06960d3c1a8834d06a40d401a6035306aa0d581ac035406ae0d641ad035b06ba0d701b1836106be0d901b1036506bc0d801b3836806cc0da81b4ffff06e20db01b7036d06d60dbc1ba837206e80dc01b9837606ee0de41bc037a06f80df41bd838106fc0e081bf838907000e101c2838607060e1c1c5838807140e341c6038f07220e541c8039607280e4c1c7039707240e601cc839a07360e701cf839e073a0e87fff83a2074a0e801d203a3074c0ea81d383a807520eb41d603ab07620ebc1d703b207600ed01dc03b3076a0edc1dc83b607740eec1de03bd07800ef81e083bf07840f181e203c3078a0f27fff83c707940f2c1e403cc079a0f3c1e703d007a40f441eb83dd07a80f4c1ec83d607aa0f781ee03d807b40f6c1f103df07c60f801f083e507c80f981f403e707d80fa41f503ef07dc0fac1f683f007e20fdc1f903f307ea0fd01fb03f907f00fe81fd83fcfffe0ffc200040107fa0ff820304020806101c2028404081810242050408081a102c209840e081e104020a04160822104820b84180832107420d84150834107020f8420083c1084211042608461093fff8425084e10a0214842a085810ac2180431085e10b42170434086a10c821b0433087010e421b843d087c10ec220843a087810fc2200444088411182228443088e1130224044e08961128224844d089e114022b845608a4114c228845408b0116422a845bfffe116822e845c08be118422f046008c4118c232846608d4119c234846808d61190237846c08dc11b423b047208e011cc23c047108f211f023a048108f411ec2418475090411dc23e8480fffe11f82420485090e11fc24304890914122c244048c091c12342478491092412402498494092c125c24a849b0932127c24e049a09301278250049d0942129025184a8094a129825384a2095612a425504ac095c12b425804af096412d025984b5096c12e3fff84b1097212dc25d04bd097c12f025d84bf0980130c26084c20990132826204c7098a131826584c90998133426904d1099c133c26804d309a8135426c04d609ae136426d04dc09bc136c26f84dd09c0138bfff84e709c2138c27204e809ca139827484ea09d613b427604ee09e013bc27b04f109e413d027984f509f013ec27b84fd09f213e827e04fe0a0013fc28085030a08141828285080a04141c284850a0a18142c287050f0a201448288850d0a26145428bffff0a28145828c051a0a3c146428e851c0a3e148429105250a46148029385260a4814a0294852a0a5814c8296852b0a6814cc29885300a6e14d429c052e0a6c14bc29c853d0a7614fbfff853a0a7815082a005470a7e150c2a285410a92152c2a505460a8815302a7054d0aa0153c2a885540aa615482ab05550aae15602ad85590ab415702ae855e0ac015902b0855f0ac615882b505670acc15942b4856c0ad015b42b5856f0ae815b82b805720ae3fffc2bb05730afc15e02ba85770af415ec2bc857f0b0215f42be05800b0416102c385860b0616242c285880b14162c2c6858e0b18163c2c885920b2016502c985980b3616642ce859c0b48167bfff85970b3e16882d085a30b4016942d305a80b56169c2d485ad0b5416b02d705b20b6216cc34a86920d221a4c34a06970d2c1a6034c869b0d3a1a7034f069a0d3e1a8435186a00d481a9835386a20d521aa035286b10d541ab035706ab0d5a1ad02da06b00d5ffffc35906b30d701af435b06b50d6e1ae835d86b90d7c1af036006c10d7e1b1c36186c60d841b2836206c50d921b2036786cc0d9a1b4836586d00da61b5036706d50da21b6036b06d70db5fffc36c86dc0db61b7c36e86de0dcc1b9037106e50dc21b8037386e30dd01ba437706ea0dd61bb037a06ed0dde1bc037a86f20de21bcc37b06f70df01bf037d06fe0e021bec37c87000dfa1bfc38107030e081c1438387060e101c24386070a0e1616dbfff870e0e221c3c38a070d0e261c4038907150e361c6038b87190e341c7038b071d0e3c1c80392071f0e421c8839187260e4a1ca0393872b0e521ca8396072f0e5c1cc039907310e5a1ccc39a07350e6e1ce3fff873c0e6c1ce439d873d0e741cfc3a0073e0e821d0c3a107440e901d143a487460e8e1d343a5074e0e961d403a607540eac1d3c3ab87510ea61d483ac07550eb41d643ae075b0ebc1d803b0875f0eba1d8c3b287660ec81da03b587670b5ffffc3b707620ed81da43b787740ed41db43b807730ee41ddc3bd07750ee21e043bb07780ef21df03bd877d0efe1e083c007840efc1e0c3c307870f0a1e203c687890f181e2c3c5078e0f1e1e47fff87900f241e503cb07950f261e5c3cc079d0f341e783cc879c0f361e803cf87a10f461e903d107a50f4c1ea03d387a90f541eac3d707ac0f601eb43d787b10f661ec83da07b50f6e1ef83db07b80f7a1ef03dc87ba0f761efc3e007c20f8a1f043e185b00f8e1f13fff87c80f921f282da87c60f961f383e687cf0fa21f303e907da0fa01f603e987d60faa1f503eb87d90fb81f6c3ee87e00fc21f8c3f107de0fbe1f943f207e60fce1fa03f487ec0fd7fffc3f507ed0b701fbc3f807f40fdc1fd83fa87f20fe21fcc3fb87f80ff21fec3fd07fc0ffa20003ff87fe100420044018804100a20284038809100c202c407080c101a2048408880f1026205040408101030205440b08171034207040f0819104a206c2dbffff103a208041108281042207c413082910462090413882b105c20a8416882f106020c44160832106620e841b8835106820e041d8839106c20f041f0841107e20f44210844108021144218846fffe2120423884910942134426084b109c2140428884f10ac214c429085710aa216442d085b10b0215042f885e10ba218442e086010c4218c432086610e02194435886810ce21a8436086910da21d0437086f10e421cc43a887110ec21e043d887910ee16e443d087e10f9fffc43e88801104220443f8883110822204438886110a2234445888911182228447088f11222240449089611282254449889a1130225c44c889c1136227444f08a0113e2284452ffff1144228c45388a4115022a445588ad115422bc45608a6116422c445708b5116022cc45a08b6116e22f445c08bc118022e445d88ba1182231045f08c31184231445f88c8118c231c46488ca1196233046788cd119c234046888d211a6235446a08d80b74235846e88dafffe235c46e08d911bc236c47008e111c4237c47188e411d2239447308e811d423ac47708e711d823b447788f111e023c847988f711ea23ec47b08f411f823e047d08f911fa24004817fff11fe241447f090112062418483890c120824204850909121a242c487090f122024444898912122a245848a0918122e246448d091b123e247048e891e124024844918922124824944930929124e24a0496092b125a24a8497092f126224d049985bd126024d7fff8938126e24c849d093d127224d849e093f127624f84a08942128625184a00945128e25104a4094b129e25284a48950129c25344a6095112a4254c4aa095a12aa25584ac095712b62567fff895d12b825784b0095f12c425904b1896512c225984b3896812d425a44b6896c12dc25ac4b8097412de25c84b8897312ee25d84bc097912ea25f04be897b12f426004bf097f1302260c4c10984130e26184c289881314262c4c4898d131c26302de098f13202647fff8997132426504cb09931330266c4ca899c133426744cc899f133c268c4d089a2134026944d209a7135026984d489aa135826ac4d689b0135e26cc4da09b1135c26d44d909b7137026ebfff89b9136c26ec4de09bd137e26f84e009c3138827084e089c8138a27184e589c7139227304e689ce1394274c4e789d213a827404eb89d913aa27684ec09dd13a2276c4eb09e213c0278c4ee09de13be27844f289e413d0279c4f309ec13d216effff89eb13d427bc4f689f113dc27c04f909fa13e627d44fb09f413f227dc4fd89fc140027e04fe8a0113fc27fc5010a03140828185048a05140e28285060a081416283450a8a0e14282844507ffff1430284c5090a101434287050b8a161436287850c8a1d143e28805108a25144428905130a23144e28a45140a2a146028b45160a2b145c28c45178a33146428d851a0a37146a28e051e8a39147628f851d0a3c148029045210a43147e29105228a460b7e291ffff8a481492292c5260a4e149429445298a4d149e29485280a5414aa295852c0a5b14ae296452d0a5f14ba297052f0a6014c229885318a6514c8299c5340a6614e029a85360a6d14d629bffff8a7414d229b85388a7314e429e453a8a7614f629dc53c0a7a14fe29f853e0a83150029f45408a8215082a1c5428a8f150c2a205450a8915162a305470a8d15262a405490a91152a2a5854a0a9715302a6454f8a9a15362a7854e0a9d15442a8455005c01557fffc5518aa4154c16f85540aa5154e2ab05548aaa155a2ab85588ab0155e2ac85598ab4156e2ad855a8aba15722ae055d8abc157e2af45608ac015842af85620ac815862b185628ac7159617045648aca159a2b4ffff8acc159c2b3c5690ad115ac2b5c5680ad515a82b6456d0ad815b62b7456f0adc15be2b8c5708ae015ca2b885720ae915ce2b985750ae815d82bac57a0aed15dc2bbc5780af215e62bd45788af615f02be457b8afa15f62bf02e17fff15fa2bfc57f0b0116002c0c5810b06160e2c105828b0816142c245858b0d16182c385880b0f16222c485898b1516362c5058b0b1716302c6858c8b1c163a2c7c58f0b2216402c905908b25fffe2ca05930b2316522cac5960b2a164e2cb85968b3016682cbc5990b3516622cdc5998b38166c2ce859d8b3916782cf859e8b3f16882d005a08b4216862d185a38b4516962d245a40b4a16982d345a88b4e169e2d485a80b5416a62d585ac8b5516ae1717fff8b5e16b42d605ad8b5c16c02d745af8b6116c42d905b30b6516d22d9c5b40b6316d62da85b60b6e16da2dc05b78b7116e62dc85ba0b7716f22dd45bc0b7616fa2de85be0b7e16fe2dec5c17fff17002e045c20b83170a2e185c38b8917182e205c58b8d17142e405c70b9117262e3c5c90b94172a2e605cc8b96172e2e705ce8b9b17342e845cf0b9f17402e905d18ba2174e2ea05d90ba617542ea45d58bae174a2ebc5d88bad17602ecc5da8bb40b882ed85db8bb817742ee45ddffff17782ef85de8bc017862f085df8bc1178a2f185e20bcb178e2f305e50bcd17902f485e48bce17a22f3c5e80bd517a82f605e98bdb17ae2f705ef0bdd17c02f845ed0be317bffffc5f30be217ca2f905f50be717d02fa45f60beb17da2fc05f70bf117e42fbc5f98bf917e82fd45fb8bf817ec2fe85fe0bfd17fc2fec5ff8c00180230106018c02180a30186038c081812302c6060c10181430346070c111824303c60a85c61831fffc6098c16182e306460a0c1a183a307860f8c211840306c60e0c22184630946120c28185830b86188c2d185230bc6180c32186830dc61a8c33186c30e461d0c38187a30f861e0c3f187631006217fff188231106218c45188c311c6240c4a189631246260c4e18a031346290c4f18a6349862a8d2218a2348c6958d271a4834946948d2a1a5034b86960d301a5a34bc6988d341a6634c869a8d361a6e34e869c0d391a7634f469f8d3c1a8231582e3ffff1a7c35006a10d431a8a35106a60d4e1a8c35206a50d491a96353c6a68d471aa435406a88d531aaa35586aa0d581aae35746ad0d591ab635786af8d621ab835806b08d641ac635946b38d681ad235affff8d6d1acc35c06b50d711ad835b86ba0d6f1ae435d46b98d771af035d86be8d7a1af635e46c18d811afc35f06bf8d801b0436106c28d881b0c362c6c38d891b1436306c68d8e1b1e36406c90d911b2636586cc0d971b2836546cd0d9b18b01723fff8d991b3836746cf0da01b3e36886d08da41b4a36986d18da81b56369c6d50dac1b5c36b46d48daf1b6636c06d88db21b6836d86da8db71b7036e86dd8dbc1b7a36e46e18dc21b8036fc6e0ffff1b7c37106e38dc61b9237206e28dcb1b9437346e70dcc1b9e37486e80dd11ba637506ea8dd61bb0375c6ec8ddb1bb4377c6ee8ddc1bbc37846f18de01bc437906f38de61bd837a06f50de51bd637a46f68dee1be237cc6f80df61bea37bc6f90c570b93fffc6fa0df81bee37e46fd0dff1bf637f06ff0e001bfa38087008e031c0a38107038e0a1c12382c7040e061c18383c7070e0d1c2638407088e141c2a38587090e181c34385c70c8e1b1c383877fff8e221c46387870f8e201c4838847130e251c50389c7148e2a1c5638b07170e2f1c6638c47168e301c6838d471c0e321c6c38e471b8e3c1c7638f471f0e3a1c8c390471f8e401c8439207248e441c94390c7258e451c98391c7268e4e1c9e394062d85ca1ca2394ffff8e561caa394872a0e581cb4396472b8e5d1cb8396c72f0e621cc039847318e5f1cd039907338e6a1cca39b47330e6b1cd239b07378e6e1ce039c47398e721cf039d073a8e791cec39dc73d7fff1cf839f473f0e7f1cf63a047410e801d083a0c7430e881d0a3a1c7450e891d163a307470e8d1d203a3c7490e931d283a5474b0e9a1d223a5c74c0e9d1d323a6c74e0e9e1d3e3a887518ea01d423a907548ea81d4a3a9c7530eaa1d5631702e70eadfffe3ab07578eae1d623ad87580eb21d683ae47598eb51d703afc75d0ebb1d783af475b8ebe1d823b0c7628ec01d843b187638eca1d903b107670ecd1d923b307658ed11d9e3b487680ed31dae3b5076d7fff1daa3b6076c8edb1db83b7476b0ede1dc03b7c7718ee21dca3b847720ee71dcc3bac7740eed1ddc3ba87748eef1dd83bc07788ef31de43bd077d0ef61dea3be077e0ef71df63be477f8f001dfa3bf87808f041e063c087828f0718b2172c7837fff1e143c207848f0c1e1a3c3c7890f0b1e203c3878a8f111e263c5078b8f1a1e2c3c6078c8f1b1e383c787900f211e3e3c747918f221e4a3c987920f271e503ca87948f2c1e563cb47970f2f1e61fffc7988f321e663cd079b0f371e6a3ce079d0f3b1e723cf879e8f3f1e803d087a08f461e863d1079e0f451e8e3d207a50f4c1e923d2c7a68f4f1ea23d4c7a70f501ea43d587aa0f551eb03d687ae0f591eae3d747ad8f5e1ebe3d807b08c5a0b99fffc7b18f621ec83d947b30f671ed23da87b90f681ed63db07b70f6d1ee03dc47bc0f6f1ee83dd87b98f751eee3de47bd0f7b1efa3df07bf0f7f1f023e0c7c30f821f003e107c28f871f163e23fff8f891f1a3e307c70f8f1f143e447c98f901f283e487ca8f961f343e5c7cc0f9d1f3c3e6c7cc8fa01f483e887ce0f9f1f423e987d18fa91f4a3ea87d58fa71f583ea07d68faf1f5c3ec87db8fb01f623ecc7da8fb41f723ed87dd0fb81f763ef062e85cdfffe3ef47df8fc01f883f087e08fbe1f8c3f0c7e28fc81f8e3f247e50fcd1f9e3f2c7e60fce1fa03f4c7e88fd41fac3f487ec0fd51fba3f647eb8fda1fb63f787ee0fe41fc03f7c7f18fe11fc5fffc7f30fe91fce3fb87f50fe51fd83fb47f40feb1fde3fc47f90ff31fe83fdc7fb0ff91ff43fc07fa8ffb1ff83fe08018ffe1ffe40048020ffd2000400880290062012401c804100b201a40308079010201c402880a90122022404c80a1016202e31782e9101bfffe406080d101e2038406480f901d204040848121022204640948131028204e40a8814902b205840b48171030206240dc8191033205e40d081c903a206a40d881c103e207640f081f9040fffe410481e9042208641108229047208c4120824904b209a413c828904a20984138828105220a6415082a905820b2416c82b105720ba417c82d106020b84190832906120c64178833106720d041ac831106a20d241b0836906e20de41c0838907418c8174c8397fff20e641d483b107720f241e083d107b20f841f483f908020fc42048411084210642288431087210a4220844908c211a4238845908f2122424084990972124425084a90962134426084c909bfffe427884e109d2140427c85110a3214e429485410a12148429885490aa215842ac85810ad216442d885710af217042d085890b3216a42e485b90ba217842ec85e90c0218842f886110bf218a430486190c6218e432c86410ca219843388648c5f0baa433c866ffff21a0434c86890d621a4435086a90d721b0436486d10db21b8437886f90e321ca437487010e421c4438487490ea21d0439887390eb21da43b887810ec21de43c487990f221e843d7fff90f621f043dc87c90fb21f443f087f110021fa43fc880910222064410883110a220e4414884110922164434889110c221c44448899114222e444088791152234445888c111b2232448488e111d223c448089111232248447c8941125224c449c63105cffffe44a88959129225c44b4896112f226044cc8991135226e44d089b1131227244e089d113b227c44f089f9141227a45008a21142228a451c8a41146228645248a6114a229a452c8a7914e22a245408aa1153fffe45488ab915522b045688ac915b22ba45708b1115622bc45848b1916022c8457c8b4116622ce45948b7916922d445ac8b7116d22e845b08b8117222ec45e08bd917922e645c48bb917d22f445d48be117e22fe46108c01182230231802e81183fffe461c6309185231246208c3118b231446308c6918e232046488c8918f2326465c8cc9198232846548cb119b233846748cd11a1234446788d0119f234846948d411a3234c46a48d391ac2357fffc63311aa235c46b48d911af236646c48d811b4236c46d48db91b8237646e48dd11bc237a46fc8df11c1238047108e191c2239447148e311c8238e472c8e491d1239a47308e791ce23a0474c8e911d523ac47508eb91d823b447648ed91dc18c61753fff91dd0ba2477c8ef11e323c047848f211e223cc47a08f491e523ce47ac8f711ec23d447c88f791ed23e647d08fb11f023ee47c48fa91f823f447f08fe9200240247ec8ff91fe23f2481890105d7240bfffc90592032408481c904920d241e4830904120e2424482890812112426485490a1216242e486c90e1219243a486090d121f243c488c9101221244848889129226244e48a0914922a245648b8916922c246248bc9199232246a48c091d0c650bb3fffc91a1238246e48e491e1236247648f8921123f248849009219245248c492092492472494492c926124d249e494492d1253249c4960928125224aa495092d925624b2495c92e925c24be49789309260fffe4988933126424c64994934126e24ce49a4938126b24d849bc939127424da49d4938927824e649d893d127724f249ec93e127e24fe49f4940928325004a249439288250c4a14942128225184a2c945128e251a4a3c948929325204a6063405dafffe4a5894a9292252e4a7494a129925344a6c94e12a0253c4a94950929f25484a8895192a6254e4aa095512ab25524ab095792ad255c4ac495812b225664ad095b12b525724ae896012be257ffffc96112bd25824b0c96292c4258e4b1896412cd25964b2496512cc25a04b3c96a92ce25a24b5096c12d225a64b5896b92db25b24b6896e12df25ba4b7897012e427724b9c9d993b427704ed897093b7276a4ee89de13bb277c4ef49e193c125c631ac2ef13c5fffe4efc9e013c2278c4f109e393c927904f309e513cf279a4f2c9e813d1279c4f489ea93d827a64f589ee13d427ae4f649ee93db27c04f7c9ef13e127ca4f989f213e327c44f9c9f493e827da4fa89f5ffff27de4fb89f613f327e04fc89fa93f827f84fc49fa13f627f64fdc9fc93fd27f44ff8a0093ff28005010a011407280a5020a0494062814502ca06140d28225038a08140f282c5048a099414282e5060a0c94152838506ca0d12e618d4176ca10941ffffe5080a0e941e28445090a129423284e50a8a159426285c50a0a169432285e50c0a149435286250d0a1b9433287250e0a1f1436287650e8a1f944128785100a211443287a5114a227fff288e5118a25944828925138a27944a28a25134a29945628985148a2a145928a05168a2c145728b65178a2e145d28c25180a31946428ce51a4a32946828cc51a8a2f946c28dc51aca38146228da51c8a37947128e651d8a3a147528ee51e49740c670bac51eca3d7fff28fa51e0a3e147f29025200a41148329085218a42948729105224a48948b29145230a47148d291e5254a4814922930524ca4a1496292e5264a4d149b29385274a4f14a22940527ffff94a129465290a5294a8294c52a8a5594a9295a52bca5614ae296852c4a5814b6296452cca5d14b5296e52e0a5d94b9297e5304a5e14bd297c5308a6214c72980530ca6314c929905330a6694c5299c532ca6514d2299e5354a6894d829a64ba463605dcfffe535ca6a14d929ac5368a6e94e129b65380a6f94dc29bc5388a7314e329ca5390a7394e829d253aca7514ec29da53bca7714f029e653c4a7b14f529e853dca7914f829fc53eca7e94fc2a01fffca7d14ff2a045404a8195062a105410a8295072a125430a85150f2a1a542ca8715102a225448a8995142a2a5458a8c95182a36545ca8d151d2a3c547ca9315202a425470a9215232a4a549ca9515282a5a54a4a95952c2a5c54bca98953225d431b42ee95302a67fffca9a95342a6c54e0a9d153c2a6e54e4a9d953d2a7c54fcaa295402a845510aa495432a82551caa615462a945520aa6954e2aa0553caa915542aaa554caa895592aae5558aac155b2abc556bfff955c2aba557cab015612ac4558cab415642ace5598ab4956d2ad65594ab5156c2ae055bcab9956e2aea55d8ab915712aee55e0abd15792b0055ecabe157d2b0855f8ac2957f2b025608ac415832b0e563cac515862b185624ac692ed18e01780ac71590fffe562cac915952b265658aca15912b2e5660acc959a2b36568cace159f2b405678ad215a12b4a5688ad395a82b4c56a4ad515ab2b5856bcad815b32b5a56b8ad915b52b6e56e0ada15b92b77fffcad895b62b7456f8ade95bf2b785700ae415c32b825708ae295c42b9a5728ae495c72b965730ae795ce2ba05744ae915d32ba85758aeb95db2bb25770aea95da2bc05760aee95df2bbc5798af115e12bc85794af195e82bd257ac9788c730bc2579caf87fff2bd457b0af895ed2bdc57c8af995f82be857d4afc95f62bf457f4afb95fe2bf85800aff96022c02580cb0216052c12581cb0315fb2c145820b05960c2c1c5834b0796102c22584ffff96142c245858b0d16192c2a585cb0d961c2c425874b0f96232c405888b0f16242c505898b14962c2c4a58acb13962d2c5458c0b17962e2c6a58ccb1b16312c6858e0b1b96322c7858e8b1c96432c7658f4b1f163f2c8a5908b2416402c884bac63485d82c93fffcb23164a2c98591cb25964e2c9a593cb2816522ca25954b2c16562cb2594cb2d16542cb8595cb2f965e2cb65974b3096622cc0598cb3316652cce59a4b35966c2cdc5990b34166f2cda59cbfff96702cea59c4b3c96762ce659dcb3a16782cf459f4b3e167f2cfc59ecb4096802d085a08b4496872d145a0cb4296862d1a5a2cb44168e2d205a44b46168f2d245a54b4a169a2d2c5a60b4b969b2d325a70b4f169f2d3a5a84b5016a225d831bc2ef96a5fffe5aa4b5196a42d545a9cb5416ab2d585ab4b5716a62d5e5ac0b5896b22d685ad8b5d16b72d665ae0b5a96b92d7a5aecb5f16bf2d825b08b6196c42d8e5b14b6016c62d905b28b6496cb2d985b34b6716d2fffe5b3cb6b96d02da25b50b6996d62db45b6cb6c96d52dba5b60b7116de2dcc5ba0b6f96e32dc05b90b7096dc2dce5ba4b7516ed2dd65bb0b7716f22de25bbcb7816f32de85bdcb7a96f92dec5be0b7e96fb2df45bf0b7f92f018e4178bfff96fe2e005c08b8217052e025c1cb8197082e0c5c2cb85170c2e225c34b8817092e1e5c48b8997152e2c5c5cb8a17192e305c68b8f971d2e365c78b9097202e465c94b92171c2e4c5ca4b911728fffe5ca8b93972d2e565cc0b9797322e585cc4b9a17382e665cb8b9a973a2e785ce4b9b173f2e7a5cf8b9d97422e825d0cba297402e885d1cba317492e985d20ba5174f2e9a5d2cba897572eb25d38ba917532ea85d54ba817562eb85d609770c6e0bc65d6c977975afffe5d90bae97612ebc5d7cbb197652ec45d98bb4976b2ece5db0bb717722ee05da8bb6976f2ee85dd4bb417712eee5de0bbc97732eec5decbbe977a2ef85e08bbf177f2f025e00bc192f22f0bfffcbc217872f0c5e28bc617882f165e34bc717942f205e44bc797922f2c5e4cbcb97952f385e64bcc179d2f345e6cbcf17a22f3e5e80bd217a12f465e94bd317a72f505ea4bd597aa2f5e5eb0bd697b42f605ec4bd717b62f664bcc63885e5fffe5edcbdc97b52f705ee8bdd97bd2f805ef0be097be2f7e5f0cbe117c42f905f1cbe297c62f925f28be697cc2f965f38be797d02fa65f44be917d52fb05f58beb97d42fb85f74bec97da2fbc5f7cbf097e5fffe5f90bf117e62fc65fa4bf017e82fd45fb4bf397ec2fe05fb8bf597f12fe65fbcbf917f82fe85fd4bfb97f62ff25fe8bfd97fd2ffc5ff0c0197ff30026014c001802300c601cc04180b30146034c04980c30246038c07981125ee31d02f31810fffe605cc0a981330306050c0d981c302c6064c10981d303c6080c129823303e6088c131828304e6068c149824305860acc151830305e60b8c189832306660d0c1a983a307a60d8c1b983bfffe60e0c1c983c308060f8c1f984330826110c211845308c611cc24184f3092612cc26184a30a86138c26985030a2614cc2c185a30a46154c2d985730b26170c2e985e30c06184c34186230d2617cc31986430ca6198c33986b30d461b4c3712f818ec17bffff986c30e261ccc37987230e061d0c3b187530ee61e0c3c987a310261ecc3e187d3108620cc3f188831046200c431887310a6224c45988c311c6228c46989231266240c479891312e6254c4b7fff3128626cc4e989831326270c4d189e313e6280c5098a4314a6298c5198aa314462a4c5598ad314e62b8c5798b0316462b0c5a98b4317062fcc5898b7316662ecc5c98bc318062f4c5b18ba317c630cc6098c53184631cc6218c63196633097a8c770bdbfffcc6498cf31906328c6818da319a6348c6a98d431a6636cc6b18d731b06380c6e18df31ba6364c6f18e131c4638cc7298e731cc63acc7518e831c863a4c7718ec31de63b4c7818f131e463ccc7b7fff31e863dcc7f18f531f063f0c7f990332006404c7e990432046414c8319093210641cc85190c32166434c8719113220643cc89191532266450c8b191732366460c8c991a32386474c8f191f32426494c901927324c64a8c94992832564bd063f85ee325bfffcc96192f326064b8c991933326864d8c989937327064fcc9a993b327864e8c9c993d34886914d231a4734906924d259a4a34986948d269a4e349e6940d289a5434b06970d2b1a5534ae697bfff9a5334b4696cd2e9a6034b2697cd319a6534c26988d331a6434ce69a4d361a7034de69a0d351a6e34e269acd369a7234e669d8d3a1a7534ee69e8d3d9a7834f869e4d3e9a7e350269fcd439a8235006a0cd429a8435106a24d45993e25f632002f87fff35146a18d461a92351c6a34d479a9035226a50d4a9a9735306a64d499a9635386a6cd4f1a9d35346a84d4f9aa035466a90d511aa535506a98d549aaa354e6ab8d569aab355e6ac0d589ab2fffe6ab0d599ab435706ad4d5b1ab735746ae4d5d9abc35846af4d5f1ac0358c6afcd609ac335886b1cd629acd35906b24d659ace35946b44d679acc35a06b54d691ad335a86b5cd6b1ad935b46b60d6d9adf35bc6b74d6e1ae035c26b88ca112fd190217c8d71ffff35cc6b9cd721ae535d06bb4d749aec35d46bbcd789aeb35e06bd0d771af535e46bccd7b9af635f46be4d7c1afc35f66bf4d7f9afe36006c08d819b0436106c04d859b05360c6c24d839b0d36146c33fff9b0e361e6c40d889b1336246c50d8a9b1b362c6c5cd8e1b18363a6c64d8f1b1a36406c7cd911b2136486c8cd931b25364e6ca0d959b2a365a6cb0d949b2e365e6cc4d981b3336646cd4d9b1b3736726cd0d9e1b3e3674650097d0c7e0be26cecd9fffff36706cf4da09b4036846d14da41b43368c6d1cda51b4436926d38da59b4c36a26d34da79b5036a66d48daa1b5636aa6d5cdac1b5936b46d74dad9b5e36b86d7cdb09b6236c66d80db27fff36cc6d94db39b6836d26dbcdb51b6d36e06dc8db59b6e36d86dd0dba9b7136ec6ddcdbc1b7b36e66de4dbd1b7c36fc6dfcdbe9b8237026e00dc19b84370a6e1cdc31b8837166e38dc69b9137146e40dc61b9337126e50dca9b8f329c4be464105f332823210dc91b963735fffcdcc1b9d37326e5cdcd9b9c373e6e90dd01b9e37426e98dd19ba537446ea0dd39baa37566ea4dd61bae37606eb4dd79bb137646ed0dd99bb5376e6ed8ddc1bb93775fffcddd8c8b329e6efcdde1bbe37806f08dde9bc437826f0cde31bc737926f14de59bc837946f38de69bcf37986f44de81bd237aa6f4cdea1bd637b26f6cdeb9bd837b86f68dee9bde37be6f90df31be537d06f84df11be037c66fa4df3995225f8320c2fc1bebfffe6fb4df61bef37d46fc8df71bf137ec6fccdfc1bf037ea6fdcdfa1bf937f86fe8dfe9c0337fc7000dff9bfb38047004e029c07380c7028e021c083818702ce049c0d381c7040e079c113825fffce099c15382c7050e0b9c183832706ce0f1c1a3838707ce0e9c2038427090e111c27384a70a4e159c283854708ce131c2d385870bce171c34386070c4e191c33386a70dce1b1c38387270e8e1e1c3b387a70f8e211c3f38827100ca892ff190c17d7fff9c4338887120e239c49388a7118e251c4c389a7138e279c4b38a27140e291c5338aa7150e2c1c5638ae7164e2d1c5e38b67170e2e9c6138c07188e2f9c6438ca718ce331c6738d471a0e34ffff38d671b4e371c6c38e671c0e379c7138ea71d0e391c7638f471e0e3b9c7b38f271f0e3f1c7d38fe7200e409c8339087208e431c8539107228e439c8b39127230e4a1c8d39247240e471c913926723ce4b1c953930726ce4c9c97393865549810c880bec726bfff9c9e394072749801c9f39427288e539ca6394872a0e549caa39467294e571cab395872b4e579cb1396672c0e5a1cb5396472dce5b1cb8397272e8e5e1cbd397672f8e5f9cc13980730ffff9305398a731ce631cc439907324e611cd23994732ce669ccc399e7338e699cd139aa7340e6b9cd939b07350e6d9cdc39ba737ce6b1cde39c07368e709ce239c67394e721ce739cc73a8e749cec39d073ace771ced39e073c4e779cf232a84bd864285f425fdfffce799cf439ea73d8e7b9cf839f273ece819cfa39fe73f0e801cfe3a0273f4e811d053a0e7410e831d0a3a187420e871d093a167440e869d0f3a247444e8a1d193a36744ce8a9d173a34745bfff9d1c3a304c1ce8e9d233a3c7480e8f9d223a427494e921d273a5074a4e931d2a3a5674b4e961d2f3a6874c0e971d313a6474cce9a9d363a6e74e0e9c9d3a3a7a74ecea09d3c3a7e74f8ea01d423a88750cea29d473a907524ea619582602321c2fb9d46261ffffcca81d4d3a94752cea71d503aa47544ea79d533ab07550eaf1d553aac756ceac9d573ab47570eb01d5d3ac4757ceb09d633ac8759ceb29d663ad075aceb49d6d3ad475b0eb79d71fffe4c0ceb919533adc75d8eb81d733aea75d0ebc9d773af075f4ebd9d7c3af475f8ebf9d813b04760cec29d843b007620ec39d863b127628ec59d8c3b1c763cec81d8d3b22764ceca9d943b307648ecc9d973b2c7670ecf1d9a3b36768ccab1304191417e49881959fffe7674ecf9da23b487694ed01da63b4276a8ed39dab3b5276b0ed69dae3b5e76c0ed41db23b6676c4edb9db43b6a76e8ee01db63b7076e4edf9dbd3b7676f0ee09dbe3b84771cee1ffff3b884c48cae1dc63b8a7720ee51dcb3b9a7724ee61dcf3ba27738eeb1dd03ba67748eea9dd73ba87760eed1ddd3bb2776ceee1dde3bc2777cef01de23bca7790ef19de63bd077a8ef71de73bd677b0ef49ded3be477bcef99df63be2655c9888c8d0bf9fffcefa1df53be077dcefc1dfa3bf677f4efc9dfe3bfe77f0f001e033c027814f011e043c0c781cf041e0a3c18782cf069e093c1c7840f089e123c2c783cf0a1e133c327854f0b9e183c34786cf101e1d3c3dfffcf0e1e1f3c44788cf109e243c4c7894f139e2b3c5878a0f169e293c5c78c4f181e2a3c6478d4f179e333c6c78d0f1c9e373c7478ecf1c1e3c3c7c78f4f209e3f3c807914f221e423c867918f249e4a3c9e791cf259e4c32bc4c4c64605fafffe7940f299e4d3c907938f291e553ca87958f289e573cb07964f2d9e5f3cb47970f2e9e5e3cc27980f319e653cc47990f341e663cce79acf351e6f3cd279b0f371e703cda79c4f391e743ce679d4f3b7fff3cee79e0f3d9e793cf87a04f3f1e7a3cfa79fcf401e833d0c7a08f421e853d147a20f459e8e3d127a3cf439e8d3d187a40f489e923d267a50f4a9e973d3a7a58f4c9e983d387a68f4d9e9f3d407a78f509ea33d4a7a88f52195a262a32243011314fffe7a9cf549ea83d547ab8f531eac3d5a7ac0f5a1eb13d567abcf591eb33d707ad4f5b9eb63d727ae8f5d9ebc3d7a7af8f5f9ec03d867b08f631ec13d8a7b20f659ec93d887b28f639ecdfffe7b38f661ecf3da07b4895d9ed13da87b4cf6a9ed63dae7b60f6c9eda3db87b6cf6e9edf3dc07b78f721ee13dcc7b94f711ee83dc67ba4f739eea3dd67bb0f769eee3de87bd4f781ef13de47bd8f779ef33df07be4f7d9ef73df87be8cad9316191c17effff9eff3dfa7bf8f811f043e147c1cf809f033e107c18f829f093e007c2cf861f0d3e1e7c38f891f163e207c44f8a1f133e2a7c60f8b9f1a3e327c84f8e1f1f3e367c74f911f1e3e487c8cf901f25fffe7c98f951f2b3e4e7cb0f979f283e5a7cc0f949f2e3e667cc4f991f353e687cd8f9d1f3b3e707cdcf9e1f393e7a7cf8f9f9f403e847d04fa19f473e887d24fa29f463e947d20fa59f4d3e9c7d3cfa81f523e987d4cfaa9f513eac658498b8c8f0c01fffcfaa1f573eb07d6cfad1f593eba7d78fb01f5c3ec47d84fb19f643ecc7db8fb39f683ed67da4fb61f6a3eca7dc4fb81f6d3ede7dccfb91f743ef47dd8fba9f783ef67df0fbb9f7f3ef27dfbfff9f7d3f027e14fc01f883f047e0cfc49f863f0e7e28fc71f843f1a7e48fc81f8f3f227e4cfca1f963f2a7e60fcc9f973f367e68fce1f9d3f447e7cfd01fa13f467e78fd21fa73f4a7ea0fd51fa63f567ea4fd79fac3f5c7edcfd91fad32ba4c706498607fffe6580fd81fb63f627ed0fdc1fbc3f767ee4fdd1fbd3f7e7ef8fe09fc03f847f0cfe51fc53f887f18fe39fc83f927f30fe79fcb3f9a7f74fe91fce3fa67f40fe89fd43faa7f58feb9fdb3fc47f7cff07fff32be7f84ff19fe63fd07f90ff29fe73fd47fa4ff59fec3fdc7fc0ff79fed3fe67fc4ff91ff43fea7fd8ffb9ffb3ff47fe0ffe1ff940007ff4fff20053ffe8019000a00940148009004200b40188039006a01041ae80550091962263432442ff7fff402c8045007a01441bc806106ca0d641b0835506d20db41ba837d07020e241ca837107320e441c68385073a0eb41d083a507520ed41d883b907920f041e283cd077a0f441ea83e107ba0f941edfffd07da0fa41f883f9080a0fd41fe8409080210642068411082a108420e8429084a10f421684390892110421a84450862114422a845908c2113422e846d08e2119423a846908f211f424084850932124424a8489093a12a4246804ccb19319192017fd0941964425684a50962130425e84b7fffa131426484b9099a138426884d509ba139427484d909e213b427a84fd0a1a13e428285010a12144428a85190a3a1484292852d0a62150429a85290a89965429c85710a7ffff42a685490ac215642a885650aba15a42b685790aaa15d42be85810b0a16242c685950b2216742cc85a90b4216942d685b10b7a16e42e085c50b6a17542e885c90b9a17742f285d90bc217a42f685f90bea17f402e65a09830c750bc885f10c17fff430286010c2a184430e86190c1a188431686250c5218f431886410c6a18e432686450c92195433086590cca194432e866d0cd219f433c86710d1a1a0434286750d121a54348869bfffa1a8434e86a50d521ad435686b90d621b0435e86c50d921b3436a86d10dca1b7436c86e10dda1ba437e86f50de21c4438687010e121be438a871d0e0a1c6439287210e521cb439a87310e721cf43a4874d0ea21d143aa87590e8201932ce4c746490601fffe65990eca1d843be875d0ed21db43ba87810ef21e243b887850f1a1e443ca87990f3a1e943d487a10f5a1ec43da87bd0f8a1ee43e487c10fb21f443e687e10fba1f943ea87e90fda1fd43f865a50ffa1fefffe8809100a203440a8811100220644148821104a20744168835106220e4420883d10a22154426884910da211442c885d10e22184432886910ea220443c8885112a226443e888d113a222444888a1114a22f446488a900d996b26363250301a230fffe88ad116a22c446288b9119a234446a88ed11b2239447088dd11e223a447c88fd120a23d4488890d1212240448a89191252248448e892d126a24c44a089491272249449e894d128a25a44adfffd12a225544b0897512ca25c44bc896d12ba26044c2898d131225f44c88995133226944ce89a9134226b44da89b9136227144e089bd139a27444e489d513b227844ee89e913ca27c44f689f513f228044fe8a051412283450e8068cb7131e192a17f4cb7a01cfffe65b5142228545128a19144228a45168a31146a28e45228a4d147a29045248a5114ca29645308a6914aa297453a8a6d14e229e45408a7d15122a145468a9515222a6455a8aa5153a2a8fffe65d100fa2ab45548ac115618f945688ab9157a2b245628ad5159a2b6456e8ae115ca2bb45788af515f22ba45888b01160a2bf458c8b1d16122c545908b0d164a2ca45968b31166a2d0459c8b3d168a2d245a68b5916ba2d5403a65b098c0c960c0bfffd16a22d845b28b6916f22e845ba8b7116da2e145be8b9917022e345ca8b8917222e745dc8ba9174a2ec45d68bc9176a2f145e68bd917822ef45e88bd517c22f945ee8bed17ea2fe45f48bf117fffff46008c0d181230146088c15183230746108c25185a30a46188c35188231246268c3d18ba31146328c51187231846348c6d18b2315463c8c7118ea31f46408ca1191232146468c91192a32746528c99195a33046548cb1197a01e32ee4c7c64b86160c088cb7fff9322465c8cc5199a33646648cd119ba335467c8ce119d233946808cf519da33f46828d091a1a33c468a8d1d1a2234b468c8d211a5234c46928d3d1a8235246a28d4d1aa234d469c4c811aaffff0c0c8d611ab235746b28d751ada35a46b88d791b0a35f46c08d8d1b2236846cc8d891b2a36a46ce8dad1b8a36e46d28db11b6a36f46ea8dc91ba237346e08de91bb237746f08df11bca37d46fc8ded1c0238147048dfd010196a264632643042024fffe4c851c3238947068e211c22385470e8e2d1c5239147188e411c6a38e471e8e4d1c9239547288e591cba39847348e6d1cca39c47468e751cf23a047428e891cfa3a4474a8eb51d323a7264dfffd010a3a947548ea11d723ac47648ebd1d5a3b047628ecd1dd23b547688ed91dba3b8477a8ee51dda3bc477e8f011df23c247868f051e223c5478e8f191e523cc47928f391e423cd479e8f451e823cb47a48f511ec23d347aa8098cbc1324193a1833fffa3d747bc8f591eca3da47ba8f7d1f023dc47b68f851f123e447c68f951f3a3ea47cc8fa11f5a3e947da8fb91f623ef47e28fc11f923f347f28fd51fa23f647f48fed1fc23f747f88ff51ff2400fffe900d20323ff480a9009200a4044810901d204a40a4818902d206a410481e904d20724114824905120b24154834905d20da4194830907520e24204846907920fa421485290892132424484a909d214242a485690b12172430404465e89938ca70c2e90b5218a42ffffe800d219a432486a90e121a2437487490ed21e243e488290f521b2439487e9109224a440488691112252446488a911d224244b489c913122a244f48a09159226a45548a2914922ba453fffe916122ca00448b6917122ea45a48d0917d230a46448bc9181234a46248c69195235246b48cc919d238a46d48d891c1237a46e48e491cd23aa47648e891dd23d247948fc91e123da48248f891f52402481490891fd242a02332e04ca864c061b32f9fffd012a48649069221243a48949149235245a48f49189241249248e4922925124b2493492a925d24da49c4930927d24ca49d494a927924d24a04942928d253a4a2494892a525424a64955fffd257a02832f692b5255a4b1495c92c125924b3496892b125d24b6496a92dd25c24b9497692f125ea4c04984930525f24bf498c930d263a4c4498a932526624ca499a9321265a4cf49a8935526824d2499c9345269a4d749b093650151979265c32c030fa4dafffe936d26e24d649be937526f24e249c09385271a4e649c893b5273a4e949d4939527424eb49dc93cd277a4ec49e493d9278a4f449ea93e127ba4f049f493ed27ca4fc49fa93fd27f25004a03fffd28325024a0a941d281a5084a129429287a50b4a18943528725104a08944528925134a28945528b25184a38946928ca51e4a2e946d28fa5214a3a948d29225204a4c94a129125294a4e94ad292a52a4a5894c5296a52e4a5e80d4cbe9338195018612997fff406494c1299a5344a6c94d529ba53b4a7a94e529e25384a7494fd29f25404a8495052a2a5434a8895212a3254c4a9295292a5a5474a9c95352a7a5504aa2954d2a925544aac95552aea031fffe95612aba5594ab695812ae255f4ab495852b1a5624abc95912b325654ad095b52b3a5694ad895a92b5a5714adc95bd2b825724aea95d12bca5734aec95dd2bc257a4b0895f92bea57c4af696012c0a57f4b0a96092c4258a404e65f89928ca40c27fffd2c325834b12961d2c7a58b4b2096492c8a5934b1896352ca25954b2e96392cc25964b32966d2cd259e4b3896812cfa5a14b3a96892d1a5a54b4896a12d3a5ab4b5296992d525ac4b5a96bffffa5ae4b6096c92da25b34b6a96dd2d8a5b84b7296e92dda5be4b6c96f52de25c14b7e970d2e125c04b8897152e425c94b9497192e5a5c74b9a973d2e725cc4ba097552e925d14ba697512eb25d94bae97612ed25db4bb897852eea03432fe4ce8655861a3301fffd2f1a5de4bc0977d2f225e54bce97a12f125e64bd297a92f5a5ec4bda97bd2f725f24be897c52f9a5f54bf097d92fba5fa4bf297f92ffa5fb4bf897f530026024c069805302a6064c0e6613fffa60a4c16982130226094c189839309260f4c209845306a6144c2a985930d26134c30986530ba61b4c389879310261f4c42988d31126244c4a9899313a62d4c5898a1315a6294c5c98a9318a6304c5e98c931ba6334c6a98d101b1986267632a830ca63bfffe98d931c26394c7898e931fa63d4c8298f932126404c869915324a6444c90991d326264e4c9a9941327a64a4c96994532926544cb09969329a65f4caa996d32b26574cba997932e2659fffe998533226624cc0999533326684cc6999d338a66d4ce099c9339a6774ce899d533b26794cf699e933c267d4cf899f934026814d0699fd34226854d049a21343a6894d0c9a39345268b4d329a3134d269b4d1a9a3d348269c4d4080cccc0933e1952187134fffff4ece9d993b520374ed29db13b6a7684ed69db93b8276f4ee29dc93baa7734eec9de13ba27774ef29de93bea77b4f029df93bfa7804f089e153c427824f069df13c3a7864f169e293c67fff40769e353c4a78f4f269e413c8a7924f2a9e593ca27974f309e653cd279d4f389e6d3cfa79e4f469e813d0a7a24f489ea53d327a54f4e9ead3d727a84f5e9eb53d527ac4f649ecd3d8a7b04f689ee93db27b54f709ee53de269e4070662099e0cad0c3dfffd3df27bb33049efd3e027c14f849f213e227c74f869f2d3dea7c64f929f153e527cc4f9c9f353e8a7d24f9e9f413eba7d44fa69f553eda7d84fb29f593ed27dc4fba9f793f127df4fc29f93fff99834fce9fa13f1a7e64fca9fa93f4a7ec4fd69fb93f6a7ef4fe09fc53f927f54fe69fd13fba7fa4fec9fe13fca7fc4ffca0013ffa8034ff69ff5400a8025008a019402a8075016a021407280a501aa03d409a80c5022a04934ea03d330a4ce46560620fffea05540828145032a06940da816503aa06140ba81c503ca07d41128235042a0994122820504aa0a5413a82a5056a0b54162828505ca0bd418a8335060a0d941a2835506ea0e541ea83b5075fffd41c283c507ca0fd42028425082a10d422a8475088a1214252846509ca125428284c50a4a12d427a84d50aaa14542b285450b4a14d42ba85c50b2a161430285e50baa17d430a86550c4a19d431a86450d0a199435286b50e29a8501e1987267a32b830ea8744073fffd436286950dca1b543826a250eca1bd439287850e6a1d543e287750f2a1e943ea87f50f6a1f944028875110a209440a883510ca231442a889511ea229448a88b5120a239446a892fffe80e944a26a45126a25544ba89b5132a27144c289a512ca27d450289e513aa289450a8a4514aa299451a8a75154a2bd455a8a85160a2a545628ae5162a2e145928b35168a2d545ba8b65172a2e945da8bd5178a2f946028bf4d4680f8cc5133f19641885460ffff5184a30d46228c72680a32d462a8c8518ca329464a8d15198a335467a8ce51a0a349469a8d751a8a36146aa8d951b4a36d46ea8dc51c0a385472a8de51c4a37d47328e751c6a39147428eafffea3ac99428ee51d2a3b1476a8ef51e4a3c1478a8f451eaa3cd47b28f851eea3e547da8fc51fca40148128fa5208a3f548329035214a41548429075202a425485a90c5220a43d486a90e5224a45148aa911522ca46d489a6a5407e66389a08cb30c449a99354a918fffe811148ba919523aa46948f291c5242a47d49029225248a48d492a927524ca4a5495292b5258a4b9497a932525aa4c1498a9335268a4d949aa93a526ea4e149e293b527aa4e5020ffff4d4ea4f949fa9404cd8a5054a1a9425288a5194a3a94a528aa5214a4a94b529ea5354a7294c52a6a5554a8295652a4a5514aca95a52b0a5714ada95f52c2a55d4b0295d52bca5894b1a96452cca5a14b3a96952caa5b1355a04033164d0865a062352d6a5bd4b97fff52e0a5b54b7297352d4a5c54ba297552f0a5dd4bca97c52f6a5d94c0297e52faa5fd4c1a9825302a6194c2a984530ea6214c4a98a531aa6394c5a98c531ea6414ca29965322a64bfffa999532aa64d4cba99a5330a6714cea99b533ea6914cf29a05352a6854d129a5534ea6994d529a85356a6b14d6a9af5362a6b94d929b05368a6d54d9a9b6536ea6ed4dc29b95378a6e94e0a9bd5386a6f94e029c253889aa9021198c268632c43120cb5408aa71bfffa9bf538ea7154e4a9c85394a7354e7a9d0539ca72d4e8a9d253a6a7514eba9d653b4a7554ec29dc53b2a7754efa9db53c0a7854f229de53c4a79d4f1a9e553d0a7bd4f329ea53d2811bfffa9eb53d8a7c14f6a9ee17aca7d14f8a9fb53eca7cd4f929fc53f0a7dd50029fa53f2a8094fea9fe53fea80d500aa04540aa8215032a075416a8255052a12541ca835507aa0c5420a84550a2a185426a85550b2a1c4d5a810ccc79344195e189d014ffff542ea881510aa195434a87d50daa1d5446a8995122a22544aa8b1515aa28545aa8a5513aa2a545ca8bd5182a335462a8c951b2a355470a8e551a2a3b547ea8f151eaa375480a8e951f20485488a9055217fff5486a9155232a485492a929525aa4d5498a939527aa5254a0a95552a2a5154a6a95952baa5954b4a96152eaa5c54b6a9795302a6154bea98d5312a6454caa9a1534aa6a54d6a9b9533aa6c54dea999536a6a8405666409840c780bcffffd53a26b254e2a9cd5392a7554eca9ed53baa7a54f2a9f553c2a7e54f8a9fd541aa825500aa11542aa88550caa1d5452a8b5512aa055462a8d5524aa39547aa945522aa41549aa96552eaa57fffa6ac5530aa7154d2a9d5536aa7d54f2aa25540aa85551aaa85548aa95556aaae554caa9d555aaa95554aab1557aab25562aacd5582ab4556eaae155aaab65576aae955caabd5578aaf95602ac1558aaafd561aac755a2ab11357204733244d1465b06255592ab23fffaacb558cab29566aacc55a0ab3d569aad5559cab4956baad455acab6156d2adb55b8ab6556f2ae055c2ab8956eaae755beab915742ae655caab8d5752ae955d8abb5577aaee55e6abc557a7fff55eaabd95792af755f4abc157daaf955f0abf157eaafe55feac05581ab025610ac115832b095600ac1d586ab0b560aac29587ab0e5626ac315882b125622ac5558b2b185634ac8158cab175636ac7158eab1f56449ac10281989268c32dc3137fff4d5eac8c994a6b1331aac79590ab255650ac915952b27564cacbd594ab2b5660acb1596ab2e5662acd15992b335674acd559b2b375670ace559dab3c567eacf95a02b425682ad195a22b433322ad1535b7fff4d844b895a3ab485694ad255a5ab535698ad415a6ab4e56a2ad495a7ab5456aaad595abab5856b2ad695ae2b5e56b6ad755b1ab5f56c2ad815b2ab6456c4ad9d5b42b6a56d6adb95b4ab6c56e0adb55b7ab714d8a8124cca932f193c1837fff999656e4ade55b9ab7556e8ade15be2b7656eeade95bdab7e56faae015bfab875702ae115c1ab825710ae255c6ab8b570aae315c52b86571cae455c82b935734ae515c92b95572cae615cbffff5738ae78cd0aba15732ae6d5ceaba4573eae8d5d12ba65740ae955d3aba95754aea15d62bab575aaec95d72baf5760aed55d8abb35772aed15db2bba576eaef15e02bbb577caef55dfabc25782af0d5e2abc65788af1d5e426c3409666809a38cb80c51fffd348a6c44d8caf2d5e4a6925794af315e6abcf579caf495e82bd457a2af4d5eb2bd757b0af555ed2bd957beaf915f2abdc57b6af795eeabe257c0af995f1abe757d0afa55f52beb57dcafcbfffa6ca4d8eafb15f826964cdcafcd5f8abf457daafd55fb2bfa57deafe15fbabf957faafed5fe2bff57fcb0016012c015806b021603ac095808b019602ac0b581eb035608ac0e5824b0656062c145820b05560b2c135834b061365a04a33444d2065d0629fffe669160bac1b583eb071611ac1d583cb0956112c205848b099614ac215850b0a9613ac2b5858b0b5617ac315864b0b96182c365868b0e161aac375872b0f1623ac3a5876b0f56212c3e5881fffd61f99a35882b119621ac48588ab12d6222c495894b1356262c4e589eb1516282c5258a2b14d62aac5758acb18162c2c5a58b6b17562fac6158c4b1656322c5e58ccb18d632ac6758d0b1b1634ac6b58d4b1bd6372c7058da9b3102899a6269232ec3157fff4d90b1c56392c7458ecb1cd63aac7858eeb1f163cac7a58fab1ed641ac7e5904b219643ac895910b22d646ac8a5918b2416492c8f5926b23964a2c915936b25d64aac965932b26164eac9a4d93fffd64e2c9e5948b28164faca15944b2956542ca9594cb28d6552ca7595ab2bd658acb05966b2c965a2cb6596ab2e165dacb95974b2f165bacbd597cb2fd662acc05982b31d661acc65990b3256652cc45984b32d6662ccf4d9a8130cd2934b197218affffaccd59a0b3456672cd259a6b36166dacd95bf0b7e566eadfb59b8b7e96feae005beeb8096ff2e015bf8b80d703adff5c0ab8217022e095c16b8197062e0a5c1ab8397082e115c28b84970b2cda5c2eb83ffffae135c2ab86170d2e1b5c3ab88570cae1c5c3eb8897102e285c46b891712ae1e5c52b89d7152e265c56b8b1717ae2d5c5cb8c1718ae335c64b8d971a2e355c6eb8e971cae385c76b8f171f2e405c7ab8fd66fa6ce409c669c9960c9b0c15fffd7212e415c88b90d7232e4559bcb91d7242e4a5c96b939728ae4c5c92b93d7282e4d5ca6b9657292e545cacb95572bae5a5cbab96172dae5e5cc0b971730ae625cbeb995731ae665cc8b9a3fffae675cd2b3897352e6f5cdab9ad7372e6c5ce0b9cd7392e755ce2b9e173b2e745ceeb9ed73eae7c5cf2b9fd73f2e805cf4ba09740ae865d06ba11742ae895d1aba39743ae885d14ba2d7492e8c5d1eba4574aae905d2eb38d368a05a33504d2865e862c3248ba5bfffa6465d30ba4d74a2e9a5d36ba6574e2e9d5d3cba7d7502ea35d42ba917512ea65d4ebaa1752aeab5d52bab17552eb35d60babd756aeb45d64bac575aaeae5d6ebae175eaeb65d75fffd3682eb95d78baed75faebe3244bb017612ec35d88bb15760aec65d8ebb257652ecd5d9ebb41765aed15da4bb217662ed35daabb3976baed45dacbb6576c2ee05dbebb6976daedc5dbcbb75773aee15dc4bb917732ee559c29b3d02d99aa269832f03187fff4d26bb8ccb8a6945dd0b381774aeea5ddabbb1775aeef5de0bbcd7792eee5deabbd9778aef75de8bbe177d2ef95df6bbfd77e2efe5dfabc01780af025e06bc1d782af045e0cbc29784af08335cbc2d36a2f0d4dabfffd6742f0e5e18bc45787af155e20bc4978a2f195e38bc5d789af185e2cbc6978eaf1f5e36bc797902f225e42bc91794af235e4abca17932f2b5e54bcb1796af275e5cbcbd7982f315e64bccd79cace54d30801ccb912e518a8170ffffaf3b5e6abcd979baf385e68bce979faf3d5e78bd017a22f3e5e86bd057a12f465e8abd297a3af485e96bd357a62f495ea8bd397a92f4f5ea0bd557a8af585eacbd4d7abaf5f5eb2bd757adffff5eb4bd817b0af5e5ec4bd8d7ae2f645ecebd957b42f695eccbdb17b52f6b5edcbdb57b82f715ee8bdbd7baaf725ee6bde17bbaf7b5ef4bde57bb2f895efabdf97bfaf7c5f00be097c0af835f0ebe197c22f855f10be2d67326d340b866b09a68cbe0c5bfffccd4af8c40babe297c7af8e4da4be457c9af8d5f20be497cc2f965f28be697ccaf955f2ebe757ce2f9b5f3cbe7d7d02fa35f42be897d2afa45f54be997d3afa85f52beb97d5afac5f5abebffffa05f3286bec135a2fb45f6abec97d8afb35f6ebed97dc2fb95f74beed7de2fbe5f7abefd7e0afc05f88bf097e32fc35f8abf217e52fc95f96bf357e92fce5fa2bf3d7e82fc75f98bf4d7eaafd45facbf5d7ecafdc5fb4b39136b205e335a4d3c660863459d8bf6d7eeafd85fbdfffd7efafe05fc4bf857f22fe55fd0bf997f3afe35fd2bfa97f5afed5fdcbfbd7f62ff05fe2bfc97fa2ff35feebfd57fc2ff65ff6bfe97fcaffd5ffcbff18002fff6002c017fffb00259d2c00d802300a600cc01d804b0086024c02d807b0106018c035808b0156028c03980bb013602cc07180c30196034c075810301b603cc085811b01f604ac08981530266052c09d81630246050c0b5815b02e59ce9b5d03019af269c32fc3171976fffec0bd35baced6060c0d5818b0336070c0d181db0376064c0d981cb03a6078c0f581f30406086c11181fb0456082c1098243046608ec125825304b6098c13d826b04e60a4c14582830533362c15bfffb0544db0c155675305a60b2c16182e305d60aec17982db06060bec195831306460c6c185837306760ccc1a9835b06860d8c1b5834b07260dec1cd83a307060eac1c583b307a60eec1e183cb07c60f6c1f58402cee4db48184cb99351198018bd031307e59e0c1fffffb0816108c20d8413087610ac2198453088611ac225848b08e6116c23d849b0926128c2318483096612ac26184bb09c6140c269851b0996136c27584fb09e6144c285852ffff6148818d85430a7614cb3ad85530a96156c2b585630ae615ec2cd858b0b06164c2d185ab0b6616ec2e185db0b96178c2fd85d30bd6180c30586130c6617cc30d86230c5618ec321864b0cb6194c331866b0ce619ec34967926d940cc66ac9a80cd10c81fffd66a2cf35a02c341868b0d661a8c34d86bb0d561b0c371870b0d961bac369871b0df61b6c37987030e261c8c39d874b0eb61d4c3a1872b0ec61dac3bd87330f361dcc3c187930f161f0c3d1681ffff59aac3d5677b0f761f2c3d987e30fa61f6c3f587f30ff6204c4118803101620ac419884b1076206c421885310b6218c43588731106222c4518893118622cc43d889b115622ec47188d31196236c47988eb11f6240b40936da06733684d84662863ffffeb41136e31266246c491890b1256244c49d89431296256c4a9898b12d6266c4b189731346264c4c1897b1396274c4d989bb1386278c4ed89ab140627ac4f989fb1416284c50d8a23145628cb42136fffff6290c5298a3b14b6292c5318a6b155629cc53d8a8315262a6c5458ab315862a8c56d8abb15962b4c5918af316062bac57d8b0b16262b8c5958b4316662c6c5ad8b3b16962d4c5b18b7316d62dec5c98bb31705a0e9b7503219b026a43308318ffff62e2c5d58ba317362f4c5dd8bc317c62f2c5ed8beb1826302c5f98c1b18762fec6198c43180630ac6118c4b18a6318c62d8c8b18d6320c64d8c7b192631cc6558ca3196632ec6618ce3199fffec6758cd319e6336c67d8d1b1a06352c6858d231a66344c6a98d5b1a5634ec6c58d631ae6350c6bd8d6b1b36360c6d58dbb1b66368c6e58dd31b26376c6f18dc31be637ac7058e1b1bf6380c7118e131c76390c7158e32d054dd68194cd9935319a019156857fff6392c729370b1cb639ac7398e7b1d063b0c7318e8b1d263a6c7518ebb1da63aac7598edb1dd63b8c7798f031d963ccc77d8f0b1e263cec7918f1b1e563d0c7a58f6b1ea63d6c7b18f726e263dffffd8f831f25a0cc7c58f9b1f463f2c7d98fab1fb63eec7e18fe31fd6408c7f98ffb2026400c80d902b20663f4c8059043209640ec839905320b6418c835908b20f6424c84d90bb2196428c86190eb2166420c869685a6ec40d066d49ab0cc80c6e81a56867fff6436c85590e321f6452c87991032216444c891912b22a6446c8b5913322c6450c8b9913b2316456c8c1917b232646ec8d591a32336470c8d991d3239647ec8f591db23c6480c8fbfffb24140d4c9099232d096488c90d923b249648ac93592532486498c92d927b24e64a2c949928325364a8c95592b325a64b2c96192bb25e64b6c97192eb26064c2c99592fb26364c8c9a5935326264ccc9a1933b26b64dcb435376a06b33644d6466a06435a23fffd937b26c64e4c9b5938b27664eac9cd93a327064eec9e593d327864f6c9fd93eb27e64f8ca1594032836502ca0994332846512ca1d944328a651eca31945b28d651cca41948b2926527fffd6873294652eca6994ab2966538ca6194db2996540ca7594f32a16544ca8d94fb2a76548ca9595332a8655ecaa595532ac655acaad95732b06562cacd95932b4656ccad595bb2b86572caf195d32bb657ccb0195eb2c25a1e9bbd03699b726c43348320ad12fffe9bb995fb2c16586cb15963b2c46590cb2d96332cc6592cb3996532cd65a0cb51968b2d565accb3d96c32d265a6cb5d96d32d965b6cb7596fb2e165b8cb7997032e265c8cb8d97332e7fffe9bc5972b2e85a2ccba9975b2ed65d2cbc997732f065decbb1978b2f565eccbcd97bb2f965f8cbe197db2fa6600cbf597f32f465fecc05981b302660acc1198333076610cc25985330d6618cc39985b30f6620cc51988ad104de481b0cdc936519aa1911689b313662acc5ffffb319662ccc6d98d331d6630cc7998fb3226638cc999903323664ecc91992b3216654ccad9963328665cccc1994b32f665accc599933336672ccd999ab3406668ccdd99e7fff6670b4619a0b3446686cd1d9a133466692cd219a6b34e668acd3d9a5334b66a0cd499a6335166a8cd599a9b35566aecd699aeb35b66b0cd799b1335f66b2cd859b5336066b8cdb59b2b36c66d6cd999b7b36e66d2cdcd68aa6f4410a67c89b30cdc0c97fffd67b2cf166e8cdd59b8337166eecdd99bc337b66f2cdc99be337a66fcce119c0337d6702ce0d9bfb3856704ce499c4b3936728ce659c333966730ce559cd339b672ece719ceb39f6742ce8d9cf2d176740ce919d133a7fffececd65633a5674ccea19d4b3ae6754ceb19d7b3ab675acec19d8b4886914d225a45b48c691ad23da4734906924d245a4a34966926d25da4ab4986932d26da4d349c693ed279a4eb4a0670eb3d13349fd932884adc6130595fffe7e2d99eb33e6942d289a51b4a4694cd295a5434a76952d2b1a55b4b06954d2c5a59b4b26968d2b5a5ab4b7696cd2e5a5e34bb6974d2f5a5c34c6697ed2f9a6034c2698ad305a61b4c76988ced5041b4cb6990ced1a64b4cc6995fffda6734cf699ad341a69b4d169a4d351a6ab4db69b2d379a6b34da69bad37da7034dc69c4d38da7334e169ced395a7534e469d2d3b5a7634f069ded3b9a75b4f269d0d3cda7ab33f59569874fc618fb24d42f642a42d1c69e8d3c7fffb4f969f6d3e1a7d34fc69ecd3f5a7f34f76a0cd3fda8235036a04d415a83b5086a16d429a86b5096a18d439a87b5106a22d455a8a35126a26d45da8b35186a32d471a8db51a5a33fffda8eb5226a4ad47da90351e6a42d49da9335246a46d4b1a94352d6a5cd4c1a98b52b6a66d4c9a9a352f6a6ad4d9a9bb5386a78d4e5a9eb53a6a76d4fdaa0b53e6a84d50daa035446a8cd521aa2b54c6a92d5299d92d1f4dea81cccdb136419a6190bfffacf5676cceedaa6b5476a96d53daaa33b76aa0d539aabb5516aaad561aab355a6ab2d571aadb55d6abcd581aafb5616ac4d58dab2b5646accd59dab5b5686adad5a5ab535706ae6d5b9ab8ffff6772b3e19dc356c6ae4ce21aba356f6aead5d9abbb5786af4d5f9abcb57d6afed605ac1b5806b04d611ac2b5886b12d639ac3358b6b14d61dac635956b1ad641ac935916b26d63daca35966b2ed661accb59b6b34cee968d26f0410c66e09b38cd80c8ffffc6152cf759f299a99b1b59c6b3cd67daceb5a06b42cd91ad335a26b46d6a5ad3b5a86b5ad6bdad535ac6b56d6c1ad8b5b46b6ed6d5ad735b66b64d6e5adc35b36b76d6fdadd35c06b7ad6f066b26f3677eb451ae235befffeb4799de35c26b82d715ae1b5c66b90d71dae4b5ca6b98d72dae8b5cf6ba0d74dae935d66ba8d755aebb5d86bb2d76daee35dd6bb4d789aefb5de6bc6d785af035e56bc8d79daf4b5e66716b3ed3359fd8328a4ae06138596fffe9be9af733c36bd0cf05af535eb6bd8d7bdaf9b5ed6be4d7e9af8b5f46be0d7e5afab5f86bf8d7edafeb5ff6bfcd805b0036026c06d811b0436056c0cd81db04b60b6c18d835b07360a6c1e9bd99df7fff677ad845b09b6106c24d851b0ab61d6c32d86db0b36176c30d871b0d361e6c44d895b1236236c4cd885b14b62b6c5ad89db14362a6c5cd8c5b19b62f6c64d8b1b1ab6306c68d8ddb1c36366c72d8f1b1d33c25a369be1037199326a8330c3191947fffe7f68fee363b6c7ad901b1fb63e6c82d909b21b6446c8cd91db22b64a6c96d931b26b64f6ca2d939b2936546ca0d95db29b6586caad959b2cb65a6cb8d975b2db65e6cc0d989b2fb665fffe821103936646cc2d998ca336676cc6d9a9b3636686ce6d9b5b34b66b6cead9bdb3736766ce0d9ddb3e36786ce8d9edb3cb67d6cfed9e9b3f36816d00da09b41b68a6d0cda11b42b6876d10da25b45b68e6d18da419e3ad1d4dee81d0cdd936b19b419256907fff5a42cf2137e33c46d1eda35b48b6926d26da51b4ab6976d2cda65b51b6986d3ada79b4fb69c6d40da91b5136a16d4ada99b53b6a86d52dab5b55b6af6d5cdac1b59b6b56d54dab1b58ffff4df2cf01691b6b26d68b489b5bb3c56d6cdae9b5c36b96d78daedb5eb6be6d7edb15b6036c16d8cdb09b64b6ca6d90db35b65b6cc6d8edb39b67b6d26da6db41b6ab6d76da8db61b68b6d96dacdb6db6eb6dc6db4cf1969226fb410e67cc9b18cd70c8dfffdb70b3ca5a54db7db6f36e06dc4db8db7236e66dcadba5b7536e86dcedbb9b75b6ef6de0dbcdb7ab6f26de2dbe5b7a36f66deedbe1b7d36fc6df6dbf5b7fb6fe6e04dc01b80b7056e08dc43fffad2b6e0ecf2db81b7086e0cdc25b85370c6e16dc45b86b70f6e2edc39b8937136e32dc51b8c371b6e38dc69b8eb71f6e3cdc85b9137206e4adc8db9237286e4cdc9db95372f6e56dcb5b94b72c6e60dcc5b973732679cb4b937fa08833f04da066f064dfffedcd1b99b3cd6e6edce1b9b37356e74dce5b9db73c6e7add19ba137406e82dd11ba4b7436e8edd15ba4374a6ea0dd2dba6374d6e9edd39ba8b7536ea8dd49baab7566eb0dd65bafb75c6eb7fffdbaeb75e6792dd5dbad37606ec4dd91bb0b7656ec6dd99bb637696ed4ddadbb6b76f6ee0ddb9bb937716ee6ddd1bbb37756eeedde1bbcb77b6ef4ddf1bbfb77e6f00ddf5bc0b7836f04de11bc337876f18de21bc4b3cf5a589bf504619ba26d23364324378bfffecf31bc2b78d6f14de3dbc937936f28de39bcab7986f2cde5dbcd379c6f36de65bcf379f6f42de89bd3379d6f46de81bd3b7a46f4adea1bd637a96f56dea9bd837ae6f5eded1bd6b7b26f63fffd9e8b7b56f6edecdbdb37c06f7adee1bddb7bc6f7edf05be137be6f8adf0dbe237cb6f8cdf29be3b7c96f90df35be637d16f9edf39be837d26fa6df55beb37dc6fb0df6dbea37d76fb4df75bf037de6fbedf659e82d2d4e2a8224cfa136a19b6192bfffa7004dfcb49d69799f76fcab495bf0b7e46fcedfa1bf5b7e96fccdfb1bf537ed6fe0dfb9bf7b7f16fe4dfcdbfa37f66feedfe1bfcb7f56ffcdfe9bffb7fc6ff6dff5c01b8017000e011c02ffff4e02652169426b37004e01dc04380a5a60b4c9c04b80e701ee019c09380d7020e045c0a3816702ae04dc0bb81a7032e079c0e3818703ae06dc0fb8207046e0b9c10b8227048e0a1c12b829704ce09dc16382b7054cf49698a702411667d49b60cdd0c99fffd9e9b82f67ace0b5c1938307062e0ddc19b8367070e105c1cb83a707ae0f1c1db83e7088e101c21383f7086e119c22b8497090e129c23b84b7098e13dc27385270a0e155c26b85170a8e15bfffb3d767b2e161c2d385370b2e15dc2db85c70c0e191c30b85f70c6e189c32b86a70dee1a1c33386770d6e1a5c36386d70e0e1b9c38b87270e6e1d1c3d387570f6e1d9c3cb88070f0e1f1c3fb8777102e1f9c3eb88467a8b4d138b209333f24db4670064ffffecf55699b8837104e221c45388c7112e215c45b88e711ee235c48b8907134e24dc4a3892712ee265c4ab89b713ce261c4e38a0712ce275c4fb8a17144e28dc53b8a57150e299c54b8a47158b4d59ec38ad7155fffdc55b8b2715ce2d9c58b8b57168e2ddc59b8b87172e2f1c5eb8ba717ce301c5db8c1717ee309c62b8c37188e321c63b8cc7192e319c65b8ca719ae355c6738cf71a0e345c6b38d271a6e351c6bb3df5a6c9ad50161997261231e42f47fff5a7081d99f2b8da71b8e3799c538db71bae395c6fb8e071c2e38dc7138e671c8e39dc74b8e871dae3adc7538ee71dee3b1c7838f271eae3e1c7a38f171eee3d9c7cb8f371f4e3f5c7f38fbfffecf6d0382d3771f8e3fd9c739077208e421c82b909720ce429c85b90e7218e435c8839117224e44dc87b9157228e45dc8cb9167238e461c8d391f7236e479c90391d7244e485c91b924724ae499c9439277252e4b19f22d3a4e288234cfd136e19be193bfffa08a725a9c5dc98392f725ce4c5c9cb933726ae4c9c9bb934726ce4e9c9c393e7276e4f5c9fb93c7280e511ca0b9427286e515ca339477290e52dca5394c7292e559cacb95872bae53dcb03957fffe81bdcafa6b872bce56dcae395a72c6e599cb2396772c2e5a9cb2b96272d0e5adcb4b96d72d8e5b9cb7b97072e6e5c5cb9397472ece5d5d8cbb1a72f0e601d8dbb20763aec71d8fbb1e7642ec95d923b237304cfa169ca71a411c67f09b80ce20ca3fffd69db3de67baec89cc1b985764eec99d943b2d7654eca5d95bb2c7664ecb9d97bb347662eccdd9b3b30766aecddd9cbb3b7670ecf1d9d3b427688ed1dda2bb487692ed0dda63b4b7694ed1969f33e967cce5fffffb98176a2ed35da9bb55769ced49daa3b50769eed65dab3b5a76b0ed79dabbb6476baed6ddb03b6276c2ed7ddae3b6576c6edaddb6bb6e76deeddddb93b6c76e0edd5db8bb7376ecedd1dbe398967b4b4f135ca02e33304c3063d85ea2482e621dbcb984fffeb201dbdbb7876fcedf5dbd3b7f7702ee01dc13b867706ee1ddc2bb84771aee21dc73b8a7712ee2ddcbbb947736ee59dcc3b9c772aee31dccbb9e773aee69dd0bba0773e4dcd69eb9877746e619dd13ba4774aee9ffffbbaa7756ee99dd4bbac775aeea1dd7bbb57764eec1dd73bb17766eedddda3bbd7780eef9de13bb67782ef15ddfbbc37788ef1dde33bc97790ef2dde63bca779cef49cc5331258fe97c0faf98ce247a2eb028dbbcd7316ef43fffb98d779eef51deabbd377aeef45deb3bd977b0ef69deebbdb77b8ef79defbbe077ccef9ddf43bea77d6efa5df7bbec77daefcddf73bf077e8efc5dfabbf677e4efe5dfd3bf7fffee631dfdbbf877f8e639dfebbff77fcf009e01bc007802f015e033c08780ef011e083c09781ef051e08bc127826f055e0bbc1a7830f059e0dbc197838f079e10bc1d783ef081e113c23784ef0a5e123c25784ce63d9f82d414e32823ccfd936f19c21943fffb3e74e36e64de1539917856f0a1e163c2d785cf0bde18bc307876f0c9e1c3c39787af0e9e1f3c3c787ef101e20bc427886f115e223c467894f11de25bc497890f145e26bc4c78aaf151e287fff4e38cfb9cc93c4f732af185e29bc4e78a4f15de2b3c5878b2f16de313c5a78c8f195e343c6378ccf19de353c6978d6f1b5e363c6e78e8f1bde393c7078e6f1c5e3abc7678f6f1dde3cbc7878f8f1e9e3f3c807328cfa96a02718412067d89b88ce30ca5fffd69fb3ed67d6e5e5ccb39987902e65de423c7d7904f1fde473c837916f231e453c8d7920f23de48bc957924f24de4b3c94792ef265e4d3c987938f26de4f3c9d7946f27de50bca07948f297fffb3ec5a84cfbdcccb9a97944e641ccd3ca8794cf29de55bcaa7952f2b1e56bcb3796af2d1e5bbcb67972f2f1e5c3cbf7976f2f5e5d3cbe7980f305e61bcc47990f309e633cc5798ef331e65bccd7994f325e67b9a867e4b51138ea09233fa4dd0672065366ce67fbfffb9035ab6e6a9cd5bcd2799cf341e69bcd179baf351e6abcd679b8f385e703cde79c4f395e6fbce379cef399e743ce479d2f3b5e753ceb79dcf3b1e783cef79e6f3c5e793cf579e867fffffad5579eee401ccdbcf867e8e6b1e7b3cf979f6f3e9e7e3cfe79fef3f5e82bd087a0cf425e83bd0e7a16f431e87bd0a7a1af44de883d117a24f455e8bbd187a28f459e8cbd1a7a36f479e8ebd217a38f47dcd733f15aa69c790489a0026e4339c32b7fff67eab5599fb3d20735af48da073d247a4cf4a1e983d277a44f4b9e92bd317a6ef4bde993d337a68f4d9e9abd387a74f4e5e9ebd3b7a7ef505ea2bd3c7a7cf501ea13d447a8cf521ea4bd4afffeb561a08b3f9681af51dcd7bd437a96f531ea7bd4e7aa2f535eac3d597ab8f541eabbd5f7ab4f56deaebd637abcf585eb13d607ac8f595eb33d677ad0f5a5eb53d6b7ad8f5c1eb7bd6d7adcf5c5eb93d737aece6c1a07ad5e4e40825cd00937619ca1953fffa0575a86cf71cd13d747af0f5e5ebabd777b00f5e9ec33d817b04f61dec1bd8c7b10f62dec23d857b1ef635ec4bd8e7b26f649ec53d907b28f655ecb3d917b38f65decf3d997b30f66decd2d54736481e3fffb3e17b46f681ecebda97b54f685ecfbda27b58f6b5ed73db07b56f6bdeda3db17b64f6cdedc3db57b6cf6ddedd3db97b76f6f5ede3dbe7b7ef709ee03dc17b86f711ee3bdc57b92f721ee63dd27366cfcd6aba6e340a466fc9980c9f0c1c6527fff994b32946664ccd199d33d466f4ce019e7338c6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724d011a04fffe6704cca19753298648cc7d18d1315061fcc2b182d30085f6cbd917892ec05cdcb8716e52d785a4cb3516412c3057bcae3159d2ae8552ca9114f929a0529ca3f14552858500c9ed3dd57b8cf729ee5b9b46820b565381a07133cc4d5466206335ab4e6d7fffbdd47ba6e6c5eecbdd67bb8f75deeebdda7bb6f761eef3de07bc4f791ef1bddf7bcaf799ef4bde77bd4f785ef43dec7bdaf7adef7bdf17be0f7b9ef9bdf47beaf7c9efe3dfd7bf7fffd6d2bdfe736cf7fdcdbbe007c02f80df013e057c08f81df043e097c0cf829f05be0c7c1af839f083e0f7c24f845f0b3e137c32f851f0bbe157c30f871f0d3e1b7c3af895f0f3e2f7c48f89df133e287c54f8a5cdd34125b4c9c8504a1a0826ea339832affff7376f8adf173e2c6826f8b5f18be337c6cf8c9f183e347c6af8e1f1d3e377c72f8edf203e3d7c86f8f1f1f3e417c7ef915f233e4d7ca2f911f213e4f7c9cf949f283e537c8ef951f2abe56fffed051f2bbe587cbae6f1f2cbe5b7cb4f97df31be607cc2f971f2f3e647cc4f999f33be697ccaf9adf343e6a7cd8f9b5f37be6e7ce0f9ddf3b3e787cf4f9f1f3cbe7b835706aa0d741d38358f9f9f40c1b17cfee6fda0aada84e3e8254d01937819d0195d383b3fa682efa0199dffff7cfafa19cdc39b97d06fa1df413e857d10fa29f423e8b7d12fa35f48be8e7d18fa41f47be927d26fa51f4b3e997d2afa5df4fc1af7d4307f20ebc1ad7d310756101ffff737a9c259febea47d4cce31cdf333a7d50fa89f503ea37d4efa95f55bea97d5afab1f58beb77d54fab9f57beb27d6afac1f5b3eb87d72fad1f5d3ebb83fafb020ea41d883fd076a0eb41b07d66faf60ffbebe7384d0596afa722412c68189bc8ce90cb1fffda0cb9c47386d061ce03ebc7d7efb21f60bec27d96fb29f663ec97d9cfb45f66becf7da0fb49f69bed47daafb59f6d3ed97db6fb5df6e3ede7db0fb7610041d9840308961134228844f080bfffb41a6836fb7dce3b9c17dc0e719f70bee27dc6fb95f78bef57de4fb99f7b3ef77de6fbd1f7c3ef97df6fbf1f7ebf027dfcfc01f7fbefa7e0efc05f81c24e845708aa128c22e840b07720d9c1b27e09094df82b9ca6872b6b13922099340e4ddc677065d73a29af1f84ffff738afc2df833f0a7e1106d60db41b8836f06e60da41bc837706fa0dec1bf838306ea0e2c1c08385070e0e341c4839507220e3c2578393094212a427784ab09ea13dc24f84f2e721ce5a7057e1ffffdf86c1cc839707760e841db83c5077e0f041e183bd078e0f341e483cb07ba0f3c1e883d507a60f5c1ec83e107b60f8c1ef854107ca13e427d8501097611a420b83e907d60f9c20484a4fc31ce933e05a8a9ae9016999c261431e82f4bee4fffee74d391b9cd7dced0d9f743ee9840d07e6104420a8418fbaa103c20e8413083610ac214841f084a10842118427085a10d42178437086610c421c844508a6118422c843b087a116c22ffffe9c95f8733fe7e20e755ceb3f117e26fc7a118c233846b08e6119423b846d08de11e423d847108ea11f424284810906121c244847f0916125c24684b1096612b425b848f096a12e425f84bd098613042787dd6e75da0e2da74e4c826cd02937c19d61969cea7fff73b6e7656ae3f127e35098df8a3f1f7e42fc6e131426484cb09a2133426984cf09fa135426d84d909ae137428684df09c2141427484ff0a8e141c287854d0a8a150c2a7854b0aa61527fff7392b581f8e39dc73b0fc75f913f237e40fc92140c28485110a16144c28a85190a2e146c28e85270a3e148c29085250a5214ac296855f0a5e16542a885930ab614c42aa85330a7615742ab856120fa1663f2573bad0756d5a727413a68309bd0cea0cb2b6a9cef3f268559fffdf9542b185650ade159c2b4856b0ada15dc2b8857d0aea15cc2bf857b0af216042c1858d0b4616742cb85850b36167c2d285e70b4216c42f285e90bda41dc31c9079219bfffada973b4fcb5f93c2d485ab0b6a169c2d685af0b6616dc2dc85bb0b7a16fc2e285c70b9217342e085c30b96173c2e985d10baa17ac2f785df0c7e17c42eb85f320fe41ec86490cb21a2420c2fa90d30bf5f9439e06840b6b939420ac34124dfc67c86686871fffdcefb9e173c6fcbdf963f297e62fcadf9b3f307e64fcb9f99bf347e6afcddfa23f437e78fd25fa53f467e8efd15fa5bf487e9afd31fa7bf4e7ea0fd45fa9bf527ea8fd55fabbf587eacd0dffffbf5b7eb8e789cfe39e47eb2fd69faf3f5d7ec0fdb1fb0bf657e72fc59f76bec47d36f9c9f24be207beef739ed2bd7c7aa6f4a9e80bcd8795ef219e2ebc347816ef89ddcbb9076ceecfa17dc8e085f8fd89cf3343a5b5a9ca904c1a0a26f633b432e7fff5a8cb51d6932d495a90b5756b12d665ac2b58d6b52d645adcb5956b62d6b5aceb5a56b42d6d5b1eb6396c6ad8c5b16b6296c4ad885b0eb6196c2ad845b06b6096c0ad805afeb5f96bead7c5b5eb6c7fffad705a94b4a567d2cd7595cb20562e2c335814af855dc2b8f56ccacf558a2aeb5584aa655382a47543ca7d54e629a352f4a54549428ff51aca2b5442285b5064a0253f027b74f1d0c0244842fe7ec6e795a0f2d904e0881e4cf41357198c18d7fffa70c4e14b6456ca39777ed0b64dfb3397b7edae5e9fb7c2ff7ebee5fa181430186070c16182430686110c1e186430a86130c2e186c30f861d0c42188c31886370c4a18a431386450c7a19027295b61fffdca726bd73cee7a1cf53f6e5a96b6d6190bf71864cfdca191bf75863b0ca6193bf70864b0c92196432a86510cb6197c32b865d0cd21984331866b0cca199c338866f0cda19e433a867321aa19dbf7473d6d07d6caa70640ee67b09ad8cca0c729c2167fb38dfffee7a5fbcb9ec73f4fdcdfbb3f7786890d0619ec345868f0d2a1a44349869b0d2e1a3434e869f0d421a6435286ab0d4e1a8c35486ad0d5e1ac488d9081223a433c88f912322e3fffb43e4e1ce671cfeb9fe59fb0d661ad3f7a7ef0fdf21af3f7e86b90d761afc36086b70d8a1b3436186c70d921b2c36a86df0db61b7437186e10dda1b94374916f224e45cc8bd912521ae421437391750dd5fbdb9ff6880b6c9395a0b034364df867e866cfffe4e296dbadb65b68e801f9c3a017e76e7edf9d3a037e7b0de5f9fc37886ef0dea1bdc37c86fd0dfe1c0437d87030e161c2438287070e261c3c38687170e221c5438d871d0e4e1c64397871ffffd6dcad9272a04c2dd013a0573defdfd6a6bf7d872d0e621ccbf828734fe161cdc39f8748fe061cf43a087450e721cec3a387430e961d443a687570ea61d543ac874f0eb61d743b1875f0ec21d948b6876efe01d02343b5b669cb104f1a0f271633e8334ffff67209ba1fc22cfc7f06fe1a1d9ba077416fe1e1da43b687710ed61de43c587830f121e143c0878d0efe1e3c3c387910f2a1e4c3cc879f0f361e5c3ce87a30f4a1ebc3d087a70f6a1eac3d84e82e819a1effff7f10fe256dd3a0987acfe31fc6c3d987b70f721ea43dd87c30f821ef43df87cb0fa21f4c3ee87d50fb61f5c3f287d90fbe1f9c3f087e90fd61f8c3f687ef0fe61fc43fa9d993b3645dc3fd7f2ae8299fbad714dc0813ccdf132d1938182dcaab43ffffee549ca8b99e7342e675ca6b9f07398e741ccfb9f473dae821cf9b9f27446e831d073a0d7426e83dd093a10744ee891d14ba28744ce895d153a2d7456e8bdd163a307468e8c9d177fff6878e8d5d1b3a4c7462e845cf8b9ce7340e5f1ca9b92a7202e361c57b88670bae0d1c05b7e26f72de41bb3b73e6e2adbb1b61b69a6ce2d921b0fb5f66b9ad691abdb5526a52d401a6bb4ae87f72386200bf96746ed1056de2740415a68789c68cfc0cd68287fffba395a98fe75d19bf9a7f2f0ff1fcc3a4f88070ffe200440287fd1012202c408880d101e204c4118825103a20a441888151056209c419882d105e44a48bc91bf2392472c8e291c72423fffba3840eae8f16a7bf99742afe71fcf3f9b8835106e20ec41c8845107a20fc42088431096211c424884d10a2213c429885510ba215c42c886110be47344319213242a473c8be912b21b2421cecf921710c9fd1ba4d6886b6e139fa0ae343a4e3067d866afffed109a223a4e74a0fd91d28c42d7f42fe99fd1443a886710de21e443b887b10fa21fc4408883110a2224443888f24364874931921f1116488495a92653b42499c9349da73b3a77bcf1f9decd11bfffb42174a6e955d2b3f9f889f1125fd044467f4f1121fd4c44a88a11132229444b889b113a22a445188a7115622b445888b3115e22d445b88b924da4adc93a921923a245fc89690db2112230495d88c6fe91d63b4455b809cb504e1a0b26fa33b032db422fffed08dd293f8a7f1cfe462323f8f7f1711ae232c46788d111a6235446c88db11ba237c47288e111c6239c46688ef11d623a447a88f111da23dc47c9df311e623fcef59df13c7a77e4feb6890d127fffbfa574b2fea9fd43fab88fafeb2240447e89071216240c48289131232246c4848923123e249c490891d124a24a4496892b125e24c44998935126e24e4f209e433d1e7914efe9dab3c9e4af449e7f5ae951a122d994e1681e8cf49358198e18dbfffba5774b4e961fd73a5c7f60feddfdf449d893f129225044a38965129a250c4a2894b129e25544ab895912a2256c4b5895312da25744b78977244649bc95c92c1261649ac95f92c3258a4d6ffff7474e981d2dba5d7f80fefe25e3fc37f8312e225cc4bd897512fe26044be898f1312260c4c3898d130a26444c589951336265c4c9899d21164b1c98692c924e248948e99181225e43748469e4b26122663fc274bcd1296dda746415e68709c70d020ce24e4d6dfffff68c6febdfe23fcc7f8b133e26844d189ab134e26a44d289ad138226f44db89c51386271c4e589bf139227344e789d113aa44c493b930f260e4c4c9ac93ab26ba4d7c9d993af275bfffb4475b2e4cd5fe4bfc87f8f13adfe544ed89d313b227744f189df13c227b44f289e913ce423c50889eb13de27cc4f88a0f1426424c50a93b126c24c4496a92732462477c8c6913b21d2425cf4893fd1445fe6ba616898b73939ea0b234424e4067f866efffeb669a12bfce74beff19d31450d7f96ff3e285c50e8a21143e28a45128a27143228b451b8a2b145e4c5c98a936527764da49b5936d276e4ed4f4993bd3d2a4ffca019e9d3dc27f64f719ee5fffda282d967fa4e851d31bfd08a311465fe8c51a7fa9147628f451c8a3f148229145238a431492437c8489183244e44d487092cb23aa50049df9363263a7f6c93c9f393dce7a6cf249df73b4a7f74a048a4aff59d32345f5ba09cf90589a20271e33f83369a104135fffdd0b3fd374f0ff65ff3bfb27fd113f1ff4bfda89f4ffae27dc4fd89fd13fe29345008a5b14c228245278a5314ce298c535909514ca438c8999e973dda48b4f749ef33e6e7cccf77fffe683904fba187fd8e9d5feabfb17fdeffa9ff6c5348a7114d9ff945397fdd14ee29bc53a8a7b14fa29e453f8a83150a2a1c84d8a8142522a2489b90e73fbe48a4f9d9eeb3d32791cefa9da33f0a50145457fe0e9e5a302dcf4e8482d0d0f93921a0219c1ffaffff8a8cb6f5ff8bff38a9114a22a3c54a8a93152e2a645508a9b153a2ab454f8ab3156a2a9455b8ab915762af45608acb15862b1455f8ac9159a2b545638ad7159e2b4456e8ad315b22b7ffff5b7cffd1ffb45708adaffde2b9c5718ae515d22bb45778af315d62bd45788af71546295c50289af12c2243c45e886b10321f1c3ba87230da219fc31685db0b1214dc272849308820fbc1cea11f26ce2c13ffa747cd19d6e8a745416a688c9cb0d050ce89cbffffa7307476b709d32bfb47f66fed5d3b457f747afeda2bec5848b0716162c345878b1316222c5458d8b19163a2c848768b23231646248c29f3f230e7d04fc49f3d3f1a7e1cfc59fe13f1d3a4ffff74d2e9dd35dba7b7ff0e7b9ffdad508b2716522c5c5958001163e000c5928b2d165e2cdc59a8b31166643ac5a1913f21322ce5093922b227a463cff49f933e8a7bd4f509e513bfe76b501494071679ffcbac8689cb70d399a0a2341a4e00677865efffefff5ffe459f8b40e9f22d1459d8b4716922d445ac8b5716b64c645ae8b5f16c22d9498d93c12816529ca06936f29425044a5294a329567e4501594a93fc680d5016a02f406e81fd03ea07bfffdd4fc0138b6700522dac5b68b6f16d22d8c5b88b7516e62ddc5d48b79175e427487791d724f649fc89c9193245e4c7c96694b9281e7f949dc937140627f9cfca9f433de27a7cf269dfb3b52820ca578bad0041d6534615bac9d0d05f9a24273a343033dffff5b36e999a133ffe8009000a2eabfff8bb317622ed45db8bc127862ee45e193792506504c99393cb295a52c4aa6941d2a8a5544a5994b73d4680e4ff59f473f2e80cd040a121424684950445ba6eb37fffb3ff8023004a00ac5e38bbb00262ef45df8bc9178a2f2c879914521424a148ec927d259e465c91a954726424dcca5a941542564f15043a03f3fda7e6cf9a9ef73d4a794cf009daf4392552c64f8038e9f5a142d984e1a81eccf5935a199218e1a14ffff8030e85e00bba3f8033005a2df401a8b7f17062e145c08b8717122f3c5e68bfb24662f4494392d925ae52ec940928d282e5524aa795592aaa554caab95972ab65664b9b959d2b465cc7fff8006d0add0ec01d7483007e010401e8bd317b22f545ed8bff17fa300c6048c0d214a43dc9449149233648dcad0955f180e52fc969941b27924ddc99292df252248ec8ee9191229643e4853a08b2e66304c02274f4d1916eaa744416668889c88d000cdf008ffffb4657481006e010ba7e8bd71802302c6078c05182a304460b8c19233a490460d92d1183e4dfc9be937b28de51b4872946928ce5194a31946128be5174a2d945928ae5154a299451289ffffc024804ccfee0143a4374ff183a31346108c5118aa314c8788bdd18ae308c84f91432e6a4a2c8ca92db2472567cab08ca7297a4e04a0c93c726ea4c8c970928f247a476c8cc914121ea428d0e5946b195201cba8168c4b75d3a420b7344c4e5468206737493fffdfeba6957fb0ff6dfee46128c2aff76309c6278c5918c630b462d91ef23da451c8f491e723ca478c8f0955d2ac6569cacd95b12dea56acad296ef2b5a5bacb7496e72dca5b8cb7096deea7a014c03dffff009534bc0438079185e30c46328ca518ba5594b9c96ed18525d04bc1973d2de25a34b1d95e92b5255a4a7994c528e650849e7938726564b8c94a923f23d6467c8a690fb21528214bea8cab00e9d4033f85ade9b7902699bc26563268304ffff41409afdff1ba447fc2ff81fefbfde800d0016013c02a805900fa020404280770106023403f80890122024c045808f012a0264052809f012e028404e80c9018e034406580cd018a033c0694171fffe045c06a4d7cea82046406e80a300ae0043fe27f70fe41fb3bf3e7e2afbb1f61be9a7ce2f921f0fbdf67b9af691ebdbd527a52f401e6bbcae790af171e19bc0a77c2eee1dc7bb66767b438656bc62f8122eb2da25adc14e62828cd09138119e0197da26ffff80d701b5d414053748518c23284ad98c672c8258fc8a995b522a256ecb1e96452c92590cb27964b2c8e5934b2c96512caa594d0479f994076837501ea0d941ae8355069a0d1419e8337fff68a8e86a02a4a11748b01b231a4636825f19464cb4a7a94752ad64f44a6092dd2b6e5cecb7997d72bd65cfcb2d968f2dee871cc65a12d2e8682550219ff13f3e7d24f7d9ea93cae7814ed9a0e12f0a352c0717544d1a56e92747416c68949ca0d030ce5fffd6ceb427826118ee037c0708c6b196632dc6568d43215e42b463891f125ca4b9c9c293832712531cb5893cd2d5a56f4b5496a72d4a5a8cb50969f2d3a5a6cb4c96972d2a5a4cb489829304e0173452fffeb5ca05ac657811b23ea32ec65a8cb919e233d487f91a3248e33cc9c592992e8e5be49759657271e56e4ab38cf9298651c4a0f93d327224ca49769293249247dc8d29157220242cd0e696af1a8a098baa16854b679387a07e33da4d70665863affff02da03cbaa3816901ca047467d8cbd196246a45f1929b267a33fc9219337266a4ccc998932f2a32545ca8a95132a22543ca86950b2a12541ca8295032a0253fca7e94fb29f253dcc3c991dfffe026c1327507043203a409298cd19fa36546a48d471a9a64a4c6b988530665f84bc797452df65accb2e95f52b8255bca8e94cb28f2509c9ea9397267e4bcc950924f23fa46ac8ac9107216a873ccb78d9d02ddd52b4665bb09d3105d9a2a2732342033bc0b981751982332c6a7ffff1b3257b471c95ef1b2e57ecaff8d012be257ccafe95f72c06584cafc960f2c1a582cb0496072c0a7d34b00a08d41ce836d099a13141c684bd0bca17742ea85cd0b8811ffffe099c67b91fb198635546d48d9f1aa24414926934325e24a7c9ca933927ae5324ba596ff2d56598ca1295bf2ada546d0e29477426e837d049a0413fde7e74fa59ef93d4e7954f019db142f6584471f820eeb3da2c2dc54e648294d0a138319e41987fffbaa74e5d015603b40738b9116f603ac0778bdf197e2e346638d091a0a341c68193d927b64fa4a1493dd198a50bca15943342728745048a17d42fe860d0c2a27343ae89bd136a26b44d2899ffff4e6cea120834097817104d202b45548c3d1716333c68597db17d6343c6ab8d9b1aa65bf46f3982d2f126344c3d991f324687550c0a14341ca827d0269ffb3f527d5cf829eb33cc2783cedea27132ea36840787552d1a16ea274d4178689c9cd0d090cf07ed566b7fff66d0e7d5cfb400a800f01edcfbc5c980fb169a2e5c5c78b9913664f84a1a942d27ce51ed0788ba3287651f4a3fa18743b284d50e9a227444a888d110a21f443a886d10ca217442bfffadc76858ea99d35407c82107ece04a39a58c7b1bd6368cb8181791a2237a46ac8ded2e9261fcbef978d324e620d13a983143b6862509da0e9412e8114ff99fa13e9e7bf4f559e593c0e76d511599791c7609abac968d4b7693a820c034564e78686867cfffeeaa1d66400c801700c6016c05a80b100be02cc07a80af025603fc0bf817702f604c40c48181030605f40c581db030e06140ea81d303a2073c0e681cb0392071c0e281c3038206fc0de81bbfffdd5241378216e9a206340908101017601a400d7fc8fee5fc93f697e80fc5df773ec57d38f9cdf253e217bf0f73ded33d7d7aa8f4ade813cd97960f21de2f3c357818ef8dddd3b9176d0ecfe877ccb88e4103add67346c5bb69d2905c9a28272e341833affff75a91be6369471e8edd1dc2597c77197012e0e5d34ba89753305660d4c179839307660fcc1b984b431a60f4c21984543ce8775118a27744f28a0d13fa27b47768ee51dba3b547668ec51d7ffff1a29d55474594811be2390ca678da71abe5484ab996172b8a5aecb32974f2fce5c14c6a984732f65e54c97988b451688b50f5a199428e83d5051a0513ffe7eb4fad9f093d6e7994f099dc1477e6c2476f826ceb41a36add94e9682e8d1493981a0e19dbfffa75180fcfeea02f408180b7020a049c0968133026a053c09b814b0276051c0a2813d028204fc0a481430272064c0c78191032a065c0ec81dd042609d41138271061a0c2c1848307060a0c0ffff4e6904ee087c0ef819902aa041c05c8061003dff33fbb7f28fdadfa13f197de0fb1df4f3e757c98f88defd3dd17b50f5fdeab3d2d7a08f36de593c8978c0f0dde073be57778ee4ddb53b41a22931ba3a441877558d1c56ee274f417c68b49ce0d0b0cf5fffdd0f2cfe671f1b69d0cc0a88c731c965234a1c8dad27c6535c63a94d3290a59a4a6696b72d6a5984baa97f72fea5fccbf8970d2fda5facbf499812fca5f8cce699cb2fba671cbec99c333816ef344f7556ea1a08546d8ffff361637bc7468d191dd265f4c9598d9310e6104bfd97912eae5c24b5c96672c2a570cab8951f29b2521ca1b93e527264d04977929d249647e48d39155220642c513e99cf1c8a054ba206722b4013379fde329a4af0615859a6801fffe31bb46b8b9b043632446478c8d172a32246438c791906320463f8c7d190a322c6698cc919aa33346898d5b1ac2358c68b8d671bee36cc6fc8e9b1b563a5c74a8e931e6a3a3c7988f2ffffda28c0f067f91dde37f47278e011b5e35a468d8cd9192e31145f98ba1169e2bf45558a59140e26d44b18911117e21b440d87c90eee1c9436986810c5e17742c5853909ce125422183f1073e862cce98ea10621d59346e5bba9d3905e9a2c2736342833cffff5bbee9b1a16ba87750b029a04240ac8be717ca09cc5f08be929162fb45f8952529a2537511e952944722fd4a95953145aa88bd168a281459a8b2d164a2c7458a8b0d160a2bf457a8aed15cfffeb711a183aad74cf033a089468681e2e68e35746dd8df5319e09e474c8ee51c8e5c2ccb9992147825e1cd86987d450e88d50f1a191427e83b504da0493fee7e94fa99f013d5e7974f059db9459e67147998316eb45a3a2de04ea48304d17139f1a1c19f5a00ffff751502ba08746dc819b2eb25d6cbc9975f2eba5e2cbcc97972f3e5e6cbce97a32f4e8b84bd4a1952f4a8b74bd0a327464a8c8d190a31f463a8c6d18ca317462a8c4d188a30f461a8c2b46f75a5034ffffcb0d8e4904f654b4abb83152b925afcbb1966d2ffa5c44c26988132ee6724c69a3c32f6a6c3d16ca28f448287bd0cea14b41f2829d02aa0033f627d7cf869ebb3cd2785cee2a32b324a3cdc1117510d0096b9a6e540a8670c9990ca10c21fffda01ba898d1cb5d9fdec5cf8d210215cfcc6b58cd11ade35b49a28d752912536d149958145ca55f51978d65466655d51e7a3bd478a905d20aa4134822903d206a40b4812901d202a4034803fffbad3685eb5e607b466b827ee9ae30cc6938d711b823cecc6d8e511d463b9cc28988933a264b51ea9b1146628b4d146a23b43d2865d0a2a0f34142813cffe9fab3eb27c1cf5a9e633c2276fd210997f1bfe0c63a9068eab7853a9a0c234624e80687867e8e55fffe3bac79c8f3d2f563cfcbf797ad2ff2600cc469849309e614cc47989131268cdcc4aa3d745be9064c4ca41d312e8f2d20da46b484a909d232a46348c2917d22ea45b48b2915d22aa4531ca63bdffff8ce12c323a94b3595232b8e35ecb5e976132665c3cc0097af30aa6274c7099d7483e8f24cc2a32945ae8a15119a1e1431e84f5075a099408e7fd4fd19f513dfe7ab4f2d9e093b6e919cd898f4504f9d58342e5b449c4504019ef26bc333431e34047517033ffffc0d575190342347c0d28e591cae068cabd8e4d2b06398cae795cd4712574d1c2a3834702396d1bea37b46f28ddd1baa37346e28dbd1b6a36b46d28d9d1b2a36346c28d7d1ae75ad035ffffb40581e6e91a08a46b9831300ce36dc6fd989b31ce397474e8eed3272662d237a423479a6c65196a2db451288dd0f2a193428283bd04ea04b3ff27e9cfaa9f033d62797cf069dbb46fe67747a18280eabda192d9f4e2081f4cf7135d199818effffbad581b100ca6284c0275af314a5ffcc53989f315262accf099d533b2678ccf2a3d133be90a5216a46948ea95a5238a56548da9585239a55d4ab695652aba5554aa695452a7a54d4a969527fff743eeaba08c4b109673300e5754b8b82852d8a617cc9b97692f7662c4c7299db33129205217a3db47168ce5173a295448687c50cfa14d41f682a502ba0053f667d84f879ebd3cd67864ee3a55f362a3bc418d75bed1c16f1a754418668bc9d08d100cfffffcd193a8d81a8b791d59c0d98c35035a30e461b8c432a5e311cabf8c3f2c3e8f1d23d96274ae291e523ba56b4ac6959d2b7a5b54ada96c52d7a5ad4b5696a52d3a5a54b4696852cfa59d4b37fffbab18286ea48ccdc0f58e5f1e8208aad4e8d231c06638cc068ef31d4e95ccd8b998748fa90ad1eca387466a8b8d148a23f43da866d0a4a0f7414a814d0009faf3eba7c2cf5c9e673c2a770d2d999351b7a0c73adc68e4b7893ac20c7346c4e9468a0683fffeead20883ab58233045e07947028c991c0e349470496231c16537cb38967747ba948d290a51f4a3a946d28ca5174a2a944d288a50f4a1a942d284a5074a0a940d280a4ff49fa93ed27ca4f6eb6208d7fff752b03d230ec7308f4b064a01ac6e18ead314664fc77aa5bb4aea63b4cc8a47f48628f7d1c6a33b45d28a5d122a1f34342853d07ea0ab40b2801cfda9f633e227afcf369e1b3b92949cd8d8e0d0515d5b34345b389c4903f99f026be333831eade975231a53fffc695751d021a34c469696792c4a5744caa97151a5e6164ca6994b3292651cca2994332826a1cc9e993b350269fcd3e9a7b326269dcd3a9a7334e269bcd369a6b34d2699cd32fffeeb6d6d03a47822d1d3e3994d8e8dbf1df23d24cf49983329e637cc599857301e5ef4bb597192d8e59d4b1495d72b0a54cca70948f287a4fac9cc934725ea4a8c92891ff235a456c88490b747a669e4708831eeae9a3b2de64eaa8310d1993a21a221a01a19ba6d81ef1a7bfffc0f88d771b8a3723a6e8dcd1b9659ecb6496c32d96920d269a4d1499e9335265a4c9498e9315261a4c1497e92f525da4b9496e92d5259a4b1495e92b5255a4a9494e9297fff75b2d0c5d49c11b8cdf050634d46e78d791dfa3aacc75998f363e96dd2bba525350a922d21ca3e7472a8d0d178a29f449a87ed0d4a157420a82cd030a00f3f7a7dacf8c9ec73cea788cee8a4d533ce3d3c19074e0d1dd6f2a756418a68d09d18d120d03fffe06d3ab8823931d263c4bd8990330c263ccc7798f749ba63e4c7a98fd4a5e97252dca5bd4af2970d2dfa60f4c1a982d2e2a6074c0a980d300a5ff4bfa97ed2fca5f74bea97cd2f8a5ef4bdbfffbab781b905125c74bb79813321262dcbd9986533d6664ccab9a894b8e95ed294a4d7490a90cd1f0a38f467a8bad14ca24743ea868d0a8a0ff415a816d0049fb73eca7c4cf609e6f3c3a772d3099b231ea60c8bada68e6b79d3aba0c6346a4e9068986828115fffe0444087815f02c2056c0f9815703ee07e40fa8245048607f4124823b048e0a3414782d905ae0a5416982d1059e0b3416582c9058e0b1416182c1057e0af415d82b9056e0ad415982b1064ffffc148823d03f606dc0b28113018201b400e7fcafef1fc9bf6a7e82fc61f77bec67d3af9d1f25be227bf2f741ed3bd7e7aaaf4b1e81bcda7962f221e2fbc36781aef91dddbb9276d2ed029844d948eff05a9d6eb4555b929ce10539a11270a33d0331ade8ffff05be33a46c182931b1a371c6eb75bd1c265dc52c0976d2ece97352e5a61b4c12985530ca5c14cc6998532fa6174cb6996532ba6554ca69945327a64d4c969925323a6454c86990531ffffeeafa0a5ad748ce31c1e0b747548dd91b0e3beccc69b213506987d2e7a57d4a569365243a43547c68e4519fa2ed453689250fba1a542a68405057a05d40167ee4fb39f153d8679c4f0f9dcd4cba67bc7a38328eb85a3dadea4eb28320d1813a61a2a1a10d0b7fff8ceb1a66325414c8dd51cce39ac66e8cdb1afa39c47378eaf1cd239dc75c8eb11d6a3c047a68fa51ea23e847cf8f9d1f363e647cb8f951f263e447c78f8d1f163e247c38f851f063e01a37ffff05363d5c7828eb31cea38546ed8d891a6e33946498c4117de2e745a58af9154e295450189b112be243445d8869102e1f143b987210d9e19f431585d90b0e14d42718491087e0fb41cda669364e3e8c16d75c0d1596e327354148684c9c10cf10cc1fffdd73470c68af1b0a38741708e172e365f04bdf99a9334e5ee470d99a1333e6674ccd9999332e6654d1b9a35346668c4d179a2d345668a4d139a2534466884d0f9a1d34366864d0b9a153425a3cffff7579047e3afc7818e6d364a387cd458d3b33e2668cca898fb315a616cc0497b72eca5c4cb60966f2c3a572cabc952729aa520ca1893df271a4cec9749297248a47cc8d0914f21fa42ad3109a391eaa0b93ae368b4b73539e20ab34344e2467c0667ffff0656388c73c8e7f1cf639f47668eb71d923b1c7628ec31d823b4475e8ebb1dae3b3c7838fb31e123e9c82390452086410481f903d207640e481b9035206640c4817902d205640a48139025fffe0bac7d78f5d1e163b2c7398e211ba235fc69c8ce7193a312c5fc8ba716aa2c0c5588a5f141a26ec4b48917118a21cc41087cf0efa1cac36c86870c6a178c2c8853f09da126c22483f7074a99acd95904d065dd5cb4785bd69d690649a38274e3458342ffff5b43053a67b4cfa9a8f31fe6a44d469aa335266a5538d9a974ce6999d30ea7114e1e99bd385a6654e0e9c15381a7014dfe9bf537da6f94dee9bd5379a6f14dde9bb5375a6e94dce9b95371ffff05c56d1cc8097c3315e602cca999a530ba6904cfb9a9b4cda98952e9a5894a6e9395249a44147de8e751a5a2f9454e8955101a1b142be843505da069402e7f14fb99f213d9e79f4f159dd94e126cb48248330e889a3e2ded4eb8832cd1d13a91a301a1e33bffff8e251c56389c7178edb1c523c346a08ed31e2e3c5478990071eb2400c8008fff1ffa3ea47fc8ff71fea3fcc7f88fef1fda3fac7f48fe71fca3f8c7f08fdf1fba3f6c7ec8fd71faa3f4c825ffff1f563d6c7888ed51d0238b46ee8d8b1a7e33b464d8c4917ee2e945a98b01155e297450589b912ce24544618871103e1f343bd87290dae1a1431985e10b1e14f42758499088e0fd41d1a715365e3fec17475c4d14d6e527394150685c9c30cf50cc9fffd64239a7806f00e1cd246c78d914cfe36046c9971f4e46604538ba6714e269d8d3b0a70d4eba9d6d3aca7574eaa9d4d3a8a74f4e9a9d2d3a4a7474e8a9d0d3a0a73f4e7a9ced39ca7374e69d613ae5829f1ecbfffc7db9a3b20120cb2c85904f4e3e6cc533ba6294bae9615299a4e1491e90f51f5a399468e8bd5151a25143fe86b50ada109416e81950099fc13ede7c74f659e793c4e77553af9a9f1e460803a7267c6b549360a030333e4c3863e85ec68b7fffe0bb41738f5eeaee3d8c802a5db201699ecc33a7bf30c69eed3dca62d4f6a9d953b6a7af4f5a9ead3d4a7a74f4a9e8d3d0a79f4f3a9e6d3cca7974f2a9e4d3c8a78f4f1a9e2d3c4a786d1ebfffc1528f66e9be3eb4d1f8e31066641453b5a719366a99d5311a5d14afe94b526da489486e8f951c9a34145de8a75125a1f9434e8555081a0b140be8034fdd9f693e2e7b14f399e213b9e9ecccd6900d05e5d73b45d5b989ced0551a19271033dc333417899f9fffe6414cfd9a3d348a691d3689a494d9a690d364a6c74d8a9b0d360a6bf4d7a9aed35ca6b74d6a9acd358a6af4d5a9aad354a6a74d4a9a8d350a69f4d3a9a6d34ca6974d2a9a4d3488335fffe6054c8398b533fa6a64cac9a4b4f629d9d38e99ab4cf2989d2eaa5834a62937d246a43b47d28e5d1a2a2f34542893d0fea1ab42b2841d05aa06340227efcfb69f1b3d9279dcf129dd34d966ccc80982f6eb91a2cadc84e6e8298d0a938419e6198a092c1268e85fffe3b647928f0f1ed65b34cad99ff35e2693cd769a9d33e66b9cd729ae335c26b7cd6e9adb35b26b5cd6a9ad335a26b3cd669acb35926b1cd629ac335826afcd5e9abb35726adc19b90110547fffc78e90571d066cec6ef9aa534a26804cd7995d321662e4c36981b2f925ddcb9296d32d0258bcaee958b2a72539ca4a944327e24e7c9a692fb2552495c90291b322c2443c85ea76f35d23d84120751ed01d6bc26e740ac671499a0ca30c25fffe080b40982571e3e62fc0ff8f1934a66bacd509aef36826cfcd799bdf36726cdcdec9bd737aa6f4cde89bcf379a6f2cde49bc7378a6f0cde09bbf377a6eecddc9bb7376a6eccdd89baf375a0ce345e8fb9fffe081c82d816736866be4d539a55340666c4caf990d317661a4c0b97c52ee65c84b67967d2c565764ac3953529c65244a1f93ed27364d2497b92a524a648048d7915d221642e53de9be31eea093ba986810b5dd373205533884ccc6510611fffe820602fc1508de132c637946f1a7b71ba69da53e0a7c3501ea035405a809500ea015401a8014ffe9ff53fda7f94fee9fd53f9a7f14fde9fb53f5a7e94fce9f953f1a7e14fbe9f753eda7d9fffe405a07c8f69040a3eecded8e3301869f1d3baa7254da69a05317a5dd4b1694e5273a49548868fc51cfa34d45f68aa512ba20543668585087a0bd40d68064fe39f753e467b44f3f9e2d3bb6a04cd2690530685d75347e5bdc9d750661a3b275434643447fff74911eda416482e991120ca6cf4d7a9b47368a6f9cda49c3537c270c4dee9c2d385670a4e139c2538467084e0f9c1d38367064e0b9c1538267044e079c0d38167024e039c0538067004dffffff201dd60c7b78fb537e63a1cda59af735566964d0399b532ca644cc60986f303a5f2cbbc97272daa5a0cb1895df2b1a54eca749497288a4fcc9d0934f25fa4aac92c9207236a458c88890bf4ee270cc82f833ae92da3eadec4eb68328d1c93a81a2e1a19d4cffff82a71e423ec4cdb8fbd4f92a064177a8115212a41d482a9035202a3fd47ea8fb51f2a3dd47aa8f351e2a3bd476a8eb51d2a39d472a8e351c2a37d46ea8db51b2a35d46aa8d351a2a33ffff75d10552094c7948fc7385e405540aa7cb4eee9c9d36aa6834c62977d2c6a53b49d2925d222a3f347428d3d17ea2ab44b2881d0daa163422282fd036a01b3f927ddcf929ed33d0278bceeea90f35fa415419f7534d2096f8a760419e68f89d68d1c0d17fffe0be480c902120366825460a81b5179d5ed45ca8b7516aa2cd458a8af515aa2ad454a8a7514aa28d450a89f513aa26d44ca897512aa24d448a88f511aa22d444a887510aa20d440a87f50fbfffc1808fbeea523c6d4859be9203aa05d3e2a7734e429b3d33ea62b4bb2961d29aa4e3492290fd1f6a39b46928bdd152a253440286bd0aea10b4172819d00a9fc33ee27c7cf669e7b3c52775d45d9c3920c60cf3abf6906b7c93b0a0d0347e4eb868e868c74e9fffe082c7938f2d34b6a07545fa911521aa5754ada91352aea5554a9a951529ea5354a5a949528ea5154a1a941527ea4f549da939526ea4d5499a931525ea4b5495a929524ea495491a920ebae6d3c1a48f79fffea455461906b503e9f353bda7294dae9a15319a5e14b1e94f5275a499488e8fd51d1a35145fe8ab512da209436e8595089a0c140de8074fe59f793e4e7b54f419e313bbea59ce228f2b0411d38b3e25aa29b01017999e261a31f02f5c830fffeeb020d04d569d8cd1fe7104df29c3d38767604e1b9d7d3af675e4ebb9d753ae675c4eb79d6d3ad675a4eb39d653ac67584eaf9d5d3ab67564eab9d553aa67544ea79d4d3a967524ea3ffff05f63f0340a9c3f37ddd4dcda89aff355e6974d0599b932ce6454c619871303e5f34bbd97292dae5a14b1995e12b1e54f4a759499288e4fd49d1935125fe4ab492d9209236e459488990c152b275fc8338344eb11a402def4ebc8334d1e13ab1a341a26408c17fffff37ee6fd4e9d82f53a6e6fb4df59d313a5e74b4e959d293a4e7494e919d213a3e7474e8d9d193a2e7454e899d113a1e7434e859d093a0e7414e819d0139fe73f4e7d9cf939ee73d4ec3ffff1f960964e239bf902c66d54d819ab134be6834cdd9969322e6314c3998212f9e5df4b9596d92d0e58d4af195912a7e53b4a4d944927ee4e949a99301255e497490591b922ce4454861a9613a6a407c17e75d8d1716e5a73a415268609c38cf60ccbfffe74ccea09d3d3b06a9753bcaa5954aea955529aa51549ea935525aa49548ea915521aa41547ea8f551daa39546ea8d5519aa31545ea8b5515aa29544ea895511aa21543ea87550daa19542ffffce9f9b013892a5ad48ca8c736a6a08d3e8a77f4e5a9b6d344a6374bca964d2a0a4ef493a912d1fca3a746aa8c0d158a25f441a86ed0b4a117418a81cd0109fcf3efa7cacf6c9e873c6a778d5309d9120de0d33ac36908b7cd3b120d134804ebc68f068dffff05563f0d5078fcd5416a58d503aa055406a8054ffa9fd53f6a7e54fba9f553e6a7c54f7a9ed53d6a7a54f3a9e553c6a7854efa9dd53b6a7654eba9d553a6a7454e7a9cd5396a7254e3a9c5fffea98c1568f7152daa46d4648fc9504a9f4d3c0a72f4dba9a2d31ca5e74b2a950d278a49f489a8fed1d4a357460a8acd130a20f437a85ad08ca0c740ea808cfe89f7f3e5a7b6cf449e373bcaa824ec79071069dd76b4855be89d8d0691a412760347c3477fff8fcf39de73b4e759ce91f8a7394e719ce139be7374e6d9cd939ae7354e699cd1399e7334e659cc9398e7314e619cc1397e72f4e5d9cb9396e72d4e599cb1395e72b4e559ca9394e7294e519d933a8bfffc7bd9c4b37fa3a24dac9b07356a698cd0899bf32da646cc649877304a5f4cbc0972f2dba5a2cb1c95e72b2a550ca78949f289a4fec9d49357260a4acc930920f237a45ac88c90c7542273cc7e882aeeb19a1aada44e268208cf89360199e18f9d77ffff762cec55d8a3b1375d2ec45d883b0f761cec35d863b0b7614ec25d843b07760cec15d823b037604ec05d803aff75fcebf5d7e3afb75f4ebe5d7c3af775ecebd5d7a3af375e4ebc5d787fff75dceb15d4b3a737494e86dcfc39cf734ce5f5caa392b7204e365c58388770bce0d5c0637e36f74de45bb4373f6e2cdbb5b62369b6ce4d925b1035f76b9cd695abe35536a54d405a6c34afaa5b3b1241a41a37624d2056f8275f419c68f49d60d1b0d153757fffcdd39ba537466e83a1c9b9d37366e64dcb9b9537266e44dc79b8d37166e24dc39b8537066e04dbf9b7d36f66de4dbb9b7536e66dc4db79b6d36d66da4db39b6536c66d84daf9b5d36b67614ea19cf1fffe7134dfd744336ae6c14d599a61341e66f4cb59919318e61d4c1197d12efe5cb4b6d96892c6e5794ac9954129de5274a2593f9274e4d5498192b124be48348dd9169222e43154af9ba91efa0953a9c6816b5e9374a058338e4cd86528614ffff1c6aa1dd43a906d50e2a1bd436a86b50d2a19d432a86350c2a17d42ea85b50b2a15d42aa85350a2a13d426a84b5092a11d422a8435082a0fd41ea83b5072a0dd41aa8335062a0bd416a82bfffea97d5068f7752d2a45d4628e3750429f3d3bea72b4db29a1d31aa5e34b2294fd276a49b48928fdd1d2a35346028abd12ea20b4372859d08aa0c340e2807cfe69f7b3e527b5cf429e333bc2a1cceca90730695d8bb4865bea9d910699a4227623480347ffff825b537ea6f54dda9b952caa6d54d9a9b1535ea6b54d5a9a9534ea6954d1a9a1533ea6754cda999532ea6554c9a991531ea6354c5a989530ea6154c1a98152fea5f54bda97952eea5d54b9835154caa84ffffa96f523aa32d43ca8274faa9e0d398a6df4d1a98ed2f4a5974a8a93cd250a44f47fa8ead1aca307456a898d108a1bf42da846d064a077404a7f4cfc09f2f3dba7a2cf1c9de75382713c7bf825cea75a062d7b4dd48164ce41337194c18567284e4f9c9d39367264e4bffff39267244e479c8d39167224e439c8539067204e3f9c7d38f671e4e3b9c7538e671c4e379c6d38d671a4e339c6538c67184e2f9c5d38b67164e2b9c5538a67144ec59d3939cffffce219bf1373e6d34d7d9aa934ae6814cd99961321e62f4c3598192f8e5dd4b9196d12cfe58b4aed95892a6e5394a49944127de4e749a592f9254e495490191b122be443485da9b7392a3dcc128752ed0196baa6e440a667089988ca00c1ffffeaadd55aaab35562aabd556aaab5552aa9d552aaa35542aa7d54eaa9b5532aa5d54aaa935522aa3d546aa8b5512aa1d542aa835502a9fd53eaa7b54f2a9dd53aaa7354e2a9bd536aa6b54d3fffd533aa155386a5c548fa8cd50f6a0a53eba7854e669b85347a63d4bd696652a3a4f5494691451ffa3ad46b68c2515ba265442687050b7a11d419681e50139fd53f067cc4f6f9e8d3c7677a555c9d9720ea0d4bb18690eb7d93b2a0d434864ec86908690
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 21853 22325)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 21853 22325 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n87 := eval% (catRows 21853 (row 13 41 41 P) 87 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n87eq : catRows 21853 (row 13 41 41 P) 87 0 = block0n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block87n87 := eval% (catRows 21853 (row 13 41 41 P) 87 87)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block87n87eq : catRows 21853 (row 13 41 41 P) 87 87 = block87n87 := by decide +kernel
def block0n174 := block0n87 + (block87n87 <<< 1901211)
theorem block0n174eq : catRows 21853 (row 13 41 41 P) 174 0 = block0n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 0 block0n87 block87n87 block0n87eq block87n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block174n87 := eval% (catRows 21853 (row 13 41 41 P) 87 174)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block174n87eq : catRows 21853 (row 13 41 41 P) 87 174 = block174n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block261n87 := eval% (catRows 21853 (row 13 41 41 P) 87 261)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block261n87eq : catRows 21853 (row 13 41 41 P) 87 261 = block261n87 := by decide +kernel
def block174n174 := block174n87 + (block261n87 <<< 1901211)
theorem block174n174eq : catRows 21853 (row 13 41 41 P) 174 174 = block174n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 174 block174n87 block261n87 block174n87eq block261n87eq
def block0n348 := block0n174 + (block174n174 <<< 3802422)
theorem block0n348eq : catRows 21853 (row 13 41 41 P) 348 0 = block0n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 0 block0n174 block174n174 block0n174eq block174n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block348n87 := eval% (catRows 21853 (row 13 41 41 P) 87 348)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block348n87eq : catRows 21853 (row 13 41 41 P) 87 348 = block348n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block435n87 := eval% (catRows 21853 (row 13 41 41 P) 87 435)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block435n87eq : catRows 21853 (row 13 41 41 P) 87 435 = block435n87 := by decide +kernel
def block348n174 := block348n87 + (block435n87 <<< 1901211)
theorem block348n174eq : catRows 21853 (row 13 41 41 P) 174 348 = block348n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 348 block348n87 block435n87 block348n87eq block435n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block522n87 := eval% (catRows 21853 (row 13 41 41 P) 87 522)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block522n87eq : catRows 21853 (row 13 41 41 P) 87 522 = block522n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block609n88 := eval% (catRows 21853 (row 13 41 41 P) 88 609)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block609n88eq : catRows 21853 (row 13 41 41 P) 88 609 = block609n88 := by decide +kernel
def block522n175 := block522n87 + (block609n88 <<< 1901211)
theorem block522n175eq : catRows 21853 (row 13 41 41 P) 175 522 = block522n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 522 block522n87 block609n88 block522n87eq block609n88eq
def block348n349 := block348n174 + (block522n175 <<< 3802422)
theorem block348n349eq : catRows 21853 (row 13 41 41 P) 349 348 = block348n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 348 block348n174 block522n175 block348n174eq block522n175eq
def block0n697 := block0n348 + (block348n349 <<< 7604844)
theorem block0n697eq : catRows 21853 (row 13 41 41 P) 697 0 = block0n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 0 block0n348 block348n349 block0n348eq block348n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block697n87 := eval% (catRows 21853 (row 13 41 41 P) 87 697)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block697n87eq : catRows 21853 (row 13 41 41 P) 87 697 = block697n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block784n87 := eval% (catRows 21853 (row 13 41 41 P) 87 784)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block784n87eq : catRows 21853 (row 13 41 41 P) 87 784 = block784n87 := by decide +kernel
def block697n174 := block697n87 + (block784n87 <<< 1901211)
theorem block697n174eq : catRows 21853 (row 13 41 41 P) 174 697 = block697n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 697 block697n87 block784n87 block697n87eq block784n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block871n87 := eval% (catRows 21853 (row 13 41 41 P) 87 871)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block871n87eq : catRows 21853 (row 13 41 41 P) 87 871 = block871n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block958n88 := eval% (catRows 21853 (row 13 41 41 P) 88 958)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block958n88eq : catRows 21853 (row 13 41 41 P) 88 958 = block958n88 := by decide +kernel
def block871n175 := block871n87 + (block958n88 <<< 1901211)
theorem block871n175eq : catRows 21853 (row 13 41 41 P) 175 871 = block871n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 871 block871n87 block958n88 block871n87eq block958n88eq
def block697n349 := block697n174 + (block871n175 <<< 3802422)
theorem block697n349eq : catRows 21853 (row 13 41 41 P) 349 697 = block697n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 697 block697n174 block871n175 block697n174eq block871n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1046n87 := eval% (catRows 21853 (row 13 41 41 P) 87 1046)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1046n87eq : catRows 21853 (row 13 41 41 P) 87 1046 = block1046n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1133n87 := eval% (catRows 21853 (row 13 41 41 P) 87 1133)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1133n87eq : catRows 21853 (row 13 41 41 P) 87 1133 = block1133n87 := by decide +kernel
def block1046n174 := block1046n87 + (block1133n87 <<< 1901211)
theorem block1046n174eq : catRows 21853 (row 13 41 41 P) 174 1046 = block1046n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 1046 block1046n87 block1133n87 block1046n87eq block1133n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1220n87 := eval% (catRows 21853 (row 13 41 41 P) 87 1220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1220n87eq : catRows 21853 (row 13 41 41 P) 87 1220 = block1220n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1307n88 := eval% (catRows 21853 (row 13 41 41 P) 88 1307)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1307n88eq : catRows 21853 (row 13 41 41 P) 88 1307 = block1307n88 := by decide +kernel
def block1220n175 := block1220n87 + (block1307n88 <<< 1901211)
theorem block1220n175eq : catRows 21853 (row 13 41 41 P) 175 1220 = block1220n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 1220 block1220n87 block1307n88 block1220n87eq block1307n88eq
def block1046n349 := block1046n174 + (block1220n175 <<< 3802422)
theorem block1046n349eq : catRows 21853 (row 13 41 41 P) 349 1046 = block1046n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 1046 block1046n174 block1220n175 block1046n174eq block1220n175eq
def block697n698 := block697n349 + (block1046n349 <<< 7626697)
theorem block697n698eq : catRows 21853 (row 13 41 41 P) 698 697 = block697n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 697 block697n349 block1046n349 block697n349eq block1046n349eq
def block0n1395 := block0n697 + (block697n698 <<< 15231541)
theorem block0n1395eq : catRows 21853 (row 13 41 41 P) 1395 0 = block0n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 0 block0n697 block697n698 block0n697eq block697n698eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1395n87 := eval% (catRows 21853 (row 13 41 41 P) 87 1395)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1395n87eq : catRows 21853 (row 13 41 41 P) 87 1395 = block1395n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1482n87 := eval% (catRows 21853 (row 13 41 41 P) 87 1482)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1482n87eq : catRows 21853 (row 13 41 41 P) 87 1482 = block1482n87 := by decide +kernel
def block1395n174 := block1395n87 + (block1482n87 <<< 1901211)
theorem block1395n174eq : catRows 21853 (row 13 41 41 P) 174 1395 = block1395n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 1395 block1395n87 block1482n87 block1395n87eq block1482n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1569n87 := eval% (catRows 21853 (row 13 41 41 P) 87 1569)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1569n87eq : catRows 21853 (row 13 41 41 P) 87 1569 = block1569n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1656n87 := eval% (catRows 21853 (row 13 41 41 P) 87 1656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1656n87eq : catRows 21853 (row 13 41 41 P) 87 1656 = block1656n87 := by decide +kernel
def block1569n174 := block1569n87 + (block1656n87 <<< 1901211)
theorem block1569n174eq : catRows 21853 (row 13 41 41 P) 174 1569 = block1569n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 1569 block1569n87 block1656n87 block1569n87eq block1656n87eq
def block1395n348 := block1395n174 + (block1569n174 <<< 3802422)
theorem block1395n348eq : catRows 21853 (row 13 41 41 P) 348 1395 = block1395n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 1395 block1395n174 block1569n174 block1395n174eq block1569n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1743n87 := eval% (catRows 21853 (row 13 41 41 P) 87 1743)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1743n87eq : catRows 21853 (row 13 41 41 P) 87 1743 = block1743n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1830n87 := eval% (catRows 21853 (row 13 41 41 P) 87 1830)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1830n87eq : catRows 21853 (row 13 41 41 P) 87 1830 = block1830n87 := by decide +kernel
def block1743n174 := block1743n87 + (block1830n87 <<< 1901211)
theorem block1743n174eq : catRows 21853 (row 13 41 41 P) 174 1743 = block1743n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 1743 block1743n87 block1830n87 block1743n87eq block1830n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1917n87 := eval% (catRows 21853 (row 13 41 41 P) 87 1917)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1917n87eq : catRows 21853 (row 13 41 41 P) 87 1917 = block1917n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2004n88 := eval% (catRows 21853 (row 13 41 41 P) 88 2004)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2004n88eq : catRows 21853 (row 13 41 41 P) 88 2004 = block2004n88 := by decide +kernel
def block1917n175 := block1917n87 + (block2004n88 <<< 1901211)
theorem block1917n175eq : catRows 21853 (row 13 41 41 P) 175 1917 = block1917n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 1917 block1917n87 block2004n88 block1917n87eq block2004n88eq
def block1743n349 := block1743n174 + (block1917n175 <<< 3802422)
theorem block1743n349eq : catRows 21853 (row 13 41 41 P) 349 1743 = block1743n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 1743 block1743n174 block1917n175 block1743n174eq block1917n175eq
def block1395n697 := block1395n348 + (block1743n349 <<< 7604844)
theorem block1395n697eq : catRows 21853 (row 13 41 41 P) 697 1395 = block1395n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 1395 block1395n348 block1743n349 block1395n348eq block1743n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2092n87 := eval% (catRows 21853 (row 13 41 41 P) 87 2092)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2092n87eq : catRows 21853 (row 13 41 41 P) 87 2092 = block2092n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2179n87 := eval% (catRows 21853 (row 13 41 41 P) 87 2179)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2179n87eq : catRows 21853 (row 13 41 41 P) 87 2179 = block2179n87 := by decide +kernel
def block2092n174 := block2092n87 + (block2179n87 <<< 1901211)
theorem block2092n174eq : catRows 21853 (row 13 41 41 P) 174 2092 = block2092n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 2092 block2092n87 block2179n87 block2092n87eq block2179n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2266n87 := eval% (catRows 21853 (row 13 41 41 P) 87 2266)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2266n87eq : catRows 21853 (row 13 41 41 P) 87 2266 = block2266n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2353n88 := eval% (catRows 21853 (row 13 41 41 P) 88 2353)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2353n88eq : catRows 21853 (row 13 41 41 P) 88 2353 = block2353n88 := by decide +kernel
def block2266n175 := block2266n87 + (block2353n88 <<< 1901211)
theorem block2266n175eq : catRows 21853 (row 13 41 41 P) 175 2266 = block2266n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 2266 block2266n87 block2353n88 block2266n87eq block2353n88eq
def block2092n349 := block2092n174 + (block2266n175 <<< 3802422)
theorem block2092n349eq : catRows 21853 (row 13 41 41 P) 349 2092 = block2092n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 2092 block2092n174 block2266n175 block2092n174eq block2266n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2441n87 := eval% (catRows 21853 (row 13 41 41 P) 87 2441)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2441n87eq : catRows 21853 (row 13 41 41 P) 87 2441 = block2441n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2528n87 := eval% (catRows 21853 (row 13 41 41 P) 87 2528)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2528n87eq : catRows 21853 (row 13 41 41 P) 87 2528 = block2528n87 := by decide +kernel
def block2441n174 := block2441n87 + (block2528n87 <<< 1901211)
theorem block2441n174eq : catRows 21853 (row 13 41 41 P) 174 2441 = block2441n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 2441 block2441n87 block2528n87 block2441n87eq block2528n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2615n87 := eval% (catRows 21853 (row 13 41 41 P) 87 2615)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2615n87eq : catRows 21853 (row 13 41 41 P) 87 2615 = block2615n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2702n88 := eval% (catRows 21853 (row 13 41 41 P) 88 2702)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2702n88eq : catRows 21853 (row 13 41 41 P) 88 2702 = block2702n88 := by decide +kernel
def block2615n175 := block2615n87 + (block2702n88 <<< 1901211)
theorem block2615n175eq : catRows 21853 (row 13 41 41 P) 175 2615 = block2615n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 2615 block2615n87 block2702n88 block2615n87eq block2702n88eq
def block2441n349 := block2441n174 + (block2615n175 <<< 3802422)
theorem block2441n349eq : catRows 21853 (row 13 41 41 P) 349 2441 = block2441n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 2441 block2441n174 block2615n175 block2441n174eq block2615n175eq
def block2092n698 := block2092n349 + (block2441n349 <<< 7626697)
theorem block2092n698eq : catRows 21853 (row 13 41 41 P) 698 2092 = block2092n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 2092 block2092n349 block2441n349 block2092n349eq block2441n349eq
def block1395n1395 := block1395n697 + (block2092n698 <<< 15231541)
theorem block1395n1395eq : catRows 21853 (row 13 41 41 P) 1395 1395 = block1395n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 1395 block1395n697 block2092n698 block1395n697eq block2092n698eq
def block0n2790 := block0n1395 + (block1395n1395 <<< 30484935)
theorem block0n2790eq : catRows 21853 (row 13 41 41 P) 2790 0 = block0n2790 :=
  PivotSteps.join 21853 (row 13 41 41 P) 1395 1395 0 block0n1395 block1395n1395 block0n1395eq block1395n1395eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2790n87 := eval% (catRows 21853 (row 13 41 41 P) 87 2790)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2790n87eq : catRows 21853 (row 13 41 41 P) 87 2790 = block2790n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2877n87 := eval% (catRows 21853 (row 13 41 41 P) 87 2877)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2877n87eq : catRows 21853 (row 13 41 41 P) 87 2877 = block2877n87 := by decide +kernel
def block2790n174 := block2790n87 + (block2877n87 <<< 1901211)
theorem block2790n174eq : catRows 21853 (row 13 41 41 P) 174 2790 = block2790n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 2790 block2790n87 block2877n87 block2790n87eq block2877n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2964n87 := eval% (catRows 21853 (row 13 41 41 P) 87 2964)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2964n87eq : catRows 21853 (row 13 41 41 P) 87 2964 = block2964n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3051n87 := eval% (catRows 21853 (row 13 41 41 P) 87 3051)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3051n87eq : catRows 21853 (row 13 41 41 P) 87 3051 = block3051n87 := by decide +kernel
def block2964n174 := block2964n87 + (block3051n87 <<< 1901211)
theorem block2964n174eq : catRows 21853 (row 13 41 41 P) 174 2964 = block2964n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 2964 block2964n87 block3051n87 block2964n87eq block3051n87eq
def block2790n348 := block2790n174 + (block2964n174 <<< 3802422)
theorem block2790n348eq : catRows 21853 (row 13 41 41 P) 348 2790 = block2790n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 2790 block2790n174 block2964n174 block2790n174eq block2964n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3138n87 := eval% (catRows 21853 (row 13 41 41 P) 87 3138)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3138n87eq : catRows 21853 (row 13 41 41 P) 87 3138 = block3138n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3225n87 := eval% (catRows 21853 (row 13 41 41 P) 87 3225)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3225n87eq : catRows 21853 (row 13 41 41 P) 87 3225 = block3225n87 := by decide +kernel
def block3138n174 := block3138n87 + (block3225n87 <<< 1901211)
theorem block3138n174eq : catRows 21853 (row 13 41 41 P) 174 3138 = block3138n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 3138 block3138n87 block3225n87 block3138n87eq block3225n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3312n87 := eval% (catRows 21853 (row 13 41 41 P) 87 3312)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3312n87eq : catRows 21853 (row 13 41 41 P) 87 3312 = block3312n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3399n88 := eval% (catRows 21853 (row 13 41 41 P) 88 3399)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3399n88eq : catRows 21853 (row 13 41 41 P) 88 3399 = block3399n88 := by decide +kernel
def block3312n175 := block3312n87 + (block3399n88 <<< 1901211)
theorem block3312n175eq : catRows 21853 (row 13 41 41 P) 175 3312 = block3312n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 3312 block3312n87 block3399n88 block3312n87eq block3399n88eq
def block3138n349 := block3138n174 + (block3312n175 <<< 3802422)
theorem block3138n349eq : catRows 21853 (row 13 41 41 P) 349 3138 = block3138n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 3138 block3138n174 block3312n175 block3138n174eq block3312n175eq
def block2790n697 := block2790n348 + (block3138n349 <<< 7604844)
theorem block2790n697eq : catRows 21853 (row 13 41 41 P) 697 2790 = block2790n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 2790 block2790n348 block3138n349 block2790n348eq block3138n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3487n87 := eval% (catRows 21853 (row 13 41 41 P) 87 3487)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3487n87eq : catRows 21853 (row 13 41 41 P) 87 3487 = block3487n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3574n87 := eval% (catRows 21853 (row 13 41 41 P) 87 3574)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3574n87eq : catRows 21853 (row 13 41 41 P) 87 3574 = block3574n87 := by decide +kernel
def block3487n174 := block3487n87 + (block3574n87 <<< 1901211)
theorem block3487n174eq : catRows 21853 (row 13 41 41 P) 174 3487 = block3487n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 3487 block3487n87 block3574n87 block3487n87eq block3574n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3661n87 := eval% (catRows 21853 (row 13 41 41 P) 87 3661)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3661n87eq : catRows 21853 (row 13 41 41 P) 87 3661 = block3661n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3748n88 := eval% (catRows 21853 (row 13 41 41 P) 88 3748)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3748n88eq : catRows 21853 (row 13 41 41 P) 88 3748 = block3748n88 := by decide +kernel
def block3661n175 := block3661n87 + (block3748n88 <<< 1901211)
theorem block3661n175eq : catRows 21853 (row 13 41 41 P) 175 3661 = block3661n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 3661 block3661n87 block3748n88 block3661n87eq block3748n88eq
def block3487n349 := block3487n174 + (block3661n175 <<< 3802422)
theorem block3487n349eq : catRows 21853 (row 13 41 41 P) 349 3487 = block3487n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 3487 block3487n174 block3661n175 block3487n174eq block3661n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3836n87 := eval% (catRows 21853 (row 13 41 41 P) 87 3836)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3836n87eq : catRows 21853 (row 13 41 41 P) 87 3836 = block3836n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3923n87 := eval% (catRows 21853 (row 13 41 41 P) 87 3923)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3923n87eq : catRows 21853 (row 13 41 41 P) 87 3923 = block3923n87 := by decide +kernel
def block3836n174 := block3836n87 + (block3923n87 <<< 1901211)
theorem block3836n174eq : catRows 21853 (row 13 41 41 P) 174 3836 = block3836n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 3836 block3836n87 block3923n87 block3836n87eq block3923n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4010n87 := eval% (catRows 21853 (row 13 41 41 P) 87 4010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4010n87eq : catRows 21853 (row 13 41 41 P) 87 4010 = block4010n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4097n88 := eval% (catRows 21853 (row 13 41 41 P) 88 4097)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4097n88eq : catRows 21853 (row 13 41 41 P) 88 4097 = block4097n88 := by decide +kernel
def block4010n175 := block4010n87 + (block4097n88 <<< 1901211)
theorem block4010n175eq : catRows 21853 (row 13 41 41 P) 175 4010 = block4010n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 4010 block4010n87 block4097n88 block4010n87eq block4097n88eq
def block3836n349 := block3836n174 + (block4010n175 <<< 3802422)
theorem block3836n349eq : catRows 21853 (row 13 41 41 P) 349 3836 = block3836n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 3836 block3836n174 block4010n175 block3836n174eq block4010n175eq
def block3487n698 := block3487n349 + (block3836n349 <<< 7626697)
theorem block3487n698eq : catRows 21853 (row 13 41 41 P) 698 3487 = block3487n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 3487 block3487n349 block3836n349 block3487n349eq block3836n349eq
def block2790n1395 := block2790n697 + (block3487n698 <<< 15231541)
theorem block2790n1395eq : catRows 21853 (row 13 41 41 P) 1395 2790 = block2790n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 2790 block2790n697 block3487n698 block2790n697eq block3487n698eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4185n87 := eval% (catRows 21853 (row 13 41 41 P) 87 4185)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4185n87eq : catRows 21853 (row 13 41 41 P) 87 4185 = block4185n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4272n87 := eval% (catRows 21853 (row 13 41 41 P) 87 4272)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4272n87eq : catRows 21853 (row 13 41 41 P) 87 4272 = block4272n87 := by decide +kernel
def block4185n174 := block4185n87 + (block4272n87 <<< 1901211)
theorem block4185n174eq : catRows 21853 (row 13 41 41 P) 174 4185 = block4185n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 4185 block4185n87 block4272n87 block4185n87eq block4272n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4359n87 := eval% (catRows 21853 (row 13 41 41 P) 87 4359)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4359n87eq : catRows 21853 (row 13 41 41 P) 87 4359 = block4359n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4446n88 := eval% (catRows 21853 (row 13 41 41 P) 88 4446)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4446n88eq : catRows 21853 (row 13 41 41 P) 88 4446 = block4446n88 := by decide +kernel
def block4359n175 := block4359n87 + (block4446n88 <<< 1901211)
theorem block4359n175eq : catRows 21853 (row 13 41 41 P) 175 4359 = block4359n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 4359 block4359n87 block4446n88 block4359n87eq block4446n88eq
def block4185n349 := block4185n174 + (block4359n175 <<< 3802422)
theorem block4185n349eq : catRows 21853 (row 13 41 41 P) 349 4185 = block4185n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 4185 block4185n174 block4359n175 block4185n174eq block4359n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4534n87 := eval% (catRows 21853 (row 13 41 41 P) 87 4534)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4534n87eq : catRows 21853 (row 13 41 41 P) 87 4534 = block4534n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4621n87 := eval% (catRows 21853 (row 13 41 41 P) 87 4621)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4621n87eq : catRows 21853 (row 13 41 41 P) 87 4621 = block4621n87 := by decide +kernel
def block4534n174 := block4534n87 + (block4621n87 <<< 1901211)
theorem block4534n174eq : catRows 21853 (row 13 41 41 P) 174 4534 = block4534n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 4534 block4534n87 block4621n87 block4534n87eq block4621n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4708n87 := eval% (catRows 21853 (row 13 41 41 P) 87 4708)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4708n87eq : catRows 21853 (row 13 41 41 P) 87 4708 = block4708n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4795n88 := eval% (catRows 21853 (row 13 41 41 P) 88 4795)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4795n88eq : catRows 21853 (row 13 41 41 P) 88 4795 = block4795n88 := by decide +kernel
def block4708n175 := block4708n87 + (block4795n88 <<< 1901211)
theorem block4708n175eq : catRows 21853 (row 13 41 41 P) 175 4708 = block4708n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 4708 block4708n87 block4795n88 block4708n87eq block4795n88eq
def block4534n349 := block4534n174 + (block4708n175 <<< 3802422)
theorem block4534n349eq : catRows 21853 (row 13 41 41 P) 349 4534 = block4534n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 4534 block4534n174 block4708n175 block4534n174eq block4708n175eq
def block4185n698 := block4185n349 + (block4534n349 <<< 7626697)
theorem block4185n698eq : catRows 21853 (row 13 41 41 P) 698 4185 = block4185n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 4185 block4185n349 block4534n349 block4185n349eq block4534n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4883n87 := eval% (catRows 21853 (row 13 41 41 P) 87 4883)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4883n87eq : catRows 21853 (row 13 41 41 P) 87 4883 = block4883n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4970n87 := eval% (catRows 21853 (row 13 41 41 P) 87 4970)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4970n87eq : catRows 21853 (row 13 41 41 P) 87 4970 = block4970n87 := by decide +kernel
def block4883n174 := block4883n87 + (block4970n87 <<< 1901211)
theorem block4883n174eq : catRows 21853 (row 13 41 41 P) 174 4883 = block4883n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 4883 block4883n87 block4970n87 block4883n87eq block4970n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5057n87 := eval% (catRows 21853 (row 13 41 41 P) 87 5057)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5057n87eq : catRows 21853 (row 13 41 41 P) 87 5057 = block5057n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5144n88 := eval% (catRows 21853 (row 13 41 41 P) 88 5144)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5144n88eq : catRows 21853 (row 13 41 41 P) 88 5144 = block5144n88 := by decide +kernel
def block5057n175 := block5057n87 + (block5144n88 <<< 1901211)
theorem block5057n175eq : catRows 21853 (row 13 41 41 P) 175 5057 = block5057n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 5057 block5057n87 block5144n88 block5057n87eq block5144n88eq
def block4883n349 := block4883n174 + (block5057n175 <<< 3802422)
theorem block4883n349eq : catRows 21853 (row 13 41 41 P) 349 4883 = block4883n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 4883 block4883n174 block5057n175 block4883n174eq block5057n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5232n87 := eval% (catRows 21853 (row 13 41 41 P) 87 5232)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5232n87eq : catRows 21853 (row 13 41 41 P) 87 5232 = block5232n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5319n87 := eval% (catRows 21853 (row 13 41 41 P) 87 5319)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5319n87eq : catRows 21853 (row 13 41 41 P) 87 5319 = block5319n87 := by decide +kernel
def block5232n174 := block5232n87 + (block5319n87 <<< 1901211)
theorem block5232n174eq : catRows 21853 (row 13 41 41 P) 174 5232 = block5232n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 5232 block5232n87 block5319n87 block5232n87eq block5319n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5406n87 := eval% (catRows 21853 (row 13 41 41 P) 87 5406)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5406n87eq : catRows 21853 (row 13 41 41 P) 87 5406 = block5406n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5493n88 := eval% (catRows 21853 (row 13 41 41 P) 88 5493)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5493n88eq : catRows 21853 (row 13 41 41 P) 88 5493 = block5493n88 := by decide +kernel
def block5406n175 := block5406n87 + (block5493n88 <<< 1901211)
theorem block5406n175eq : catRows 21853 (row 13 41 41 P) 175 5406 = block5406n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 5406 block5406n87 block5493n88 block5406n87eq block5493n88eq
def block5232n349 := block5232n174 + (block5406n175 <<< 3802422)
theorem block5232n349eq : catRows 21853 (row 13 41 41 P) 349 5232 = block5232n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 5232 block5232n174 block5406n175 block5232n174eq block5406n175eq
def block4883n698 := block4883n349 + (block5232n349 <<< 7626697)
theorem block4883n698eq : catRows 21853 (row 13 41 41 P) 698 4883 = block4883n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 4883 block4883n349 block5232n349 block4883n349eq block5232n349eq
def block4185n1396 := block4185n698 + (block4883n698 <<< 15253394)
theorem block4185n1396eq : catRows 21853 (row 13 41 41 P) 1396 4185 = block4185n1396 :=
  PivotSteps.join 21853 (row 13 41 41 P) 698 698 4185 block4185n698 block4883n698 block4185n698eq block4883n698eq
def block2790n2791 := block2790n1395 + (block4185n1396 <<< 30484935)
theorem block2790n2791eq : catRows 21853 (row 13 41 41 P) 2791 2790 = block2790n2791 :=
  PivotSteps.join 21853 (row 13 41 41 P) 1395 1396 2790 block2790n1395 block4185n1396 block2790n1395eq block4185n1396eq
def block0n5581 := block0n2790 + (block2790n2791 <<< 60969870)
theorem block0n5581eq : catRows 21853 (row 13 41 41 P) 5581 0 = block0n5581 :=
  PivotSteps.join 21853 (row 13 41 41 P) 2790 2791 0 block0n2790 block2790n2791 block0n2790eq block2790n2791eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5581n87 := eval% (catRows 21853 (row 13 41 41 P) 87 5581)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5581n87eq : catRows 21853 (row 13 41 41 P) 87 5581 = block5581n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5668n87 := eval% (catRows 21853 (row 13 41 41 P) 87 5668)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5668n87eq : catRows 21853 (row 13 41 41 P) 87 5668 = block5668n87 := by decide +kernel
def block5581n174 := block5581n87 + (block5668n87 <<< 1901211)
theorem block5581n174eq : catRows 21853 (row 13 41 41 P) 174 5581 = block5581n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 5581 block5581n87 block5668n87 block5581n87eq block5668n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5755n87 := eval% (catRows 21853 (row 13 41 41 P) 87 5755)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5755n87eq : catRows 21853 (row 13 41 41 P) 87 5755 = block5755n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5842n87 := eval% (catRows 21853 (row 13 41 41 P) 87 5842)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5842n87eq : catRows 21853 (row 13 41 41 P) 87 5842 = block5842n87 := by decide +kernel
def block5755n174 := block5755n87 + (block5842n87 <<< 1901211)
theorem block5755n174eq : catRows 21853 (row 13 41 41 P) 174 5755 = block5755n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 5755 block5755n87 block5842n87 block5755n87eq block5842n87eq
def block5581n348 := block5581n174 + (block5755n174 <<< 3802422)
theorem block5581n348eq : catRows 21853 (row 13 41 41 P) 348 5581 = block5581n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 5581 block5581n174 block5755n174 block5581n174eq block5755n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5929n87 := eval% (catRows 21853 (row 13 41 41 P) 87 5929)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5929n87eq : catRows 21853 (row 13 41 41 P) 87 5929 = block5929n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6016n87 := eval% (catRows 21853 (row 13 41 41 P) 87 6016)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6016n87eq : catRows 21853 (row 13 41 41 P) 87 6016 = block6016n87 := by decide +kernel
def block5929n174 := block5929n87 + (block6016n87 <<< 1901211)
theorem block5929n174eq : catRows 21853 (row 13 41 41 P) 174 5929 = block5929n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 5929 block5929n87 block6016n87 block5929n87eq block6016n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6103n87 := eval% (catRows 21853 (row 13 41 41 P) 87 6103)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6103n87eq : catRows 21853 (row 13 41 41 P) 87 6103 = block6103n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6190n88 := eval% (catRows 21853 (row 13 41 41 P) 88 6190)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6190n88eq : catRows 21853 (row 13 41 41 P) 88 6190 = block6190n88 := by decide +kernel
def block6103n175 := block6103n87 + (block6190n88 <<< 1901211)
theorem block6103n175eq : catRows 21853 (row 13 41 41 P) 175 6103 = block6103n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 6103 block6103n87 block6190n88 block6103n87eq block6190n88eq
def block5929n349 := block5929n174 + (block6103n175 <<< 3802422)
theorem block5929n349eq : catRows 21853 (row 13 41 41 P) 349 5929 = block5929n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 5929 block5929n174 block6103n175 block5929n174eq block6103n175eq
def block5581n697 := block5581n348 + (block5929n349 <<< 7604844)
theorem block5581n697eq : catRows 21853 (row 13 41 41 P) 697 5581 = block5581n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 5581 block5581n348 block5929n349 block5581n348eq block5929n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6278n87 := eval% (catRows 21853 (row 13 41 41 P) 87 6278)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6278n87eq : catRows 21853 (row 13 41 41 P) 87 6278 = block6278n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6365n87 := eval% (catRows 21853 (row 13 41 41 P) 87 6365)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6365n87eq : catRows 21853 (row 13 41 41 P) 87 6365 = block6365n87 := by decide +kernel
def block6278n174 := block6278n87 + (block6365n87 <<< 1901211)
theorem block6278n174eq : catRows 21853 (row 13 41 41 P) 174 6278 = block6278n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 6278 block6278n87 block6365n87 block6278n87eq block6365n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6452n87 := eval% (catRows 21853 (row 13 41 41 P) 87 6452)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6452n87eq : catRows 21853 (row 13 41 41 P) 87 6452 = block6452n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6539n88 := eval% (catRows 21853 (row 13 41 41 P) 88 6539)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6539n88eq : catRows 21853 (row 13 41 41 P) 88 6539 = block6539n88 := by decide +kernel
def block6452n175 := block6452n87 + (block6539n88 <<< 1901211)
theorem block6452n175eq : catRows 21853 (row 13 41 41 P) 175 6452 = block6452n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 6452 block6452n87 block6539n88 block6452n87eq block6539n88eq
def block6278n349 := block6278n174 + (block6452n175 <<< 3802422)
theorem block6278n349eq : catRows 21853 (row 13 41 41 P) 349 6278 = block6278n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 6278 block6278n174 block6452n175 block6278n174eq block6452n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6627n87 := eval% (catRows 21853 (row 13 41 41 P) 87 6627)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6627n87eq : catRows 21853 (row 13 41 41 P) 87 6627 = block6627n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6714n87 := eval% (catRows 21853 (row 13 41 41 P) 87 6714)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6714n87eq : catRows 21853 (row 13 41 41 P) 87 6714 = block6714n87 := by decide +kernel
def block6627n174 := block6627n87 + (block6714n87 <<< 1901211)
theorem block6627n174eq : catRows 21853 (row 13 41 41 P) 174 6627 = block6627n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 6627 block6627n87 block6714n87 block6627n87eq block6714n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6801n87 := eval% (catRows 21853 (row 13 41 41 P) 87 6801)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6801n87eq : catRows 21853 (row 13 41 41 P) 87 6801 = block6801n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6888n88 := eval% (catRows 21853 (row 13 41 41 P) 88 6888)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6888n88eq : catRows 21853 (row 13 41 41 P) 88 6888 = block6888n88 := by decide +kernel
def block6801n175 := block6801n87 + (block6888n88 <<< 1901211)
theorem block6801n175eq : catRows 21853 (row 13 41 41 P) 175 6801 = block6801n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 6801 block6801n87 block6888n88 block6801n87eq block6888n88eq
def block6627n349 := block6627n174 + (block6801n175 <<< 3802422)
theorem block6627n349eq : catRows 21853 (row 13 41 41 P) 349 6627 = block6627n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 6627 block6627n174 block6801n175 block6627n174eq block6801n175eq
def block6278n698 := block6278n349 + (block6627n349 <<< 7626697)
theorem block6278n698eq : catRows 21853 (row 13 41 41 P) 698 6278 = block6278n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 6278 block6278n349 block6627n349 block6278n349eq block6627n349eq
def block5581n1395 := block5581n697 + (block6278n698 <<< 15231541)
theorem block5581n1395eq : catRows 21853 (row 13 41 41 P) 1395 5581 = block5581n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 5581 block5581n697 block6278n698 block5581n697eq block6278n698eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6976n87 := eval% (catRows 21853 (row 13 41 41 P) 87 6976)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6976n87eq : catRows 21853 (row 13 41 41 P) 87 6976 = block6976n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7063n87 := eval% (catRows 21853 (row 13 41 41 P) 87 7063)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7063n87eq : catRows 21853 (row 13 41 41 P) 87 7063 = block7063n87 := by decide +kernel
def block6976n174 := block6976n87 + (block7063n87 <<< 1901211)
theorem block6976n174eq : catRows 21853 (row 13 41 41 P) 174 6976 = block6976n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 6976 block6976n87 block7063n87 block6976n87eq block7063n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7150n87 := eval% (catRows 21853 (row 13 41 41 P) 87 7150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7150n87eq : catRows 21853 (row 13 41 41 P) 87 7150 = block7150n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7237n87 := eval% (catRows 21853 (row 13 41 41 P) 87 7237)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7237n87eq : catRows 21853 (row 13 41 41 P) 87 7237 = block7237n87 := by decide +kernel
def block7150n174 := block7150n87 + (block7237n87 <<< 1901211)
theorem block7150n174eq : catRows 21853 (row 13 41 41 P) 174 7150 = block7150n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 7150 block7150n87 block7237n87 block7150n87eq block7237n87eq
def block6976n348 := block6976n174 + (block7150n174 <<< 3802422)
theorem block6976n348eq : catRows 21853 (row 13 41 41 P) 348 6976 = block6976n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 6976 block6976n174 block7150n174 block6976n174eq block7150n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7324n87 := eval% (catRows 21853 (row 13 41 41 P) 87 7324)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7324n87eq : catRows 21853 (row 13 41 41 P) 87 7324 = block7324n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7411n87 := eval% (catRows 21853 (row 13 41 41 P) 87 7411)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7411n87eq : catRows 21853 (row 13 41 41 P) 87 7411 = block7411n87 := by decide +kernel
def block7324n174 := block7324n87 + (block7411n87 <<< 1901211)
theorem block7324n174eq : catRows 21853 (row 13 41 41 P) 174 7324 = block7324n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 7324 block7324n87 block7411n87 block7324n87eq block7411n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7498n87 := eval% (catRows 21853 (row 13 41 41 P) 87 7498)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7498n87eq : catRows 21853 (row 13 41 41 P) 87 7498 = block7498n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7585n88 := eval% (catRows 21853 (row 13 41 41 P) 88 7585)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7585n88eq : catRows 21853 (row 13 41 41 P) 88 7585 = block7585n88 := by decide +kernel
def block7498n175 := block7498n87 + (block7585n88 <<< 1901211)
theorem block7498n175eq : catRows 21853 (row 13 41 41 P) 175 7498 = block7498n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 7498 block7498n87 block7585n88 block7498n87eq block7585n88eq
def block7324n349 := block7324n174 + (block7498n175 <<< 3802422)
theorem block7324n349eq : catRows 21853 (row 13 41 41 P) 349 7324 = block7324n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 7324 block7324n174 block7498n175 block7324n174eq block7498n175eq
def block6976n697 := block6976n348 + (block7324n349 <<< 7604844)
theorem block6976n697eq : catRows 21853 (row 13 41 41 P) 697 6976 = block6976n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 6976 block6976n348 block7324n349 block6976n348eq block7324n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7673n87 := eval% (catRows 21853 (row 13 41 41 P) 87 7673)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7673n87eq : catRows 21853 (row 13 41 41 P) 87 7673 = block7673n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7760n87 := eval% (catRows 21853 (row 13 41 41 P) 87 7760)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7760n87eq : catRows 21853 (row 13 41 41 P) 87 7760 = block7760n87 := by decide +kernel
def block7673n174 := block7673n87 + (block7760n87 <<< 1901211)
theorem block7673n174eq : catRows 21853 (row 13 41 41 P) 174 7673 = block7673n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 7673 block7673n87 block7760n87 block7673n87eq block7760n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7847n87 := eval% (catRows 21853 (row 13 41 41 P) 87 7847)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7847n87eq : catRows 21853 (row 13 41 41 P) 87 7847 = block7847n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7934n88 := eval% (catRows 21853 (row 13 41 41 P) 88 7934)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7934n88eq : catRows 21853 (row 13 41 41 P) 88 7934 = block7934n88 := by decide +kernel
def block7847n175 := block7847n87 + (block7934n88 <<< 1901211)
theorem block7847n175eq : catRows 21853 (row 13 41 41 P) 175 7847 = block7847n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 7847 block7847n87 block7934n88 block7847n87eq block7934n88eq
def block7673n349 := block7673n174 + (block7847n175 <<< 3802422)
theorem block7673n349eq : catRows 21853 (row 13 41 41 P) 349 7673 = block7673n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 7673 block7673n174 block7847n175 block7673n174eq block7847n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8022n87 := eval% (catRows 21853 (row 13 41 41 P) 87 8022)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8022n87eq : catRows 21853 (row 13 41 41 P) 87 8022 = block8022n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8109n87 := eval% (catRows 21853 (row 13 41 41 P) 87 8109)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8109n87eq : catRows 21853 (row 13 41 41 P) 87 8109 = block8109n87 := by decide +kernel
def block8022n174 := block8022n87 + (block8109n87 <<< 1901211)
theorem block8022n174eq : catRows 21853 (row 13 41 41 P) 174 8022 = block8022n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 8022 block8022n87 block8109n87 block8022n87eq block8109n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8196n87 := eval% (catRows 21853 (row 13 41 41 P) 87 8196)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8196n87eq : catRows 21853 (row 13 41 41 P) 87 8196 = block8196n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8283n88 := eval% (catRows 21853 (row 13 41 41 P) 88 8283)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8283n88eq : catRows 21853 (row 13 41 41 P) 88 8283 = block8283n88 := by decide +kernel
def block8196n175 := block8196n87 + (block8283n88 <<< 1901211)
theorem block8196n175eq : catRows 21853 (row 13 41 41 P) 175 8196 = block8196n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 8196 block8196n87 block8283n88 block8196n87eq block8283n88eq
def block8022n349 := block8022n174 + (block8196n175 <<< 3802422)
theorem block8022n349eq : catRows 21853 (row 13 41 41 P) 349 8022 = block8022n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 8022 block8022n174 block8196n175 block8022n174eq block8196n175eq
def block7673n698 := block7673n349 + (block8022n349 <<< 7626697)
theorem block7673n698eq : catRows 21853 (row 13 41 41 P) 698 7673 = block7673n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 7673 block7673n349 block8022n349 block7673n349eq block8022n349eq
def block6976n1395 := block6976n697 + (block7673n698 <<< 15231541)
theorem block6976n1395eq : catRows 21853 (row 13 41 41 P) 1395 6976 = block6976n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 6976 block6976n697 block7673n698 block6976n697eq block7673n698eq
def block5581n2790 := block5581n1395 + (block6976n1395 <<< 30484935)
theorem block5581n2790eq : catRows 21853 (row 13 41 41 P) 2790 5581 = block5581n2790 :=
  PivotSteps.join 21853 (row 13 41 41 P) 1395 1395 5581 block5581n1395 block6976n1395 block5581n1395eq block6976n1395eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8371n87 := eval% (catRows 21853 (row 13 41 41 P) 87 8371)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8371n87eq : catRows 21853 (row 13 41 41 P) 87 8371 = block8371n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8458n87 := eval% (catRows 21853 (row 13 41 41 P) 87 8458)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8458n87eq : catRows 21853 (row 13 41 41 P) 87 8458 = block8458n87 := by decide +kernel
def block8371n174 := block8371n87 + (block8458n87 <<< 1901211)
theorem block8371n174eq : catRows 21853 (row 13 41 41 P) 174 8371 = block8371n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 8371 block8371n87 block8458n87 block8371n87eq block8458n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8545n87 := eval% (catRows 21853 (row 13 41 41 P) 87 8545)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8545n87eq : catRows 21853 (row 13 41 41 P) 87 8545 = block8545n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8632n87 := eval% (catRows 21853 (row 13 41 41 P) 87 8632)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8632n87eq : catRows 21853 (row 13 41 41 P) 87 8632 = block8632n87 := by decide +kernel
def block8545n174 := block8545n87 + (block8632n87 <<< 1901211)
theorem block8545n174eq : catRows 21853 (row 13 41 41 P) 174 8545 = block8545n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 8545 block8545n87 block8632n87 block8545n87eq block8632n87eq
def block8371n348 := block8371n174 + (block8545n174 <<< 3802422)
theorem block8371n348eq : catRows 21853 (row 13 41 41 P) 348 8371 = block8371n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 8371 block8371n174 block8545n174 block8371n174eq block8545n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8719n87 := eval% (catRows 21853 (row 13 41 41 P) 87 8719)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8719n87eq : catRows 21853 (row 13 41 41 P) 87 8719 = block8719n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8806n87 := eval% (catRows 21853 (row 13 41 41 P) 87 8806)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8806n87eq : catRows 21853 (row 13 41 41 P) 87 8806 = block8806n87 := by decide +kernel
def block8719n174 := block8719n87 + (block8806n87 <<< 1901211)
theorem block8719n174eq : catRows 21853 (row 13 41 41 P) 174 8719 = block8719n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 8719 block8719n87 block8806n87 block8719n87eq block8806n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8893n87 := eval% (catRows 21853 (row 13 41 41 P) 87 8893)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8893n87eq : catRows 21853 (row 13 41 41 P) 87 8893 = block8893n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8980n88 := eval% (catRows 21853 (row 13 41 41 P) 88 8980)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8980n88eq : catRows 21853 (row 13 41 41 P) 88 8980 = block8980n88 := by decide +kernel
def block8893n175 := block8893n87 + (block8980n88 <<< 1901211)
theorem block8893n175eq : catRows 21853 (row 13 41 41 P) 175 8893 = block8893n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 8893 block8893n87 block8980n88 block8893n87eq block8980n88eq
def block8719n349 := block8719n174 + (block8893n175 <<< 3802422)
theorem block8719n349eq : catRows 21853 (row 13 41 41 P) 349 8719 = block8719n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 8719 block8719n174 block8893n175 block8719n174eq block8893n175eq
def block8371n697 := block8371n348 + (block8719n349 <<< 7604844)
theorem block8371n697eq : catRows 21853 (row 13 41 41 P) 697 8371 = block8371n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 8371 block8371n348 block8719n349 block8371n348eq block8719n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9068n87 := eval% (catRows 21853 (row 13 41 41 P) 87 9068)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9068n87eq : catRows 21853 (row 13 41 41 P) 87 9068 = block9068n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9155n87 := eval% (catRows 21853 (row 13 41 41 P) 87 9155)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9155n87eq : catRows 21853 (row 13 41 41 P) 87 9155 = block9155n87 := by decide +kernel
def block9068n174 := block9068n87 + (block9155n87 <<< 1901211)
theorem block9068n174eq : catRows 21853 (row 13 41 41 P) 174 9068 = block9068n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 9068 block9068n87 block9155n87 block9068n87eq block9155n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9242n87 := eval% (catRows 21853 (row 13 41 41 P) 87 9242)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9242n87eq : catRows 21853 (row 13 41 41 P) 87 9242 = block9242n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9329n88 := eval% (catRows 21853 (row 13 41 41 P) 88 9329)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9329n88eq : catRows 21853 (row 13 41 41 P) 88 9329 = block9329n88 := by decide +kernel
def block9242n175 := block9242n87 + (block9329n88 <<< 1901211)
theorem block9242n175eq : catRows 21853 (row 13 41 41 P) 175 9242 = block9242n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 9242 block9242n87 block9329n88 block9242n87eq block9329n88eq
def block9068n349 := block9068n174 + (block9242n175 <<< 3802422)
theorem block9068n349eq : catRows 21853 (row 13 41 41 P) 349 9068 = block9068n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 9068 block9068n174 block9242n175 block9068n174eq block9242n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9417n87 := eval% (catRows 21853 (row 13 41 41 P) 87 9417)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9417n87eq : catRows 21853 (row 13 41 41 P) 87 9417 = block9417n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9504n87 := eval% (catRows 21853 (row 13 41 41 P) 87 9504)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9504n87eq : catRows 21853 (row 13 41 41 P) 87 9504 = block9504n87 := by decide +kernel
def block9417n174 := block9417n87 + (block9504n87 <<< 1901211)
theorem block9417n174eq : catRows 21853 (row 13 41 41 P) 174 9417 = block9417n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 9417 block9417n87 block9504n87 block9417n87eq block9504n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9591n87 := eval% (catRows 21853 (row 13 41 41 P) 87 9591)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9591n87eq : catRows 21853 (row 13 41 41 P) 87 9591 = block9591n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9678n88 := eval% (catRows 21853 (row 13 41 41 P) 88 9678)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9678n88eq : catRows 21853 (row 13 41 41 P) 88 9678 = block9678n88 := by decide +kernel
def block9591n175 := block9591n87 + (block9678n88 <<< 1901211)
theorem block9591n175eq : catRows 21853 (row 13 41 41 P) 175 9591 = block9591n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 9591 block9591n87 block9678n88 block9591n87eq block9678n88eq
def block9417n349 := block9417n174 + (block9591n175 <<< 3802422)
theorem block9417n349eq : catRows 21853 (row 13 41 41 P) 349 9417 = block9417n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 9417 block9417n174 block9591n175 block9417n174eq block9591n175eq
def block9068n698 := block9068n349 + (block9417n349 <<< 7626697)
theorem block9068n698eq : catRows 21853 (row 13 41 41 P) 698 9068 = block9068n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 9068 block9068n349 block9417n349 block9068n349eq block9417n349eq
def block8371n1395 := block8371n697 + (block9068n698 <<< 15231541)
theorem block8371n1395eq : catRows 21853 (row 13 41 41 P) 1395 8371 = block8371n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 8371 block8371n697 block9068n698 block8371n697eq block9068n698eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9766n87 := eval% (catRows 21853 (row 13 41 41 P) 87 9766)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9766n87eq : catRows 21853 (row 13 41 41 P) 87 9766 = block9766n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9853n87 := eval% (catRows 21853 (row 13 41 41 P) 87 9853)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9853n87eq : catRows 21853 (row 13 41 41 P) 87 9853 = block9853n87 := by decide +kernel
def block9766n174 := block9766n87 + (block9853n87 <<< 1901211)
theorem block9766n174eq : catRows 21853 (row 13 41 41 P) 174 9766 = block9766n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 9766 block9766n87 block9853n87 block9766n87eq block9853n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9940n87 := eval% (catRows 21853 (row 13 41 41 P) 87 9940)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9940n87eq : catRows 21853 (row 13 41 41 P) 87 9940 = block9940n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10027n88 := eval% (catRows 21853 (row 13 41 41 P) 88 10027)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10027n88eq : catRows 21853 (row 13 41 41 P) 88 10027 = block10027n88 := by decide +kernel
def block9940n175 := block9940n87 + (block10027n88 <<< 1901211)
theorem block9940n175eq : catRows 21853 (row 13 41 41 P) 175 9940 = block9940n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 9940 block9940n87 block10027n88 block9940n87eq block10027n88eq
def block9766n349 := block9766n174 + (block9940n175 <<< 3802422)
theorem block9766n349eq : catRows 21853 (row 13 41 41 P) 349 9766 = block9766n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 9766 block9766n174 block9940n175 block9766n174eq block9940n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10115n87 := eval% (catRows 21853 (row 13 41 41 P) 87 10115)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10115n87eq : catRows 21853 (row 13 41 41 P) 87 10115 = block10115n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10202n87 := eval% (catRows 21853 (row 13 41 41 P) 87 10202)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10202n87eq : catRows 21853 (row 13 41 41 P) 87 10202 = block10202n87 := by decide +kernel
def block10115n174 := block10115n87 + (block10202n87 <<< 1901211)
theorem block10115n174eq : catRows 21853 (row 13 41 41 P) 174 10115 = block10115n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 10115 block10115n87 block10202n87 block10115n87eq block10202n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10289n87 := eval% (catRows 21853 (row 13 41 41 P) 87 10289)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10289n87eq : catRows 21853 (row 13 41 41 P) 87 10289 = block10289n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10376n88 := eval% (catRows 21853 (row 13 41 41 P) 88 10376)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10376n88eq : catRows 21853 (row 13 41 41 P) 88 10376 = block10376n88 := by decide +kernel
def block10289n175 := block10289n87 + (block10376n88 <<< 1901211)
theorem block10289n175eq : catRows 21853 (row 13 41 41 P) 175 10289 = block10289n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 10289 block10289n87 block10376n88 block10289n87eq block10376n88eq
def block10115n349 := block10115n174 + (block10289n175 <<< 3802422)
theorem block10115n349eq : catRows 21853 (row 13 41 41 P) 349 10115 = block10115n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 10115 block10115n174 block10289n175 block10115n174eq block10289n175eq
def block9766n698 := block9766n349 + (block10115n349 <<< 7626697)
theorem block9766n698eq : catRows 21853 (row 13 41 41 P) 698 9766 = block9766n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 9766 block9766n349 block10115n349 block9766n349eq block10115n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10464n87 := eval% (catRows 21853 (row 13 41 41 P) 87 10464)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10464n87eq : catRows 21853 (row 13 41 41 P) 87 10464 = block10464n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10551n87 := eval% (catRows 21853 (row 13 41 41 P) 87 10551)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10551n87eq : catRows 21853 (row 13 41 41 P) 87 10551 = block10551n87 := by decide +kernel
def block10464n174 := block10464n87 + (block10551n87 <<< 1901211)
theorem block10464n174eq : catRows 21853 (row 13 41 41 P) 174 10464 = block10464n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 10464 block10464n87 block10551n87 block10464n87eq block10551n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10638n87 := eval% (catRows 21853 (row 13 41 41 P) 87 10638)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10638n87eq : catRows 21853 (row 13 41 41 P) 87 10638 = block10638n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10725n88 := eval% (catRows 21853 (row 13 41 41 P) 88 10725)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10725n88eq : catRows 21853 (row 13 41 41 P) 88 10725 = block10725n88 := by decide +kernel
def block10638n175 := block10638n87 + (block10725n88 <<< 1901211)
theorem block10638n175eq : catRows 21853 (row 13 41 41 P) 175 10638 = block10638n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 10638 block10638n87 block10725n88 block10638n87eq block10725n88eq
def block10464n349 := block10464n174 + (block10638n175 <<< 3802422)
theorem block10464n349eq : catRows 21853 (row 13 41 41 P) 349 10464 = block10464n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 10464 block10464n174 block10638n175 block10464n174eq block10638n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10813n87 := eval% (catRows 21853 (row 13 41 41 P) 87 10813)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10813n87eq : catRows 21853 (row 13 41 41 P) 87 10813 = block10813n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10900n87 := eval% (catRows 21853 (row 13 41 41 P) 87 10900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10900n87eq : catRows 21853 (row 13 41 41 P) 87 10900 = block10900n87 := by decide +kernel
def block10813n174 := block10813n87 + (block10900n87 <<< 1901211)
theorem block10813n174eq : catRows 21853 (row 13 41 41 P) 174 10813 = block10813n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 10813 block10813n87 block10900n87 block10813n87eq block10900n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10987n87 := eval% (catRows 21853 (row 13 41 41 P) 87 10987)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10987n87eq : catRows 21853 (row 13 41 41 P) 87 10987 = block10987n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11074n88 := eval% (catRows 21853 (row 13 41 41 P) 88 11074)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11074n88eq : catRows 21853 (row 13 41 41 P) 88 11074 = block11074n88 := by decide +kernel
def block10987n175 := block10987n87 + (block11074n88 <<< 1901211)
theorem block10987n175eq : catRows 21853 (row 13 41 41 P) 175 10987 = block10987n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 10987 block10987n87 block11074n88 block10987n87eq block11074n88eq
def block10813n349 := block10813n174 + (block10987n175 <<< 3802422)
theorem block10813n349eq : catRows 21853 (row 13 41 41 P) 349 10813 = block10813n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 10813 block10813n174 block10987n175 block10813n174eq block10987n175eq
def block10464n698 := block10464n349 + (block10813n349 <<< 7626697)
theorem block10464n698eq : catRows 21853 (row 13 41 41 P) 698 10464 = block10464n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 10464 block10464n349 block10813n349 block10464n349eq block10813n349eq
def block9766n1396 := block9766n698 + (block10464n698 <<< 15253394)
theorem block9766n1396eq : catRows 21853 (row 13 41 41 P) 1396 9766 = block9766n1396 :=
  PivotSteps.join 21853 (row 13 41 41 P) 698 698 9766 block9766n698 block10464n698 block9766n698eq block10464n698eq
def block8371n2791 := block8371n1395 + (block9766n1396 <<< 30484935)
theorem block8371n2791eq : catRows 21853 (row 13 41 41 P) 2791 8371 = block8371n2791 :=
  PivotSteps.join 21853 (row 13 41 41 P) 1395 1396 8371 block8371n1395 block9766n1396 block8371n1395eq block9766n1396eq
def block5581n5581 := block5581n2790 + (block8371n2791 <<< 60969870)
theorem block5581n5581eq : catRows 21853 (row 13 41 41 P) 5581 5581 = block5581n5581 :=
  PivotSteps.join 21853 (row 13 41 41 P) 2790 2791 5581 block5581n2790 block8371n2791 block5581n2790eq block8371n2791eq
def block0n11162 := block0n5581 + (block5581n5581 <<< 121961593)
theorem block0n11162eq : catRows 21853 (row 13 41 41 P) 11162 0 = block0n11162 :=
  PivotSteps.join 21853 (row 13 41 41 P) 5581 5581 0 block0n5581 block5581n5581 block0n5581eq block5581n5581eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11162n87 := eval% (catRows 21853 (row 13 41 41 P) 87 11162)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11162n87eq : catRows 21853 (row 13 41 41 P) 87 11162 = block11162n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11249n87 := eval% (catRows 21853 (row 13 41 41 P) 87 11249)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11249n87eq : catRows 21853 (row 13 41 41 P) 87 11249 = block11249n87 := by decide +kernel
def block11162n174 := block11162n87 + (block11249n87 <<< 1901211)
theorem block11162n174eq : catRows 21853 (row 13 41 41 P) 174 11162 = block11162n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 11162 block11162n87 block11249n87 block11162n87eq block11249n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11336n87 := eval% (catRows 21853 (row 13 41 41 P) 87 11336)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11336n87eq : catRows 21853 (row 13 41 41 P) 87 11336 = block11336n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11423n87 := eval% (catRows 21853 (row 13 41 41 P) 87 11423)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11423n87eq : catRows 21853 (row 13 41 41 P) 87 11423 = block11423n87 := by decide +kernel
def block11336n174 := block11336n87 + (block11423n87 <<< 1901211)
theorem block11336n174eq : catRows 21853 (row 13 41 41 P) 174 11336 = block11336n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 11336 block11336n87 block11423n87 block11336n87eq block11423n87eq
def block11162n348 := block11162n174 + (block11336n174 <<< 3802422)
theorem block11162n348eq : catRows 21853 (row 13 41 41 P) 348 11162 = block11162n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 11162 block11162n174 block11336n174 block11162n174eq block11336n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11510n87 := eval% (catRows 21853 (row 13 41 41 P) 87 11510)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11510n87eq : catRows 21853 (row 13 41 41 P) 87 11510 = block11510n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11597n87 := eval% (catRows 21853 (row 13 41 41 P) 87 11597)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11597n87eq : catRows 21853 (row 13 41 41 P) 87 11597 = block11597n87 := by decide +kernel
def block11510n174 := block11510n87 + (block11597n87 <<< 1901211)
theorem block11510n174eq : catRows 21853 (row 13 41 41 P) 174 11510 = block11510n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 11510 block11510n87 block11597n87 block11510n87eq block11597n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11684n87 := eval% (catRows 21853 (row 13 41 41 P) 87 11684)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11684n87eq : catRows 21853 (row 13 41 41 P) 87 11684 = block11684n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11771n88 := eval% (catRows 21853 (row 13 41 41 P) 88 11771)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11771n88eq : catRows 21853 (row 13 41 41 P) 88 11771 = block11771n88 := by decide +kernel
def block11684n175 := block11684n87 + (block11771n88 <<< 1901211)
theorem block11684n175eq : catRows 21853 (row 13 41 41 P) 175 11684 = block11684n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 11684 block11684n87 block11771n88 block11684n87eq block11771n88eq
def block11510n349 := block11510n174 + (block11684n175 <<< 3802422)
theorem block11510n349eq : catRows 21853 (row 13 41 41 P) 349 11510 = block11510n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 11510 block11510n174 block11684n175 block11510n174eq block11684n175eq
def block11162n697 := block11162n348 + (block11510n349 <<< 7604844)
theorem block11162n697eq : catRows 21853 (row 13 41 41 P) 697 11162 = block11162n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 11162 block11162n348 block11510n349 block11162n348eq block11510n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11859n87 := eval% (catRows 21853 (row 13 41 41 P) 87 11859)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11859n87eq : catRows 21853 (row 13 41 41 P) 87 11859 = block11859n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11946n87 := eval% (catRows 21853 (row 13 41 41 P) 87 11946)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11946n87eq : catRows 21853 (row 13 41 41 P) 87 11946 = block11946n87 := by decide +kernel
def block11859n174 := block11859n87 + (block11946n87 <<< 1901211)
theorem block11859n174eq : catRows 21853 (row 13 41 41 P) 174 11859 = block11859n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 11859 block11859n87 block11946n87 block11859n87eq block11946n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12033n87 := eval% (catRows 21853 (row 13 41 41 P) 87 12033)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12033n87eq : catRows 21853 (row 13 41 41 P) 87 12033 = block12033n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12120n88 := eval% (catRows 21853 (row 13 41 41 P) 88 12120)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12120n88eq : catRows 21853 (row 13 41 41 P) 88 12120 = block12120n88 := by decide +kernel
def block12033n175 := block12033n87 + (block12120n88 <<< 1901211)
theorem block12033n175eq : catRows 21853 (row 13 41 41 P) 175 12033 = block12033n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 12033 block12033n87 block12120n88 block12033n87eq block12120n88eq
def block11859n349 := block11859n174 + (block12033n175 <<< 3802422)
theorem block11859n349eq : catRows 21853 (row 13 41 41 P) 349 11859 = block11859n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 11859 block11859n174 block12033n175 block11859n174eq block12033n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12208n87 := eval% (catRows 21853 (row 13 41 41 P) 87 12208)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12208n87eq : catRows 21853 (row 13 41 41 P) 87 12208 = block12208n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12295n87 := eval% (catRows 21853 (row 13 41 41 P) 87 12295)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12295n87eq : catRows 21853 (row 13 41 41 P) 87 12295 = block12295n87 := by decide +kernel
def block12208n174 := block12208n87 + (block12295n87 <<< 1901211)
theorem block12208n174eq : catRows 21853 (row 13 41 41 P) 174 12208 = block12208n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 12208 block12208n87 block12295n87 block12208n87eq block12295n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12382n87 := eval% (catRows 21853 (row 13 41 41 P) 87 12382)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12382n87eq : catRows 21853 (row 13 41 41 P) 87 12382 = block12382n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12469n88 := eval% (catRows 21853 (row 13 41 41 P) 88 12469)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12469n88eq : catRows 21853 (row 13 41 41 P) 88 12469 = block12469n88 := by decide +kernel
def block12382n175 := block12382n87 + (block12469n88 <<< 1901211)
theorem block12382n175eq : catRows 21853 (row 13 41 41 P) 175 12382 = block12382n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 12382 block12382n87 block12469n88 block12382n87eq block12469n88eq
def block12208n349 := block12208n174 + (block12382n175 <<< 3802422)
theorem block12208n349eq : catRows 21853 (row 13 41 41 P) 349 12208 = block12208n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 12208 block12208n174 block12382n175 block12208n174eq block12382n175eq
def block11859n698 := block11859n349 + (block12208n349 <<< 7626697)
theorem block11859n698eq : catRows 21853 (row 13 41 41 P) 698 11859 = block11859n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 11859 block11859n349 block12208n349 block11859n349eq block12208n349eq
def block11162n1395 := block11162n697 + (block11859n698 <<< 15231541)
theorem block11162n1395eq : catRows 21853 (row 13 41 41 P) 1395 11162 = block11162n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 11162 block11162n697 block11859n698 block11162n697eq block11859n698eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12557n87 := eval% (catRows 21853 (row 13 41 41 P) 87 12557)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12557n87eq : catRows 21853 (row 13 41 41 P) 87 12557 = block12557n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12644n87 := eval% (catRows 21853 (row 13 41 41 P) 87 12644)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12644n87eq : catRows 21853 (row 13 41 41 P) 87 12644 = block12644n87 := by decide +kernel
def block12557n174 := block12557n87 + (block12644n87 <<< 1901211)
theorem block12557n174eq : catRows 21853 (row 13 41 41 P) 174 12557 = block12557n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 12557 block12557n87 block12644n87 block12557n87eq block12644n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12731n87 := eval% (catRows 21853 (row 13 41 41 P) 87 12731)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12731n87eq : catRows 21853 (row 13 41 41 P) 87 12731 = block12731n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12818n87 := eval% (catRows 21853 (row 13 41 41 P) 87 12818)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12818n87eq : catRows 21853 (row 13 41 41 P) 87 12818 = block12818n87 := by decide +kernel
def block12731n174 := block12731n87 + (block12818n87 <<< 1901211)
theorem block12731n174eq : catRows 21853 (row 13 41 41 P) 174 12731 = block12731n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 12731 block12731n87 block12818n87 block12731n87eq block12818n87eq
def block12557n348 := block12557n174 + (block12731n174 <<< 3802422)
theorem block12557n348eq : catRows 21853 (row 13 41 41 P) 348 12557 = block12557n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 12557 block12557n174 block12731n174 block12557n174eq block12731n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12905n87 := eval% (catRows 21853 (row 13 41 41 P) 87 12905)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12905n87eq : catRows 21853 (row 13 41 41 P) 87 12905 = block12905n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12992n87 := eval% (catRows 21853 (row 13 41 41 P) 87 12992)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12992n87eq : catRows 21853 (row 13 41 41 P) 87 12992 = block12992n87 := by decide +kernel
def block12905n174 := block12905n87 + (block12992n87 <<< 1901211)
theorem block12905n174eq : catRows 21853 (row 13 41 41 P) 174 12905 = block12905n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 12905 block12905n87 block12992n87 block12905n87eq block12992n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13079n87 := eval% (catRows 21853 (row 13 41 41 P) 87 13079)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13079n87eq : catRows 21853 (row 13 41 41 P) 87 13079 = block13079n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13166n88 := eval% (catRows 21853 (row 13 41 41 P) 88 13166)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13166n88eq : catRows 21853 (row 13 41 41 P) 88 13166 = block13166n88 := by decide +kernel
def block13079n175 := block13079n87 + (block13166n88 <<< 1901211)
theorem block13079n175eq : catRows 21853 (row 13 41 41 P) 175 13079 = block13079n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 13079 block13079n87 block13166n88 block13079n87eq block13166n88eq
def block12905n349 := block12905n174 + (block13079n175 <<< 3802422)
theorem block12905n349eq : catRows 21853 (row 13 41 41 P) 349 12905 = block12905n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 12905 block12905n174 block13079n175 block12905n174eq block13079n175eq
def block12557n697 := block12557n348 + (block12905n349 <<< 7604844)
theorem block12557n697eq : catRows 21853 (row 13 41 41 P) 697 12557 = block12557n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 12557 block12557n348 block12905n349 block12557n348eq block12905n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13254n87 := eval% (catRows 21853 (row 13 41 41 P) 87 13254)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13254n87eq : catRows 21853 (row 13 41 41 P) 87 13254 = block13254n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13341n87 := eval% (catRows 21853 (row 13 41 41 P) 87 13341)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13341n87eq : catRows 21853 (row 13 41 41 P) 87 13341 = block13341n87 := by decide +kernel
def block13254n174 := block13254n87 + (block13341n87 <<< 1901211)
theorem block13254n174eq : catRows 21853 (row 13 41 41 P) 174 13254 = block13254n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 13254 block13254n87 block13341n87 block13254n87eq block13341n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13428n87 := eval% (catRows 21853 (row 13 41 41 P) 87 13428)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13428n87eq : catRows 21853 (row 13 41 41 P) 87 13428 = block13428n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13515n88 := eval% (catRows 21853 (row 13 41 41 P) 88 13515)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13515n88eq : catRows 21853 (row 13 41 41 P) 88 13515 = block13515n88 := by decide +kernel
def block13428n175 := block13428n87 + (block13515n88 <<< 1901211)
theorem block13428n175eq : catRows 21853 (row 13 41 41 P) 175 13428 = block13428n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 13428 block13428n87 block13515n88 block13428n87eq block13515n88eq
def block13254n349 := block13254n174 + (block13428n175 <<< 3802422)
theorem block13254n349eq : catRows 21853 (row 13 41 41 P) 349 13254 = block13254n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 13254 block13254n174 block13428n175 block13254n174eq block13428n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13603n87 := eval% (catRows 21853 (row 13 41 41 P) 87 13603)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13603n87eq : catRows 21853 (row 13 41 41 P) 87 13603 = block13603n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13690n87 := eval% (catRows 21853 (row 13 41 41 P) 87 13690)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13690n87eq : catRows 21853 (row 13 41 41 P) 87 13690 = block13690n87 := by decide +kernel
def block13603n174 := block13603n87 + (block13690n87 <<< 1901211)
theorem block13603n174eq : catRows 21853 (row 13 41 41 P) 174 13603 = block13603n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 13603 block13603n87 block13690n87 block13603n87eq block13690n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13777n87 := eval% (catRows 21853 (row 13 41 41 P) 87 13777)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13777n87eq : catRows 21853 (row 13 41 41 P) 87 13777 = block13777n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13864n88 := eval% (catRows 21853 (row 13 41 41 P) 88 13864)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13864n88eq : catRows 21853 (row 13 41 41 P) 88 13864 = block13864n88 := by decide +kernel
def block13777n175 := block13777n87 + (block13864n88 <<< 1901211)
theorem block13777n175eq : catRows 21853 (row 13 41 41 P) 175 13777 = block13777n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 13777 block13777n87 block13864n88 block13777n87eq block13864n88eq
def block13603n349 := block13603n174 + (block13777n175 <<< 3802422)
theorem block13603n349eq : catRows 21853 (row 13 41 41 P) 349 13603 = block13603n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 13603 block13603n174 block13777n175 block13603n174eq block13777n175eq
def block13254n698 := block13254n349 + (block13603n349 <<< 7626697)
theorem block13254n698eq : catRows 21853 (row 13 41 41 P) 698 13254 = block13254n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 13254 block13254n349 block13603n349 block13254n349eq block13603n349eq
def block12557n1395 := block12557n697 + (block13254n698 <<< 15231541)
theorem block12557n1395eq : catRows 21853 (row 13 41 41 P) 1395 12557 = block12557n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 12557 block12557n697 block13254n698 block12557n697eq block13254n698eq
def block11162n2790 := block11162n1395 + (block12557n1395 <<< 30484935)
theorem block11162n2790eq : catRows 21853 (row 13 41 41 P) 2790 11162 = block11162n2790 :=
  PivotSteps.join 21853 (row 13 41 41 P) 1395 1395 11162 block11162n1395 block12557n1395 block11162n1395eq block12557n1395eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13952n87 := eval% (catRows 21853 (row 13 41 41 P) 87 13952)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13952n87eq : catRows 21853 (row 13 41 41 P) 87 13952 = block13952n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14039n87 := eval% (catRows 21853 (row 13 41 41 P) 87 14039)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14039n87eq : catRows 21853 (row 13 41 41 P) 87 14039 = block14039n87 := by decide +kernel
def block13952n174 := block13952n87 + (block14039n87 <<< 1901211)
theorem block13952n174eq : catRows 21853 (row 13 41 41 P) 174 13952 = block13952n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 13952 block13952n87 block14039n87 block13952n87eq block14039n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14126n87 := eval% (catRows 21853 (row 13 41 41 P) 87 14126)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14126n87eq : catRows 21853 (row 13 41 41 P) 87 14126 = block14126n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14213n87 := eval% (catRows 21853 (row 13 41 41 P) 87 14213)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14213n87eq : catRows 21853 (row 13 41 41 P) 87 14213 = block14213n87 := by decide +kernel
def block14126n174 := block14126n87 + (block14213n87 <<< 1901211)
theorem block14126n174eq : catRows 21853 (row 13 41 41 P) 174 14126 = block14126n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 14126 block14126n87 block14213n87 block14126n87eq block14213n87eq
def block13952n348 := block13952n174 + (block14126n174 <<< 3802422)
theorem block13952n348eq : catRows 21853 (row 13 41 41 P) 348 13952 = block13952n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 13952 block13952n174 block14126n174 block13952n174eq block14126n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14300n87 := eval% (catRows 21853 (row 13 41 41 P) 87 14300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14300n87eq : catRows 21853 (row 13 41 41 P) 87 14300 = block14300n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14387n87 := eval% (catRows 21853 (row 13 41 41 P) 87 14387)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14387n87eq : catRows 21853 (row 13 41 41 P) 87 14387 = block14387n87 := by decide +kernel
def block14300n174 := block14300n87 + (block14387n87 <<< 1901211)
theorem block14300n174eq : catRows 21853 (row 13 41 41 P) 174 14300 = block14300n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 14300 block14300n87 block14387n87 block14300n87eq block14387n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14474n87 := eval% (catRows 21853 (row 13 41 41 P) 87 14474)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14474n87eq : catRows 21853 (row 13 41 41 P) 87 14474 = block14474n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14561n88 := eval% (catRows 21853 (row 13 41 41 P) 88 14561)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14561n88eq : catRows 21853 (row 13 41 41 P) 88 14561 = block14561n88 := by decide +kernel
def block14474n175 := block14474n87 + (block14561n88 <<< 1901211)
theorem block14474n175eq : catRows 21853 (row 13 41 41 P) 175 14474 = block14474n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 14474 block14474n87 block14561n88 block14474n87eq block14561n88eq
def block14300n349 := block14300n174 + (block14474n175 <<< 3802422)
theorem block14300n349eq : catRows 21853 (row 13 41 41 P) 349 14300 = block14300n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 14300 block14300n174 block14474n175 block14300n174eq block14474n175eq
def block13952n697 := block13952n348 + (block14300n349 <<< 7604844)
theorem block13952n697eq : catRows 21853 (row 13 41 41 P) 697 13952 = block13952n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 13952 block13952n348 block14300n349 block13952n348eq block14300n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14649n87 := eval% (catRows 21853 (row 13 41 41 P) 87 14649)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14649n87eq : catRows 21853 (row 13 41 41 P) 87 14649 = block14649n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14736n87 := eval% (catRows 21853 (row 13 41 41 P) 87 14736)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14736n87eq : catRows 21853 (row 13 41 41 P) 87 14736 = block14736n87 := by decide +kernel
def block14649n174 := block14649n87 + (block14736n87 <<< 1901211)
theorem block14649n174eq : catRows 21853 (row 13 41 41 P) 174 14649 = block14649n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 14649 block14649n87 block14736n87 block14649n87eq block14736n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14823n87 := eval% (catRows 21853 (row 13 41 41 P) 87 14823)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14823n87eq : catRows 21853 (row 13 41 41 P) 87 14823 = block14823n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14910n88 := eval% (catRows 21853 (row 13 41 41 P) 88 14910)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14910n88eq : catRows 21853 (row 13 41 41 P) 88 14910 = block14910n88 := by decide +kernel
def block14823n175 := block14823n87 + (block14910n88 <<< 1901211)
theorem block14823n175eq : catRows 21853 (row 13 41 41 P) 175 14823 = block14823n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 14823 block14823n87 block14910n88 block14823n87eq block14910n88eq
def block14649n349 := block14649n174 + (block14823n175 <<< 3802422)
theorem block14649n349eq : catRows 21853 (row 13 41 41 P) 349 14649 = block14649n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 14649 block14649n174 block14823n175 block14649n174eq block14823n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14998n87 := eval% (catRows 21853 (row 13 41 41 P) 87 14998)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14998n87eq : catRows 21853 (row 13 41 41 P) 87 14998 = block14998n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15085n87 := eval% (catRows 21853 (row 13 41 41 P) 87 15085)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15085n87eq : catRows 21853 (row 13 41 41 P) 87 15085 = block15085n87 := by decide +kernel
def block14998n174 := block14998n87 + (block15085n87 <<< 1901211)
theorem block14998n174eq : catRows 21853 (row 13 41 41 P) 174 14998 = block14998n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 14998 block14998n87 block15085n87 block14998n87eq block15085n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15172n87 := eval% (catRows 21853 (row 13 41 41 P) 87 15172)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15172n87eq : catRows 21853 (row 13 41 41 P) 87 15172 = block15172n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15259n88 := eval% (catRows 21853 (row 13 41 41 P) 88 15259)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15259n88eq : catRows 21853 (row 13 41 41 P) 88 15259 = block15259n88 := by decide +kernel
def block15172n175 := block15172n87 + (block15259n88 <<< 1901211)
theorem block15172n175eq : catRows 21853 (row 13 41 41 P) 175 15172 = block15172n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 15172 block15172n87 block15259n88 block15172n87eq block15259n88eq
def block14998n349 := block14998n174 + (block15172n175 <<< 3802422)
theorem block14998n349eq : catRows 21853 (row 13 41 41 P) 349 14998 = block14998n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 14998 block14998n174 block15172n175 block14998n174eq block15172n175eq
def block14649n698 := block14649n349 + (block14998n349 <<< 7626697)
theorem block14649n698eq : catRows 21853 (row 13 41 41 P) 698 14649 = block14649n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 14649 block14649n349 block14998n349 block14649n349eq block14998n349eq
def block13952n1395 := block13952n697 + (block14649n698 <<< 15231541)
theorem block13952n1395eq : catRows 21853 (row 13 41 41 P) 1395 13952 = block13952n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 13952 block13952n697 block14649n698 block13952n697eq block14649n698eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15347n87 := eval% (catRows 21853 (row 13 41 41 P) 87 15347)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15347n87eq : catRows 21853 (row 13 41 41 P) 87 15347 = block15347n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15434n87 := eval% (catRows 21853 (row 13 41 41 P) 87 15434)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15434n87eq : catRows 21853 (row 13 41 41 P) 87 15434 = block15434n87 := by decide +kernel
def block15347n174 := block15347n87 + (block15434n87 <<< 1901211)
theorem block15347n174eq : catRows 21853 (row 13 41 41 P) 174 15347 = block15347n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 15347 block15347n87 block15434n87 block15347n87eq block15434n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15521n87 := eval% (catRows 21853 (row 13 41 41 P) 87 15521)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15521n87eq : catRows 21853 (row 13 41 41 P) 87 15521 = block15521n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15608n88 := eval% (catRows 21853 (row 13 41 41 P) 88 15608)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15608n88eq : catRows 21853 (row 13 41 41 P) 88 15608 = block15608n88 := by decide +kernel
def block15521n175 := block15521n87 + (block15608n88 <<< 1901211)
theorem block15521n175eq : catRows 21853 (row 13 41 41 P) 175 15521 = block15521n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 15521 block15521n87 block15608n88 block15521n87eq block15608n88eq
def block15347n349 := block15347n174 + (block15521n175 <<< 3802422)
theorem block15347n349eq : catRows 21853 (row 13 41 41 P) 349 15347 = block15347n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 15347 block15347n174 block15521n175 block15347n174eq block15521n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15696n87 := eval% (catRows 21853 (row 13 41 41 P) 87 15696)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15696n87eq : catRows 21853 (row 13 41 41 P) 87 15696 = block15696n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15783n87 := eval% (catRows 21853 (row 13 41 41 P) 87 15783)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15783n87eq : catRows 21853 (row 13 41 41 P) 87 15783 = block15783n87 := by decide +kernel
def block15696n174 := block15696n87 + (block15783n87 <<< 1901211)
theorem block15696n174eq : catRows 21853 (row 13 41 41 P) 174 15696 = block15696n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 15696 block15696n87 block15783n87 block15696n87eq block15783n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15870n87 := eval% (catRows 21853 (row 13 41 41 P) 87 15870)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15870n87eq : catRows 21853 (row 13 41 41 P) 87 15870 = block15870n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15957n88 := eval% (catRows 21853 (row 13 41 41 P) 88 15957)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15957n88eq : catRows 21853 (row 13 41 41 P) 88 15957 = block15957n88 := by decide +kernel
def block15870n175 := block15870n87 + (block15957n88 <<< 1901211)
theorem block15870n175eq : catRows 21853 (row 13 41 41 P) 175 15870 = block15870n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 15870 block15870n87 block15957n88 block15870n87eq block15957n88eq
def block15696n349 := block15696n174 + (block15870n175 <<< 3802422)
theorem block15696n349eq : catRows 21853 (row 13 41 41 P) 349 15696 = block15696n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 15696 block15696n174 block15870n175 block15696n174eq block15870n175eq
def block15347n698 := block15347n349 + (block15696n349 <<< 7626697)
theorem block15347n698eq : catRows 21853 (row 13 41 41 P) 698 15347 = block15347n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 15347 block15347n349 block15696n349 block15347n349eq block15696n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16045n87 := eval% (catRows 21853 (row 13 41 41 P) 87 16045)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16045n87eq : catRows 21853 (row 13 41 41 P) 87 16045 = block16045n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16132n87 := eval% (catRows 21853 (row 13 41 41 P) 87 16132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16132n87eq : catRows 21853 (row 13 41 41 P) 87 16132 = block16132n87 := by decide +kernel
def block16045n174 := block16045n87 + (block16132n87 <<< 1901211)
theorem block16045n174eq : catRows 21853 (row 13 41 41 P) 174 16045 = block16045n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 16045 block16045n87 block16132n87 block16045n87eq block16132n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16219n87 := eval% (catRows 21853 (row 13 41 41 P) 87 16219)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16219n87eq : catRows 21853 (row 13 41 41 P) 87 16219 = block16219n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16306n88 := eval% (catRows 21853 (row 13 41 41 P) 88 16306)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16306n88eq : catRows 21853 (row 13 41 41 P) 88 16306 = block16306n88 := by decide +kernel
def block16219n175 := block16219n87 + (block16306n88 <<< 1901211)
theorem block16219n175eq : catRows 21853 (row 13 41 41 P) 175 16219 = block16219n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 16219 block16219n87 block16306n88 block16219n87eq block16306n88eq
def block16045n349 := block16045n174 + (block16219n175 <<< 3802422)
theorem block16045n349eq : catRows 21853 (row 13 41 41 P) 349 16045 = block16045n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 16045 block16045n174 block16219n175 block16045n174eq block16219n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16394n87 := eval% (catRows 21853 (row 13 41 41 P) 87 16394)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16394n87eq : catRows 21853 (row 13 41 41 P) 87 16394 = block16394n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16481n87 := eval% (catRows 21853 (row 13 41 41 P) 87 16481)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16481n87eq : catRows 21853 (row 13 41 41 P) 87 16481 = block16481n87 := by decide +kernel
def block16394n174 := block16394n87 + (block16481n87 <<< 1901211)
theorem block16394n174eq : catRows 21853 (row 13 41 41 P) 174 16394 = block16394n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 16394 block16394n87 block16481n87 block16394n87eq block16481n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16568n87 := eval% (catRows 21853 (row 13 41 41 P) 87 16568)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16568n87eq : catRows 21853 (row 13 41 41 P) 87 16568 = block16568n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16655n88 := eval% (catRows 21853 (row 13 41 41 P) 88 16655)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16655n88eq : catRows 21853 (row 13 41 41 P) 88 16655 = block16655n88 := by decide +kernel
def block16568n175 := block16568n87 + (block16655n88 <<< 1901211)
theorem block16568n175eq : catRows 21853 (row 13 41 41 P) 175 16568 = block16568n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 16568 block16568n87 block16655n88 block16568n87eq block16655n88eq
def block16394n349 := block16394n174 + (block16568n175 <<< 3802422)
theorem block16394n349eq : catRows 21853 (row 13 41 41 P) 349 16394 = block16394n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 16394 block16394n174 block16568n175 block16394n174eq block16568n175eq
def block16045n698 := block16045n349 + (block16394n349 <<< 7626697)
theorem block16045n698eq : catRows 21853 (row 13 41 41 P) 698 16045 = block16045n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 16045 block16045n349 block16394n349 block16045n349eq block16394n349eq
def block15347n1396 := block15347n698 + (block16045n698 <<< 15253394)
theorem block15347n1396eq : catRows 21853 (row 13 41 41 P) 1396 15347 = block15347n1396 :=
  PivotSteps.join 21853 (row 13 41 41 P) 698 698 15347 block15347n698 block16045n698 block15347n698eq block16045n698eq
def block13952n2791 := block13952n1395 + (block15347n1396 <<< 30484935)
theorem block13952n2791eq : catRows 21853 (row 13 41 41 P) 2791 13952 = block13952n2791 :=
  PivotSteps.join 21853 (row 13 41 41 P) 1395 1396 13952 block13952n1395 block15347n1396 block13952n1395eq block15347n1396eq
def block11162n5581 := block11162n2790 + (block13952n2791 <<< 60969870)
theorem block11162n5581eq : catRows 21853 (row 13 41 41 P) 5581 11162 = block11162n5581 :=
  PivotSteps.join 21853 (row 13 41 41 P) 2790 2791 11162 block11162n2790 block13952n2791 block11162n2790eq block13952n2791eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16743n87 := eval% (catRows 21853 (row 13 41 41 P) 87 16743)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16743n87eq : catRows 21853 (row 13 41 41 P) 87 16743 = block16743n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16830n87 := eval% (catRows 21853 (row 13 41 41 P) 87 16830)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16830n87eq : catRows 21853 (row 13 41 41 P) 87 16830 = block16830n87 := by decide +kernel
def block16743n174 := block16743n87 + (block16830n87 <<< 1901211)
theorem block16743n174eq : catRows 21853 (row 13 41 41 P) 174 16743 = block16743n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 16743 block16743n87 block16830n87 block16743n87eq block16830n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16917n87 := eval% (catRows 21853 (row 13 41 41 P) 87 16917)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16917n87eq : catRows 21853 (row 13 41 41 P) 87 16917 = block16917n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17004n87 := eval% (catRows 21853 (row 13 41 41 P) 87 17004)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17004n87eq : catRows 21853 (row 13 41 41 P) 87 17004 = block17004n87 := by decide +kernel
def block16917n174 := block16917n87 + (block17004n87 <<< 1901211)
theorem block16917n174eq : catRows 21853 (row 13 41 41 P) 174 16917 = block16917n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 16917 block16917n87 block17004n87 block16917n87eq block17004n87eq
def block16743n348 := block16743n174 + (block16917n174 <<< 3802422)
theorem block16743n348eq : catRows 21853 (row 13 41 41 P) 348 16743 = block16743n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 16743 block16743n174 block16917n174 block16743n174eq block16917n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17091n87 := eval% (catRows 21853 (row 13 41 41 P) 87 17091)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17091n87eq : catRows 21853 (row 13 41 41 P) 87 17091 = block17091n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17178n87 := eval% (catRows 21853 (row 13 41 41 P) 87 17178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17178n87eq : catRows 21853 (row 13 41 41 P) 87 17178 = block17178n87 := by decide +kernel
def block17091n174 := block17091n87 + (block17178n87 <<< 1901211)
theorem block17091n174eq : catRows 21853 (row 13 41 41 P) 174 17091 = block17091n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 17091 block17091n87 block17178n87 block17091n87eq block17178n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17265n87 := eval% (catRows 21853 (row 13 41 41 P) 87 17265)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17265n87eq : catRows 21853 (row 13 41 41 P) 87 17265 = block17265n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17352n88 := eval% (catRows 21853 (row 13 41 41 P) 88 17352)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17352n88eq : catRows 21853 (row 13 41 41 P) 88 17352 = block17352n88 := by decide +kernel
def block17265n175 := block17265n87 + (block17352n88 <<< 1901211)
theorem block17265n175eq : catRows 21853 (row 13 41 41 P) 175 17265 = block17265n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 17265 block17265n87 block17352n88 block17265n87eq block17352n88eq
def block17091n349 := block17091n174 + (block17265n175 <<< 3802422)
theorem block17091n349eq : catRows 21853 (row 13 41 41 P) 349 17091 = block17091n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 17091 block17091n174 block17265n175 block17091n174eq block17265n175eq
def block16743n697 := block16743n348 + (block17091n349 <<< 7604844)
theorem block16743n697eq : catRows 21853 (row 13 41 41 P) 697 16743 = block16743n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 16743 block16743n348 block17091n349 block16743n348eq block17091n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17440n87 := eval% (catRows 21853 (row 13 41 41 P) 87 17440)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17440n87eq : catRows 21853 (row 13 41 41 P) 87 17440 = block17440n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17527n87 := eval% (catRows 21853 (row 13 41 41 P) 87 17527)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17527n87eq : catRows 21853 (row 13 41 41 P) 87 17527 = block17527n87 := by decide +kernel
def block17440n174 := block17440n87 + (block17527n87 <<< 1901211)
theorem block17440n174eq : catRows 21853 (row 13 41 41 P) 174 17440 = block17440n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 17440 block17440n87 block17527n87 block17440n87eq block17527n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17614n87 := eval% (catRows 21853 (row 13 41 41 P) 87 17614)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17614n87eq : catRows 21853 (row 13 41 41 P) 87 17614 = block17614n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17701n88 := eval% (catRows 21853 (row 13 41 41 P) 88 17701)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17701n88eq : catRows 21853 (row 13 41 41 P) 88 17701 = block17701n88 := by decide +kernel
def block17614n175 := block17614n87 + (block17701n88 <<< 1901211)
theorem block17614n175eq : catRows 21853 (row 13 41 41 P) 175 17614 = block17614n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 17614 block17614n87 block17701n88 block17614n87eq block17701n88eq
def block17440n349 := block17440n174 + (block17614n175 <<< 3802422)
theorem block17440n349eq : catRows 21853 (row 13 41 41 P) 349 17440 = block17440n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 17440 block17440n174 block17614n175 block17440n174eq block17614n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17789n87 := eval% (catRows 21853 (row 13 41 41 P) 87 17789)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17789n87eq : catRows 21853 (row 13 41 41 P) 87 17789 = block17789n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17876n87 := eval% (catRows 21853 (row 13 41 41 P) 87 17876)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17876n87eq : catRows 21853 (row 13 41 41 P) 87 17876 = block17876n87 := by decide +kernel
def block17789n174 := block17789n87 + (block17876n87 <<< 1901211)
theorem block17789n174eq : catRows 21853 (row 13 41 41 P) 174 17789 = block17789n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 17789 block17789n87 block17876n87 block17789n87eq block17876n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17963n87 := eval% (catRows 21853 (row 13 41 41 P) 87 17963)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17963n87eq : catRows 21853 (row 13 41 41 P) 87 17963 = block17963n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18050n88 := eval% (catRows 21853 (row 13 41 41 P) 88 18050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18050n88eq : catRows 21853 (row 13 41 41 P) 88 18050 = block18050n88 := by decide +kernel
def block17963n175 := block17963n87 + (block18050n88 <<< 1901211)
theorem block17963n175eq : catRows 21853 (row 13 41 41 P) 175 17963 = block17963n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 17963 block17963n87 block18050n88 block17963n87eq block18050n88eq
def block17789n349 := block17789n174 + (block17963n175 <<< 3802422)
theorem block17789n349eq : catRows 21853 (row 13 41 41 P) 349 17789 = block17789n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 17789 block17789n174 block17963n175 block17789n174eq block17963n175eq
def block17440n698 := block17440n349 + (block17789n349 <<< 7626697)
theorem block17440n698eq : catRows 21853 (row 13 41 41 P) 698 17440 = block17440n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 17440 block17440n349 block17789n349 block17440n349eq block17789n349eq
def block16743n1395 := block16743n697 + (block17440n698 <<< 15231541)
theorem block16743n1395eq : catRows 21853 (row 13 41 41 P) 1395 16743 = block16743n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 16743 block16743n697 block17440n698 block16743n697eq block17440n698eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18138n87 := eval% (catRows 21853 (row 13 41 41 P) 87 18138)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18138n87eq : catRows 21853 (row 13 41 41 P) 87 18138 = block18138n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18225n87 := eval% (catRows 21853 (row 13 41 41 P) 87 18225)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18225n87eq : catRows 21853 (row 13 41 41 P) 87 18225 = block18225n87 := by decide +kernel
def block18138n174 := block18138n87 + (block18225n87 <<< 1901211)
theorem block18138n174eq : catRows 21853 (row 13 41 41 P) 174 18138 = block18138n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 18138 block18138n87 block18225n87 block18138n87eq block18225n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18312n87 := eval% (catRows 21853 (row 13 41 41 P) 87 18312)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18312n87eq : catRows 21853 (row 13 41 41 P) 87 18312 = block18312n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18399n88 := eval% (catRows 21853 (row 13 41 41 P) 88 18399)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18399n88eq : catRows 21853 (row 13 41 41 P) 88 18399 = block18399n88 := by decide +kernel
def block18312n175 := block18312n87 + (block18399n88 <<< 1901211)
theorem block18312n175eq : catRows 21853 (row 13 41 41 P) 175 18312 = block18312n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 18312 block18312n87 block18399n88 block18312n87eq block18399n88eq
def block18138n349 := block18138n174 + (block18312n175 <<< 3802422)
theorem block18138n349eq : catRows 21853 (row 13 41 41 P) 349 18138 = block18138n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 18138 block18138n174 block18312n175 block18138n174eq block18312n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18487n87 := eval% (catRows 21853 (row 13 41 41 P) 87 18487)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18487n87eq : catRows 21853 (row 13 41 41 P) 87 18487 = block18487n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18574n87 := eval% (catRows 21853 (row 13 41 41 P) 87 18574)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18574n87eq : catRows 21853 (row 13 41 41 P) 87 18574 = block18574n87 := by decide +kernel
def block18487n174 := block18487n87 + (block18574n87 <<< 1901211)
theorem block18487n174eq : catRows 21853 (row 13 41 41 P) 174 18487 = block18487n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 18487 block18487n87 block18574n87 block18487n87eq block18574n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18661n87 := eval% (catRows 21853 (row 13 41 41 P) 87 18661)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18661n87eq : catRows 21853 (row 13 41 41 P) 87 18661 = block18661n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18748n88 := eval% (catRows 21853 (row 13 41 41 P) 88 18748)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18748n88eq : catRows 21853 (row 13 41 41 P) 88 18748 = block18748n88 := by decide +kernel
def block18661n175 := block18661n87 + (block18748n88 <<< 1901211)
theorem block18661n175eq : catRows 21853 (row 13 41 41 P) 175 18661 = block18661n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 18661 block18661n87 block18748n88 block18661n87eq block18748n88eq
def block18487n349 := block18487n174 + (block18661n175 <<< 3802422)
theorem block18487n349eq : catRows 21853 (row 13 41 41 P) 349 18487 = block18487n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 18487 block18487n174 block18661n175 block18487n174eq block18661n175eq
def block18138n698 := block18138n349 + (block18487n349 <<< 7626697)
theorem block18138n698eq : catRows 21853 (row 13 41 41 P) 698 18138 = block18138n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 18138 block18138n349 block18487n349 block18138n349eq block18487n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18836n87 := eval% (catRows 21853 (row 13 41 41 P) 87 18836)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18836n87eq : catRows 21853 (row 13 41 41 P) 87 18836 = block18836n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18923n87 := eval% (catRows 21853 (row 13 41 41 P) 87 18923)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18923n87eq : catRows 21853 (row 13 41 41 P) 87 18923 = block18923n87 := by decide +kernel
def block18836n174 := block18836n87 + (block18923n87 <<< 1901211)
theorem block18836n174eq : catRows 21853 (row 13 41 41 P) 174 18836 = block18836n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 18836 block18836n87 block18923n87 block18836n87eq block18923n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19010n87 := eval% (catRows 21853 (row 13 41 41 P) 87 19010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19010n87eq : catRows 21853 (row 13 41 41 P) 87 19010 = block19010n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19097n88 := eval% (catRows 21853 (row 13 41 41 P) 88 19097)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19097n88eq : catRows 21853 (row 13 41 41 P) 88 19097 = block19097n88 := by decide +kernel
def block19010n175 := block19010n87 + (block19097n88 <<< 1901211)
theorem block19010n175eq : catRows 21853 (row 13 41 41 P) 175 19010 = block19010n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 19010 block19010n87 block19097n88 block19010n87eq block19097n88eq
def block18836n349 := block18836n174 + (block19010n175 <<< 3802422)
theorem block18836n349eq : catRows 21853 (row 13 41 41 P) 349 18836 = block18836n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 18836 block18836n174 block19010n175 block18836n174eq block19010n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19185n87 := eval% (catRows 21853 (row 13 41 41 P) 87 19185)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19185n87eq : catRows 21853 (row 13 41 41 P) 87 19185 = block19185n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19272n87 := eval% (catRows 21853 (row 13 41 41 P) 87 19272)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19272n87eq : catRows 21853 (row 13 41 41 P) 87 19272 = block19272n87 := by decide +kernel
def block19185n174 := block19185n87 + (block19272n87 <<< 1901211)
theorem block19185n174eq : catRows 21853 (row 13 41 41 P) 174 19185 = block19185n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 19185 block19185n87 block19272n87 block19185n87eq block19272n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19359n87 := eval% (catRows 21853 (row 13 41 41 P) 87 19359)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19359n87eq : catRows 21853 (row 13 41 41 P) 87 19359 = block19359n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19446n88 := eval% (catRows 21853 (row 13 41 41 P) 88 19446)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19446n88eq : catRows 21853 (row 13 41 41 P) 88 19446 = block19446n88 := by decide +kernel
def block19359n175 := block19359n87 + (block19446n88 <<< 1901211)
theorem block19359n175eq : catRows 21853 (row 13 41 41 P) 175 19359 = block19359n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 19359 block19359n87 block19446n88 block19359n87eq block19446n88eq
def block19185n349 := block19185n174 + (block19359n175 <<< 3802422)
theorem block19185n349eq : catRows 21853 (row 13 41 41 P) 349 19185 = block19185n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 19185 block19185n174 block19359n175 block19185n174eq block19359n175eq
def block18836n698 := block18836n349 + (block19185n349 <<< 7626697)
theorem block18836n698eq : catRows 21853 (row 13 41 41 P) 698 18836 = block18836n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 18836 block18836n349 block19185n349 block18836n349eq block19185n349eq
def block18138n1396 := block18138n698 + (block18836n698 <<< 15253394)
theorem block18138n1396eq : catRows 21853 (row 13 41 41 P) 1396 18138 = block18138n1396 :=
  PivotSteps.join 21853 (row 13 41 41 P) 698 698 18138 block18138n698 block18836n698 block18138n698eq block18836n698eq
def block16743n2791 := block16743n1395 + (block18138n1396 <<< 30484935)
theorem block16743n2791eq : catRows 21853 (row 13 41 41 P) 2791 16743 = block16743n2791 :=
  PivotSteps.join 21853 (row 13 41 41 P) 1395 1396 16743 block16743n1395 block18138n1396 block16743n1395eq block18138n1396eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19534n87 := eval% (catRows 21853 (row 13 41 41 P) 87 19534)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19534n87eq : catRows 21853 (row 13 41 41 P) 87 19534 = block19534n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19621n87 := eval% (catRows 21853 (row 13 41 41 P) 87 19621)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19621n87eq : catRows 21853 (row 13 41 41 P) 87 19621 = block19621n87 := by decide +kernel
def block19534n174 := block19534n87 + (block19621n87 <<< 1901211)
theorem block19534n174eq : catRows 21853 (row 13 41 41 P) 174 19534 = block19534n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 19534 block19534n87 block19621n87 block19534n87eq block19621n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19708n87 := eval% (catRows 21853 (row 13 41 41 P) 87 19708)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19708n87eq : catRows 21853 (row 13 41 41 P) 87 19708 = block19708n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19795n87 := eval% (catRows 21853 (row 13 41 41 P) 87 19795)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19795n87eq : catRows 21853 (row 13 41 41 P) 87 19795 = block19795n87 := by decide +kernel
def block19708n174 := block19708n87 + (block19795n87 <<< 1901211)
theorem block19708n174eq : catRows 21853 (row 13 41 41 P) 174 19708 = block19708n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 19708 block19708n87 block19795n87 block19708n87eq block19795n87eq
def block19534n348 := block19534n174 + (block19708n174 <<< 3802422)
theorem block19534n348eq : catRows 21853 (row 13 41 41 P) 348 19534 = block19534n348 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 174 19534 block19534n174 block19708n174 block19534n174eq block19708n174eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19882n87 := eval% (catRows 21853 (row 13 41 41 P) 87 19882)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19882n87eq : catRows 21853 (row 13 41 41 P) 87 19882 = block19882n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19969n87 := eval% (catRows 21853 (row 13 41 41 P) 87 19969)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19969n87eq : catRows 21853 (row 13 41 41 P) 87 19969 = block19969n87 := by decide +kernel
def block19882n174 := block19882n87 + (block19969n87 <<< 1901211)
theorem block19882n174eq : catRows 21853 (row 13 41 41 P) 174 19882 = block19882n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 19882 block19882n87 block19969n87 block19882n87eq block19969n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20056n87 := eval% (catRows 21853 (row 13 41 41 P) 87 20056)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20056n87eq : catRows 21853 (row 13 41 41 P) 87 20056 = block20056n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20143n88 := eval% (catRows 21853 (row 13 41 41 P) 88 20143)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20143n88eq : catRows 21853 (row 13 41 41 P) 88 20143 = block20143n88 := by decide +kernel
def block20056n175 := block20056n87 + (block20143n88 <<< 1901211)
theorem block20056n175eq : catRows 21853 (row 13 41 41 P) 175 20056 = block20056n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 20056 block20056n87 block20143n88 block20056n87eq block20143n88eq
def block19882n349 := block19882n174 + (block20056n175 <<< 3802422)
theorem block19882n349eq : catRows 21853 (row 13 41 41 P) 349 19882 = block19882n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 19882 block19882n174 block20056n175 block19882n174eq block20056n175eq
def block19534n697 := block19534n348 + (block19882n349 <<< 7604844)
theorem block19534n697eq : catRows 21853 (row 13 41 41 P) 697 19534 = block19534n697 :=
  PivotSteps.join 21853 (row 13 41 41 P) 348 349 19534 block19534n348 block19882n349 block19534n348eq block19882n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20231n87 := eval% (catRows 21853 (row 13 41 41 P) 87 20231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20231n87eq : catRows 21853 (row 13 41 41 P) 87 20231 = block20231n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20318n87 := eval% (catRows 21853 (row 13 41 41 P) 87 20318)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20318n87eq : catRows 21853 (row 13 41 41 P) 87 20318 = block20318n87 := by decide +kernel
def block20231n174 := block20231n87 + (block20318n87 <<< 1901211)
theorem block20231n174eq : catRows 21853 (row 13 41 41 P) 174 20231 = block20231n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 20231 block20231n87 block20318n87 block20231n87eq block20318n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20405n87 := eval% (catRows 21853 (row 13 41 41 P) 87 20405)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20405n87eq : catRows 21853 (row 13 41 41 P) 87 20405 = block20405n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20492n88 := eval% (catRows 21853 (row 13 41 41 P) 88 20492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20492n88eq : catRows 21853 (row 13 41 41 P) 88 20492 = block20492n88 := by decide +kernel
def block20405n175 := block20405n87 + (block20492n88 <<< 1901211)
theorem block20405n175eq : catRows 21853 (row 13 41 41 P) 175 20405 = block20405n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 20405 block20405n87 block20492n88 block20405n87eq block20492n88eq
def block20231n349 := block20231n174 + (block20405n175 <<< 3802422)
theorem block20231n349eq : catRows 21853 (row 13 41 41 P) 349 20231 = block20231n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 20231 block20231n174 block20405n175 block20231n174eq block20405n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20580n87 := eval% (catRows 21853 (row 13 41 41 P) 87 20580)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20580n87eq : catRows 21853 (row 13 41 41 P) 87 20580 = block20580n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20667n87 := eval% (catRows 21853 (row 13 41 41 P) 87 20667)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20667n87eq : catRows 21853 (row 13 41 41 P) 87 20667 = block20667n87 := by decide +kernel
def block20580n174 := block20580n87 + (block20667n87 <<< 1901211)
theorem block20580n174eq : catRows 21853 (row 13 41 41 P) 174 20580 = block20580n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 20580 block20580n87 block20667n87 block20580n87eq block20667n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20754n87 := eval% (catRows 21853 (row 13 41 41 P) 87 20754)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20754n87eq : catRows 21853 (row 13 41 41 P) 87 20754 = block20754n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20841n88 := eval% (catRows 21853 (row 13 41 41 P) 88 20841)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20841n88eq : catRows 21853 (row 13 41 41 P) 88 20841 = block20841n88 := by decide +kernel
def block20754n175 := block20754n87 + (block20841n88 <<< 1901211)
theorem block20754n175eq : catRows 21853 (row 13 41 41 P) 175 20754 = block20754n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 20754 block20754n87 block20841n88 block20754n87eq block20841n88eq
def block20580n349 := block20580n174 + (block20754n175 <<< 3802422)
theorem block20580n349eq : catRows 21853 (row 13 41 41 P) 349 20580 = block20580n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 20580 block20580n174 block20754n175 block20580n174eq block20754n175eq
def block20231n698 := block20231n349 + (block20580n349 <<< 7626697)
theorem block20231n698eq : catRows 21853 (row 13 41 41 P) 698 20231 = block20231n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 20231 block20231n349 block20580n349 block20231n349eq block20580n349eq
def block19534n1395 := block19534n697 + (block20231n698 <<< 15231541)
theorem block19534n1395eq : catRows 21853 (row 13 41 41 P) 1395 19534 = block19534n1395 :=
  PivotSteps.join 21853 (row 13 41 41 P) 697 698 19534 block19534n697 block20231n698 block19534n697eq block20231n698eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20929n87 := eval% (catRows 21853 (row 13 41 41 P) 87 20929)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20929n87eq : catRows 21853 (row 13 41 41 P) 87 20929 = block20929n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21016n87 := eval% (catRows 21853 (row 13 41 41 P) 87 21016)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21016n87eq : catRows 21853 (row 13 41 41 P) 87 21016 = block21016n87 := by decide +kernel
def block20929n174 := block20929n87 + (block21016n87 <<< 1901211)
theorem block20929n174eq : catRows 21853 (row 13 41 41 P) 174 20929 = block20929n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 20929 block20929n87 block21016n87 block20929n87eq block21016n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21103n87 := eval% (catRows 21853 (row 13 41 41 P) 87 21103)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21103n87eq : catRows 21853 (row 13 41 41 P) 87 21103 = block21103n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21190n88 := eval% (catRows 21853 (row 13 41 41 P) 88 21190)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21190n88eq : catRows 21853 (row 13 41 41 P) 88 21190 = block21190n88 := by decide +kernel
def block21103n175 := block21103n87 + (block21190n88 <<< 1901211)
theorem block21103n175eq : catRows 21853 (row 13 41 41 P) 175 21103 = block21103n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 21103 block21103n87 block21190n88 block21103n87eq block21190n88eq
def block20929n349 := block20929n174 + (block21103n175 <<< 3802422)
theorem block20929n349eq : catRows 21853 (row 13 41 41 P) 349 20929 = block20929n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 20929 block20929n174 block21103n175 block20929n174eq block21103n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21278n87 := eval% (catRows 21853 (row 13 41 41 P) 87 21278)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21278n87eq : catRows 21853 (row 13 41 41 P) 87 21278 = block21278n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21365n87 := eval% (catRows 21853 (row 13 41 41 P) 87 21365)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21365n87eq : catRows 21853 (row 13 41 41 P) 87 21365 = block21365n87 := by decide +kernel
def block21278n174 := block21278n87 + (block21365n87 <<< 1901211)
theorem block21278n174eq : catRows 21853 (row 13 41 41 P) 174 21278 = block21278n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 21278 block21278n87 block21365n87 block21278n87eq block21365n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21452n87 := eval% (catRows 21853 (row 13 41 41 P) 87 21452)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21452n87eq : catRows 21853 (row 13 41 41 P) 87 21452 = block21452n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21539n88 := eval% (catRows 21853 (row 13 41 41 P) 88 21539)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21539n88eq : catRows 21853 (row 13 41 41 P) 88 21539 = block21539n88 := by decide +kernel
def block21452n175 := block21452n87 + (block21539n88 <<< 1901211)
theorem block21452n175eq : catRows 21853 (row 13 41 41 P) 175 21452 = block21452n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 21452 block21452n87 block21539n88 block21452n87eq block21539n88eq
def block21278n349 := block21278n174 + (block21452n175 <<< 3802422)
theorem block21278n349eq : catRows 21853 (row 13 41 41 P) 349 21278 = block21278n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 21278 block21278n174 block21452n175 block21278n174eq block21452n175eq
def block20929n698 := block20929n349 + (block21278n349 <<< 7626697)
theorem block20929n698eq : catRows 21853 (row 13 41 41 P) 698 20929 = block20929n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 20929 block20929n349 block21278n349 block20929n349eq block21278n349eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21627n87 := eval% (catRows 21853 (row 13 41 41 P) 87 21627)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21627n87eq : catRows 21853 (row 13 41 41 P) 87 21627 = block21627n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21714n87 := eval% (catRows 21853 (row 13 41 41 P) 87 21714)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21714n87eq : catRows 21853 (row 13 41 41 P) 87 21714 = block21714n87 := by decide +kernel
def block21627n174 := block21627n87 + (block21714n87 <<< 1901211)
theorem block21627n174eq : catRows 21853 (row 13 41 41 P) 174 21627 = block21627n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 21627 block21627n87 block21714n87 block21627n87eq block21714n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21801n87 := eval% (catRows 21853 (row 13 41 41 P) 87 21801)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21801n87eq : catRows 21853 (row 13 41 41 P) 87 21801 = block21801n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21888n88 := eval% (catRows 21853 (row 13 41 41 P) 88 21888)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21888n88eq : catRows 21853 (row 13 41 41 P) 88 21888 = block21888n88 := by decide +kernel
def block21801n175 := block21801n87 + (block21888n88 <<< 1901211)
theorem block21801n175eq : catRows 21853 (row 13 41 41 P) 175 21801 = block21801n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 21801 block21801n87 block21888n88 block21801n87eq block21888n88eq
def block21627n349 := block21627n174 + (block21801n175 <<< 3802422)
theorem block21627n349eq : catRows 21853 (row 13 41 41 P) 349 21627 = block21627n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 21627 block21627n174 block21801n175 block21627n174eq block21801n175eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21976n87 := eval% (catRows 21853 (row 13 41 41 P) 87 21976)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21976n87eq : catRows 21853 (row 13 41 41 P) 87 21976 = block21976n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22063n87 := eval% (catRows 21853 (row 13 41 41 P) 87 22063)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22063n87eq : catRows 21853 (row 13 41 41 P) 87 22063 = block22063n87 := by decide +kernel
def block21976n174 := block21976n87 + (block22063n87 <<< 1901211)
theorem block21976n174eq : catRows 21853 (row 13 41 41 P) 174 21976 = block21976n174 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 87 21976 block21976n87 block22063n87 block21976n87eq block22063n87eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22150n87 := eval% (catRows 21853 (row 13 41 41 P) 87 22150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22150n87eq : catRows 21853 (row 13 41 41 P) 87 22150 = block22150n87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22237n88 := eval% (catRows 21853 (row 13 41 41 P) 88 22237)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22237n88eq : catRows 21853 (row 13 41 41 P) 88 22237 = block22237n88 := by decide +kernel
def block22150n175 := block22150n87 + (block22237n88 <<< 1901211)
theorem block22150n175eq : catRows 21853 (row 13 41 41 P) 175 22150 = block22150n175 :=
  PivotSteps.join 21853 (row 13 41 41 P) 87 88 22150 block22150n87 block22237n88 block22150n87eq block22237n88eq
def block21976n349 := block21976n174 + (block22150n175 <<< 3802422)
theorem block21976n349eq : catRows 21853 (row 13 41 41 P) 349 21976 = block21976n349 :=
  PivotSteps.join 21853 (row 13 41 41 P) 174 175 21976 block21976n174 block22150n175 block21976n174eq block22150n175eq
def block21627n698 := block21627n349 + (block21976n349 <<< 7626697)
theorem block21627n698eq : catRows 21853 (row 13 41 41 P) 698 21627 = block21627n698 :=
  PivotSteps.join 21853 (row 13 41 41 P) 349 349 21627 block21627n349 block21976n349 block21627n349eq block21976n349eq
def block20929n1396 := block20929n698 + (block21627n698 <<< 15253394)
theorem block20929n1396eq : catRows 21853 (row 13 41 41 P) 1396 20929 = block20929n1396 :=
  PivotSteps.join 21853 (row 13 41 41 P) 698 698 20929 block20929n698 block21627n698 block20929n698eq block21627n698eq
def block19534n2791 := block19534n1395 + (block20929n1396 <<< 30484935)
theorem block19534n2791eq : catRows 21853 (row 13 41 41 P) 2791 19534 = block19534n2791 :=
  PivotSteps.join 21853 (row 13 41 41 P) 1395 1396 19534 block19534n1395 block20929n1396 block19534n1395eq block20929n1396eq
def block16743n5582 := block16743n2791 + (block19534n2791 <<< 60991723)
theorem block16743n5582eq : catRows 21853 (row 13 41 41 P) 5582 16743 = block16743n5582 :=
  PivotSteps.join 21853 (row 13 41 41 P) 2791 2791 16743 block16743n2791 block19534n2791 block16743n2791eq block19534n2791eq
def block11162n11163 := block11162n5581 + (block16743n5582 <<< 121961593)
theorem block11162n11163eq : catRows 21853 (row 13 41 41 P) 11163 11162 = block11162n11163 :=
  PivotSteps.join 21853 (row 13 41 41 P) 5581 5582 11162 block11162n5581 block16743n5582 block11162n5581eq block16743n5582eq
def block0n22325 := block0n11162 + (block11162n11163 <<< 243923186)
theorem block0n22325eq : catRows 21853 (row 13 41 41 P) 22325 0 = block0n22325 :=
  PivotSteps.join 21853 (row 13 41 41 P) 11162 11163 0 block0n11162 block11162n11163 block0n11162eq block11162n11163eq
def initialWord := block0n22325
theorem initialEq : catRows 21853 (row 13 41 41 P) 22325 0 = initialWord := block0n22325eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 21853 mask 46 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 21853 mask 46 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 21853 mask 47 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 21853 mask 47 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 21853 mask 47 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 21853 mask 47 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 21853 mask 47 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 21853 mask 47 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 21853 mask 47 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 21853 mask 47 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 21853 mask 47 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 21853 mask 47 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 21853 mask 47 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 21853 mask 47 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 21853 mask 47 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 21853 mask 47 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 21853 mask 47 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 21853 mask 47 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 21853 mask 47 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 21853 mask 47 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 21853 mask 47 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 21853 mask 47 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 21853 mask 48 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 21853 mask 48 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 21853 mask 48 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 21853 mask 48 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 21853 mask 48 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 21853 mask 48 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 21853 mask 48 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 21853 mask 48 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 21853 mask 48 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 21853 mask 48 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 21853 mask 48 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 21853 mask 48 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 21853 mask 48 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 21853 mask 48 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 21853 mask 48 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 21853 mask 48 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 21853 mask 48 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 21853 mask 48 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 21853 mask 49 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 21853 mask 49 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 21853 mask 49 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 21853 mask 49 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 21853 mask 49 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 21853 mask 49 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 21853 mask 49 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 21853 mask 49 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 21853 mask 49 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 21853 mask 49 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 21853 mask 49 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 21853 mask 49 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 21853 mask 49 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 21853 mask 49 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 21853 mask 49 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 21853 mask 49 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 21853 mask 49 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 21853 mask 49 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 21853 mask 50 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 21853 mask 50 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 21853 mask 50 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 21853 mask 50 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 21853 mask 50 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 21853 mask 50 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 21853 mask 50 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 21853 mask 50 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 21853 mask 50 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 21853 mask 50 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 21853 mask 50 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 21853 mask 50 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 21853 mask 50 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 21853 mask 50 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 21853 mask 50 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 21853 mask 50 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 21853 mask 51 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 21853 mask 51 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 21853 mask 51 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 21853 mask 51 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 21853 mask 51 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 21853 mask 51 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 21853 mask 51 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 21853 mask 51 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 21853 mask 51 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 21853 mask 51 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 21853 mask 51 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 21853 mask 51 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 21853 mask 51 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 21853 mask 51 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 21853 mask 51 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 21853 mask 51 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 21853 mask 52 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 21853 mask 52 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 21853 mask 52 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 21853 mask 52 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 21853 mask 52 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 21853 mask 52 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 21853 mask 52 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 21853 mask 52 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 21853 mask 52 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 21853 mask 52 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 21853 mask 52 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 21853 mask 52 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 21853 mask 52 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 21853 mask 52 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 21853 mask 53 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 21853 mask 53 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 21853 mask 53 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 21853 mask 53 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 21853 mask 53 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 21853 mask 53 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 21853 mask 53 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 21853 mask 53 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 21853 mask 53 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 21853 mask 53 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 21853 mask 53 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 21853 mask 53 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 21853 mask 53 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 21853 mask 53 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 21853 mask 54 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 21853 mask 54 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 21853 mask 54 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 21853 mask 54 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 21853 mask 54 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 21853 mask 54 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 21853 mask 54 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 21853 mask 54 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 21853 mask 54 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 21853 mask 54 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 21853 mask 54 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 21853 mask 54 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 21853 mask 55 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 21853 mask 55 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 21853 mask 55 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 21853 mask 55 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 21853 mask 55 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 21853 mask 55 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 21853 mask 55 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 21853 mask 55 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 21853 mask 55 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 21853 mask 55 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 21853 mask 55 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 21853 mask 55 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 21853 mask 55 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 21853 mask 55 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 21853 mask 56 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 21853 mask 56 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 21853 mask 56 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 21853 mask 56 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 21853 mask 56 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 21853 mask 56 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 21853 mask 56 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 21853 mask 56 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 21853 mask 56 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 21853 mask 56 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 21853 mask 57 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 21853 mask 57 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 21853 mask 57 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 21853 mask 57 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 21853 mask 57 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 21853 mask 57 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 21853 mask 57 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 21853 mask 57 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 21853 mask 57 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 21853 mask 57 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 21853 mask 57 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 21853 mask 57 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 21853 mask 58 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 21853 mask 58 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 21853 mask 58 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 21853 mask 58 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 21853 mask 58 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 21853 mask 58 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 21853 mask 58 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 21853 mask 58 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 21853 mask 58 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 21853 mask 58 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 21853 mask 59 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 21853 mask 59 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 21853 mask 59 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 21853 mask 59 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 21853 mask 59 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 21853 mask 59 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 21853 mask 59 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 21853 mask 59 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 21853 mask 59 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 21853 mask 59 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 21853 mask 60 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 21853 mask 60 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 21853 mask 60 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 21853 mask 60 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 21853 mask 60 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 21853 mask 60 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 21853 mask 60 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 21853 mask 60 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 21853 mask 60 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 21853 mask 60 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 21853 mask 61 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 21853 mask 61 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 21853 mask 61 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 21853 mask 61 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 21853 mask 61 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 21853 mask 61 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 21853 mask 61 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 21853 mask 61 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 21853 mask 61 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 21853 mask 61 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 21853 mask 62 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 21853 mask 62 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 21853 mask 62 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 21853 mask 62 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 21853 mask 62 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 21853 mask 62 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 21853 mask 62 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 21853 mask 62 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 21853 mask 63 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 21853 mask 63 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 21853 mask 63 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 21853 mask 63 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 21853 mask 63 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 21853 mask 63 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 21853 mask 63 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 21853 mask 63 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 21853 mask 64 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 21853 mask 64 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 21853 mask 64 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 21853 mask 64 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 21853 mask 64 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 21853 mask 64 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 21853 mask 64 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 21853 mask 64 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 21853 mask 65 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 21853 mask 65 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 21853 mask 65 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 21853 mask 65 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 21853 mask 65 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 21853 mask 65 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 21853 mask 65 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 21853 mask 65 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 21853 mask 66 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 21853 mask 66 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 21853 mask 66 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 21853 mask 66 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 21853 mask 66 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 21853 mask 66 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 21853 mask 66 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 21853 mask 66 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 21853 mask 67 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 21853 mask 67 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 21853 mask 67 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 21853 mask 67 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 21853 mask 67 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 21853 mask 67 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 21853 mask 68 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 21853 mask 68 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 21853 mask 68 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 21853 mask 68 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 21853 mask 68 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 21853 mask 68 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 21853 mask 69 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 21853 mask 69 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 21853 mask 69 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 21853 mask 69 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 21853 mask 69 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 21853 mask 69 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 21853 mask 70 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 21853 mask 70 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 21853 mask 70 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 21853 mask 70 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 21853 mask 70 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 21853 mask 70 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 21853 mask 71 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 21853 mask 71 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 21853 mask 71 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 21853 mask 71 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 21853 mask 71 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 21853 mask 71 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 21853 mask 72 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 21853 mask 72 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 21853 mask 72 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 21853 mask 72 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 21853 mask 72 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 21853 mask 72 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 21853 mask 73 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 21853 mask 73 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 21853 mask 73 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 21853 mask 73 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 21853 mask 73 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 21853 mask 73 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 21853 mask 74 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 21853 mask 74 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 21853 mask 74 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 21853 mask 74 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 21853 mask 75 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 21853 mask 75 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 21853 mask 75 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 21853 mask 75 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 21853 mask 75 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 21853 mask 75 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 21853 mask 76 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 21853 mask 76 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 21853 mask 76 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 21853 mask 76 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 21853 mask 77 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 21853 mask 77 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 21853 mask 77 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 21853 mask 77 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 21853 mask 78 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 21853 mask 78 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 21853 mask 78 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 21853 mask 78 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 21853 mask 78 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 21853 mask 78 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 21853 mask 79 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 21853 mask 79 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 21853 mask 79 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 21853 mask 79 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 21853 mask 80 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 21853 mask 80 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 21853 mask 80 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 21853 mask 80 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 21853 mask 81 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 21853 mask 81 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 21853 mask 81 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 21853 mask 81 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 21853 mask 82 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 21853 mask 82 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 21853 mask 82 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 21853 mask 82 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 21853 mask 83 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 21853 mask 83 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 21853 mask 84 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 21853 mask 84 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 21853 mask 84 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 21853 mask 84 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 21853 mask 85 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 21853 mask 85 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 21853 mask 85 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 21853 mask 85 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 21853 mask 86 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 21853 mask 86 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 21853 mask 87 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 21853 mask 87 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 21853 mask 87 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 21853 mask 87 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 21853 mask 88 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 21853 mask 88 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 21853 mask 88 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 21853 mask 88 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 21853 mask 89 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 21853 mask 89 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 21853 mask 90 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 21853 mask 90 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 21853 mask 90 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 21853 mask 90 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 21853 mask 91 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 21853 mask 91 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 21853 mask 92 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 21853 mask 92 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 21853 mask 93 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 21853 mask 93 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 21853 mask 93 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 21853 mask 93 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 21853 mask 94 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 21853 mask 94 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 21853 mask 95 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 21853 mask 95 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 21853 mask 96 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 21853 mask 96 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 21853 mask 97 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 21853 mask 97 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 21853 mask 98 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 21853 mask 98 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 21853 mask 99 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 21853 mask 99 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 21853 mask 100 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 21853 mask 100 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 21853 mask 100 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 21853 mask 100 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 21853 mask 101 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 21853 mask 101 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 21853 mask 102 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 21853 mask 102 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 21853 mask 104 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 21853 mask 104 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 21853 mask 105 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 21853 mask 105 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 21853 mask 106 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 21853 mask 106 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 21853 mask 107 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 21853 mask 107 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 21853 mask 108 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 21853 mask 108 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 21853 mask 109 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 21853 mask 109 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 21853 mask 111 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 21853 mask 111 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 21853 mask 112 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 21853 mask 112 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 21853 mask 113 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 21853 mask 113 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 21853 mask 115 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 21853 mask 115 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 21853 mask 116 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 21853 mask 116 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 21853 mask 118 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 21853 mask 118 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 21853 mask 119 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 21853 mask 119 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 21853 mask 121 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 21853 mask 121 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 21853 mask 123 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 21853 mask 123 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 21853 mask 124 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 21853 mask 124 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 21853 mask 126 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 21853 mask 126 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 21853 mask 128 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 21853 mask 128 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 21853 mask 130 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 21853 mask 130 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 21853 mask 132 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 21853 mask 132 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 21853 mask 135 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 21853 mask 135 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 21853 mask 137 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 21853 mask 137 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 21853 mask 140 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 21853 mask 140 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 21853 mask 142 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 21853 mask 142 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 21853 mask 145 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 21853 mask 145 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 21853 mask 148 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 21853 mask 148 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 21853 mask 151 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 21853 mask 151 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 21853 mask 155 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 21853 mask 155 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 21853 mask 158 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 21853 mask 158 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 21853 mask 162 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 21853 mask 162 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 21853 mask 166 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 21853 mask 166 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 21853 mask 171 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 21853 mask 171 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 21853 mask 176 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 21853 mask 176 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 21853 mask 181 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 21853 mask 181 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 21853 mask 187 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 21853 mask 187 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 21853 mask 194 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 21853 mask 194 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 21853 mask 201 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 21853 mask 201 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 21853 mask 209 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 21853 mask 209 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 21853 mask 218 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 21853 mask 218 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 21853 mask 228 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 21853 mask 228 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 21853 mask 240 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 21853 mask 240 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 21853 mask 254 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 21853 mask 254 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 21853 mask 271 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 21853 mask 271 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 21853 mask 292 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 21853 mask 292 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 21853 mask 318 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 21853 mask 318 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 21853 mask 351 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 21853 mask 351 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 21853 mask 398 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 21853 mask 398 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 21853 mask 470 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 21853 mask 470 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 21853 mask 595 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 21853 mask 595 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 21853 mask 899 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 21853 mask 899 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 21853 mask 266 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 21853 mask 266 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 21853 mask 1 z242 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 41 41 235 P 22323 ops=true :=
  PivotSteps.verify_of_pass 13 41 41 235 P 22323 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 21853 mask 46 22277 z0 z1 step0 (PivotSteps.append 21853 mask 47 22230 z1 z2 step1 (PivotSteps.append 21853 mask 47 22183 z2 z3 step2 (PivotSteps.append 21853 mask 47 22136 z3 z4 step3 (PivotSteps.append 21853 mask 47 22089 z4 z5 step4 (PivotSteps.append 21853 mask 47 22042 z5 z6 step5 (PivotSteps.append 21853 mask 47 21995 z6 z7 step6 (PivotSteps.append 21853 mask 47 21948 z7 z8 step7 (PivotSteps.append 21853 mask 47 21901 z8 z9 step8 (PivotSteps.append 21853 mask 47 21854 z9 z10 step9 (PivotSteps.append 21853 mask 47 21807 z10 z11 step10 (PivotSteps.append 21853 mask 48 21759 z11 z12 step11 (PivotSteps.append 21853 mask 48 21711 z12 z13 step12 (PivotSteps.append 21853 mask 48 21663 z13 z14 step13 (PivotSteps.append 21853 mask 48 21615 z14 z15 step14 (PivotSteps.append 21853 mask 48 21567 z15 z16 step15 (PivotSteps.append 21853 mask 48 21519 z16 z17 step16 (PivotSteps.append 21853 mask 48 21471 z17 z18 step17 (PivotSteps.append 21853 mask 48 21423 z18 z19 step18 (PivotSteps.append 21853 mask 48 21375 z19 z20 step19 (PivotSteps.append 21853 mask 49 21326 z20 z21 step20 (PivotSteps.append 21853 mask 49 21277 z21 z22 step21 (PivotSteps.append 21853 mask 49 21228 z22 z23 step22 (PivotSteps.append 21853 mask 49 21179 z23 z24 step23 (PivotSteps.append 21853 mask 49 21130 z24 z25 step24 (PivotSteps.append 21853 mask 49 21081 z25 z26 step25 (PivotSteps.append 21853 mask 49 21032 z26 z27 step26 (PivotSteps.append 21853 mask 49 20983 z27 z28 step27 (PivotSteps.append 21853 mask 49 20934 z28 z29 step28 (PivotSteps.append 21853 mask 50 20884 z29 z30 step29 (PivotSteps.append 21853 mask 50 20834 z30 z31 step30 (PivotSteps.append 21853 mask 50 20784 z31 z32 step31 (PivotSteps.append 21853 mask 50 20734 z32 z33 step32 (PivotSteps.append 21853 mask 50 20684 z33 z34 step33 (PivotSteps.append 21853 mask 50 20634 z34 z35 step34 (PivotSteps.append 21853 mask 50 20584 z35 z36 step35 (PivotSteps.append 21853 mask 50 20534 z36 z37 step36 (PivotSteps.append 21853 mask 51 20483 z37 z38 step37 (PivotSteps.append 21853 mask 51 20432 z38 z39 step38 (PivotSteps.append 21853 mask 51 20381 z39 z40 step39 (PivotSteps.append 21853 mask 51 20330 z40 z41 step40 (PivotSteps.append 21853 mask 51 20279 z41 z42 step41 (PivotSteps.append 21853 mask 51 20228 z42 z43 step42 (PivotSteps.append 21853 mask 51 20177 z43 z44 step43 (PivotSteps.append 21853 mask 51 20126 z44 z45 step44 (PivotSteps.append 21853 mask 52 20074 z45 z46 step45 (PivotSteps.append 21853 mask 52 20022 z46 z47 step46 (PivotSteps.append 21853 mask 52 19970 z47 z48 step47 (PivotSteps.append 21853 mask 52 19918 z48 z49 step48 (PivotSteps.append 21853 mask 52 19866 z49 z50 step49 (PivotSteps.append 21853 mask 52 19814 z50 z51 step50 (PivotSteps.append 21853 mask 52 19762 z51 z52 step51 (PivotSteps.append 21853 mask 53 19709 z52 z53 step52 (PivotSteps.append 21853 mask 53 19656 z53 z54 step53 (PivotSteps.append 21853 mask 53 19603 z54 z55 step54 (PivotSteps.append 21853 mask 53 19550 z55 z56 step55 (PivotSteps.append 21853 mask 53 19497 z56 z57 step56 (PivotSteps.append 21853 mask 53 19444 z57 z58 step57 (PivotSteps.append 21853 mask 53 19391 z58 z59 step58 (PivotSteps.append 21853 mask 54 19337 z59 z60 step59 (PivotSteps.append 21853 mask 54 19283 z60 z61 step60 (PivotSteps.append 21853 mask 54 19229 z61 z62 step61 (PivotSteps.append 21853 mask 54 19175 z62 z63 step62 (PivotSteps.append 21853 mask 54 19121 z63 z64 step63 (PivotSteps.append 21853 mask 54 19067 z64 z65 step64 (PivotSteps.append 21853 mask 55 19012 z65 z66 step65 (PivotSteps.append 21853 mask 55 18957 z66 z67 step66 (PivotSteps.append 21853 mask 55 18902 z67 z68 step67 (PivotSteps.append 21853 mask 55 18847 z68 z69 step68 (PivotSteps.append 21853 mask 55 18792 z69 z70 step69 (PivotSteps.append 21853 mask 55 18737 z70 z71 step70 (PivotSteps.append 21853 mask 55 18682 z71 z72 step71 (PivotSteps.append 21853 mask 56 18626 z72 z73 step72 (PivotSteps.append 21853 mask 56 18570 z73 z74 step73 (PivotSteps.append 21853 mask 56 18514 z74 z75 step74 (PivotSteps.append 21853 mask 56 18458 z75 z76 step75 (PivotSteps.append 21853 mask 56 18402 z76 z77 step76 (PivotSteps.append 21853 mask 57 18345 z77 z78 step77 (PivotSteps.append 21853 mask 57 18288 z78 z79 step78 (PivotSteps.append 21853 mask 57 18231 z79 z80 step79 (PivotSteps.append 21853 mask 57 18174 z80 z81 step80 (PivotSteps.append 21853 mask 57 18117 z81 z82 step81 (PivotSteps.append 21853 mask 57 18060 z82 z83 step82 (PivotSteps.append 21853 mask 58 18002 z83 z84 step83 (PivotSteps.append 21853 mask 58 17944 z84 z85 step84 (PivotSteps.append 21853 mask 58 17886 z85 z86 step85 (PivotSteps.append 21853 mask 58 17828 z86 z87 step86 (PivotSteps.append 21853 mask 58 17770 z87 z88 step87 (PivotSteps.append 21853 mask 59 17711 z88 z89 step88 (PivotSteps.append 21853 mask 59 17652 z89 z90 step89 (PivotSteps.append 21853 mask 59 17593 z90 z91 step90 (PivotSteps.append 21853 mask 59 17534 z91 z92 step91 (PivotSteps.append 21853 mask 59 17475 z92 z93 step92 (PivotSteps.append 21853 mask 60 17415 z93 z94 step93 (PivotSteps.append 21853 mask 60 17355 z94 z95 step94 (PivotSteps.append 21853 mask 60 17295 z95 z96 step95 (PivotSteps.append 21853 mask 60 17235 z96 z97 step96 (PivotSteps.append 21853 mask 60 17175 z97 z98 step97 (PivotSteps.append 21853 mask 61 17114 z98 z99 step98 (PivotSteps.append 21853 mask 61 17053 z99 z100 step99 (PivotSteps.append 21853 mask 61 16992 z100 z101 step100 (PivotSteps.append 21853 mask 61 16931 z101 z102 step101 (PivotSteps.append 21853 mask 61 16870 z102 z103 step102 (PivotSteps.append 21853 mask 62 16808 z103 z104 step103 (PivotSteps.append 21853 mask 62 16746 z104 z105 step104 (PivotSteps.append 21853 mask 62 16684 z105 z106 step105 (PivotSteps.append 21853 mask 62 16622 z106 z107 step106 (PivotSteps.append 21853 mask 63 16559 z107 z108 step107 (PivotSteps.append 21853 mask 63 16496 z108 z109 step108 (PivotSteps.append 21853 mask 63 16433 z109 z110 step109 (PivotSteps.append 21853 mask 63 16370 z110 z111 step110 (PivotSteps.append 21853 mask 64 16306 z111 z112 step111 (PivotSteps.append 21853 mask 64 16242 z112 z113 step112 (PivotSteps.append 21853 mask 64 16178 z113 z114 step113 (PivotSteps.append 21853 mask 64 16114 z114 z115 step114 (PivotSteps.append 21853 mask 65 16049 z115 z116 step115 (PivotSteps.append 21853 mask 65 15984 z116 z117 step116 (PivotSteps.append 21853 mask 65 15919 z117 z118 step117 (PivotSteps.append 21853 mask 65 15854 z118 z119 step118 (PivotSteps.append 21853 mask 66 15788 z119 z120 step119 (PivotSteps.append 21853 mask 66 15722 z120 z121 step120 (PivotSteps.append 21853 mask 66 15656 z121 z122 step121 (PivotSteps.append 21853 mask 66 15590 z122 z123 step122 (PivotSteps.append 21853 mask 67 15523 z123 z124 step123 (PivotSteps.append 21853 mask 67 15456 z124 z125 step124 (PivotSteps.append 21853 mask 67 15389 z125 z126 step125 (PivotSteps.append 21853 mask 68 15321 z126 z127 step126 (PivotSteps.append 21853 mask 68 15253 z127 z128 step127 (PivotSteps.append 21853 mask 68 15185 z128 z129 step128 (PivotSteps.append 21853 mask 69 15116 z129 z130 step129 (PivotSteps.append 21853 mask 69 15047 z130 z131 step130 (PivotSteps.append 21853 mask 69 14978 z131 z132 step131 (PivotSteps.append 21853 mask 70 14908 z132 z133 step132 (PivotSteps.append 21853 mask 70 14838 z133 z134 step133 (PivotSteps.append 21853 mask 70 14768 z134 z135 step134 (PivotSteps.append 21853 mask 71 14697 z135 z136 step135 (PivotSteps.append 21853 mask 71 14626 z136 z137 step136 (PivotSteps.append 21853 mask 71 14555 z137 z138 step137 (PivotSteps.append 21853 mask 72 14483 z138 z139 step138 (PivotSteps.append 21853 mask 72 14411 z139 z140 step139 (PivotSteps.append 21853 mask 72 14339 z140 z141 step140 (PivotSteps.append 21853 mask 73 14266 z141 z142 step141 (PivotSteps.append 21853 mask 73 14193 z142 z143 step142 (PivotSteps.append 21853 mask 73 14120 z143 z144 step143 (PivotSteps.append 21853 mask 74 14046 z144 z145 step144 (PivotSteps.append 21853 mask 74 13972 z145 z146 step145 (PivotSteps.append 21853 mask 75 13897 z146 z147 step146 (PivotSteps.append 21853 mask 75 13822 z147 z148 step147 (PivotSteps.append 21853 mask 75 13747 z148 z149 step148 (PivotSteps.append 21853 mask 76 13671 z149 z150 step149 (PivotSteps.append 21853 mask 76 13595 z150 z151 step150 (PivotSteps.append 21853 mask 77 13518 z151 z152 step151 (PivotSteps.append 21853 mask 77 13441 z152 z153 step152 (PivotSteps.append 21853 mask 78 13363 z153 z154 step153 (PivotSteps.append 21853 mask 78 13285 z154 z155 step154 (PivotSteps.append 21853 mask 78 13207 z155 z156 step155 (PivotSteps.append 21853 mask 79 13128 z156 z157 step156 (PivotSteps.append 21853 mask 79 13049 z157 z158 step157 (PivotSteps.append 21853 mask 80 12969 z158 z159 step158 (PivotSteps.append 21853 mask 80 12889 z159 z160 step159 (PivotSteps.append 21853 mask 81 12808 z160 z161 step160 (PivotSteps.append 21853 mask 81 12727 z161 z162 step161 (PivotSteps.append 21853 mask 82 12645 z162 z163 step162 (PivotSteps.append 21853 mask 82 12563 z163 z164 step163 (PivotSteps.append 21853 mask 83 12480 z164 z165 step164 (PivotSteps.append 21853 mask 84 12396 z165 z166 step165 (PivotSteps.append 21853 mask 84 12312 z166 z167 step166 (PivotSteps.append 21853 mask 85 12227 z167 z168 step167 (PivotSteps.append 21853 mask 85 12142 z168 z169 step168 (PivotSteps.append 21853 mask 86 12056 z169 z170 step169 (PivotSteps.append 21853 mask 87 11969 z170 z171 step170 (PivotSteps.append 21853 mask 87 11882 z171 z172 step171 (PivotSteps.append 21853 mask 88 11794 z172 z173 step172 (PivotSteps.append 21853 mask 88 11706 z173 z174 step173 (PivotSteps.append 21853 mask 89 11617 z174 z175 step174 (PivotSteps.append 21853 mask 90 11527 z175 z176 step175 (PivotSteps.append 21853 mask 90 11437 z176 z177 step176 (PivotSteps.append 21853 mask 91 11346 z177 z178 step177 (PivotSteps.append 21853 mask 92 11254 z178 z179 step178 (PivotSteps.append 21853 mask 93 11161 z179 z180 step179 (PivotSteps.append 21853 mask 93 11068 z180 z181 step180 (PivotSteps.append 21853 mask 94 10974 z181 z182 step181 (PivotSteps.append 21853 mask 95 10879 z182 z183 step182 (PivotSteps.append 21853 mask 96 10783 z183 z184 step183 (PivotSteps.append 21853 mask 97 10686 z184 z185 step184 (PivotSteps.append 21853 mask 98 10588 z185 z186 step185 (PivotSteps.append 21853 mask 99 10489 z186 z187 step186 (PivotSteps.append 21853 mask 100 10389 z187 z188 step187 (PivotSteps.append 21853 mask 100 10289 z188 z189 step188 (PivotSteps.append 21853 mask 101 10188 z189 z190 step189 (PivotSteps.append 21853 mask 102 10086 z190 z191 step190 (PivotSteps.append 21853 mask 104 9982 z191 z192 step191 (PivotSteps.append 21853 mask 105 9877 z192 z193 step192 (PivotSteps.append 21853 mask 106 9771 z193 z194 step193 (PivotSteps.append 21853 mask 107 9664 z194 z195 step194 (PivotSteps.append 21853 mask 108 9556 z195 z196 step195 (PivotSteps.append 21853 mask 109 9447 z196 z197 step196 (PivotSteps.append 21853 mask 111 9336 z197 z198 step197 (PivotSteps.append 21853 mask 112 9224 z198 z199 step198 (PivotSteps.append 21853 mask 113 9111 z199 z200 step199 (PivotSteps.append 21853 mask 115 8996 z200 z201 step200 (PivotSteps.append 21853 mask 116 8880 z201 z202 step201 (PivotSteps.append 21853 mask 118 8762 z202 z203 step202 (PivotSteps.append 21853 mask 119 8643 z203 z204 step203 (PivotSteps.append 21853 mask 121 8522 z204 z205 step204 (PivotSteps.append 21853 mask 123 8399 z205 z206 step205 (PivotSteps.append 21853 mask 124 8275 z206 z207 step206 (PivotSteps.append 21853 mask 126 8149 z207 z208 step207 (PivotSteps.append 21853 mask 128 8021 z208 z209 step208 (PivotSteps.append 21853 mask 130 7891 z209 z210 step209 (PivotSteps.append 21853 mask 132 7759 z210 z211 step210 (PivotSteps.append 21853 mask 135 7624 z211 z212 step211 (PivotSteps.append 21853 mask 137 7487 z212 z213 step212 (PivotSteps.append 21853 mask 140 7347 z213 z214 step213 (PivotSteps.append 21853 mask 142 7205 z214 z215 step214 (PivotSteps.append 21853 mask 145 7060 z215 z216 step215 (PivotSteps.append 21853 mask 148 6912 z216 z217 step216 (PivotSteps.append 21853 mask 151 6761 z217 z218 step217 (PivotSteps.append 21853 mask 155 6606 z218 z219 step218 (PivotSteps.append 21853 mask 158 6448 z219 z220 step219 (PivotSteps.append 21853 mask 162 6286 z220 z221 step220 (PivotSteps.append 21853 mask 166 6120 z221 z222 step221 (PivotSteps.append 21853 mask 171 5949 z222 z223 step222 (PivotSteps.append 21853 mask 176 5773 z223 z224 step223 (PivotSteps.append 21853 mask 181 5592 z224 z225 step224 (PivotSteps.append 21853 mask 187 5405 z225 z226 step225 (PivotSteps.append 21853 mask 194 5211 z226 z227 step226 (PivotSteps.append 21853 mask 201 5010 z227 z228 step227 (PivotSteps.append 21853 mask 209 4801 z228 z229 step228 (PivotSteps.append 21853 mask 218 4583 z229 z230 step229 (PivotSteps.append 21853 mask 228 4355 z230 z231 step230 (PivotSteps.append 21853 mask 240 4115 z231 z232 step231 (PivotSteps.append 21853 mask 254 3861 z232 z233 step232 (PivotSteps.append 21853 mask 271 3590 z233 z234 step233 (PivotSteps.append 21853 mask 292 3298 z234 z235 step234 (PivotSteps.append 21853 mask 318 2980 z235 z236 step235 (PivotSteps.append 21853 mask 351 2629 z236 z237 step236 (PivotSteps.append 21853 mask 398 2231 z237 z238 step237 (PivotSteps.append 21853 mask 470 1761 z238 z239 step238 (PivotSteps.append 21853 mask 595 1166 z239 z240 step239 (PivotSteps.append 21853 mask 899 267 z240 z241 step240 (PivotSteps.append 21853 mask 266 1 z241 z242 step241 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex21853

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness21853 : BoundedSquare 13 41 :=
  LiftTwo.bounded 13 41 Ex21853.P 22323 Ex21853.ops (by decide) (by decide) Ex21853.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness21853
