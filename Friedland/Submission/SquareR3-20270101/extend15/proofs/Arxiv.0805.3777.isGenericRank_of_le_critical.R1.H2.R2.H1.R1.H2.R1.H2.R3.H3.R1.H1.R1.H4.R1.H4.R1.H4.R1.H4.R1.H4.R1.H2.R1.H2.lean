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
namespace Friedland.Binary.Ex22275
def P : Array Point := #[(1730,29208381816449,22460127347556),(789,4211541649184,14893571890121),(1553,3218610736342,18338984892956),(1824,29336216370623,23899325787184),(862,4084430218146,31236940861957),(83,21303194090772,29327421653570),(531,6846270797944,35122088366708),(1978,34153412568386,22344561544587),(1048,25263792083499,30776318596614),(996,16858278762491,19096292144079),(830,25581729634203,32768924446005),(1881,2150922828444,340242039706),(1606,23905517254137,24826372205987),(1700,19147062055988,26285039075689),(622,21833146784534,11200840950788),(1983,29408077015838,11325047583951),(977,2462132608035,18472806675118),(734,2530684191866,30765487972158),(1195,10594167876761,21201061872474),(1827,15343127682457,5488041206780),(1860,2148258107494,13335196280893),(448,16434707976815,10357669894031),(1034,20985379338507,24853765126605),(286,24602006124913,16551975267953),(578,13769614621314,28145205700990),(287,9153431534383,18172370168866),(1548,31818657712063,32211691629644),(195,16547356214988,2332336531448),(1267,31747703869891,4592286796432),(1638,20048557220855,10570089028687),(514,24546465769779,26697582361091),(2022,7158304484371,15783334603293),(1864,27002315718585,30323889001734),(1091,27745738059052,28167085685721),(2013,5569181880161,30563626453178),(1445,5698757705490,16212024432989),(1660,18628743383922,13065155645056),(1233,4124245298096,13449711560949),(1848,32420976349702,18644028218783),(301,23418061422086,1183273920804),(636,464607311962,3189330497162),(203,23972238094710,27941676702262),(1495,31668554403680,18227004157995),(152,30780179963742,21117314152572),(1841,32283158617636,2688608864989),(1742,22833383795905,15001233989564),(1401,13672414857960,26551083155161),(677,23140586550889,10188547639627),(967,5395556671364,31707748174577),(1147,24307627687672,14699949115591),(207,16110475740875,34221550787178),(725,2782028878236,29749014583564),(890,26003174760591,34208517037168),(648,19151455437809,21373426155574),(1252,4742850278804,8218790956496),(1312,26814512181154,30429204701836),(1870,16956329576664,720687177762),(419,21467759342684,31149924557740),(1980,23692276030958,26061862585918),(1132,20767709633541,10639415542763),(907,31383097994155,20063969177241),(1773,30041723194526,11704878776412),(1068,4658412053605,17360539649810),(534,10916585460848,9220692988386),(128,26334111013112,29029438912985),(1649,29164607851549,27179853586118),(1882,2841768688518,13518014741420),(1124,20916497278000,13502561296036),(1876,24576628830904,5759818543289),(29,5632138369398,32915087398256),(192,7847933533522,8405797837010),(1474,15769562553200,25663662628635),(1721,24994040976498,11754595089977),(817,23707684421457,33135911175463),(1455,30771585900299,16935210382775),(1690,1109881424302,4958186980577),(1608,30667794217354,31312423985717),(1369,19966022327085,21182191689985),(1281,27167464416571,2872118455951),(3,24948014164834,24582990683641),(1254,5828471537904,28506348088936),(1011,2248180668900,12412398387834),(1696,24679995453953,1238716414952),(1777,15703077692853,16405107639284),(683,31136483838029,16146442856533),(500,31948059537446,3569319827816),(1496,21249614429100,27378143998455),(667,3244782400,709319723397),(1442,1369595815009,21049774155802),(1783,11469686896720,4671281165404),(129,29473405865115,11397253920922),(392,1754351943654,24632089671808),(1879,28947259433233,22834404700057),(1163,34277597188582,6860551699359),(455,14606378101982,27562451889341),(489,19298095520349,27353686438989),(1646,33887289475895,3906231179046),(1982,34431176940230,2116908963896),(292,29463834138802,24660027690667),(1645,4594436271662,21614281992419),(1113,519634441527,32859215576488),(918,33407981418389,22885036873827),(187,14691702352076,34111164231432),(165,117322087468,25107015287505),(2035,503428255093,10426557257877),(656,26554568707595,29879179378245),(1793,34488597512540,33720334170431),(1041,23776177587860,13640437244336),(2044,21537235250834,10337124458549),(1911,6700568962326,26241893212700),(1003,21402332724307,33693470977913),(224,6986405397085,34598886469675),(618,10642386306798,4276972460435),(1129,24224818066167,30273158621626),(597,6412293896384,35037421883668),(1448,16733622858012,1340842092658),(256,32469325426712,13794499141958),(1122,22082130665855,13071494936597),(682,764853554621,6703398623685),(1669,32153305064801,12543260734093),(1889,28142571249881,22238436820302),(1107,4075032077589,33651392345211),(417,9027425801512,31731410114066),(1974,22995827939694,1408467049017),(1236,28757043147115,8987159646451),(1121,22693107317473,940172942731),(1204,4047349774199,18300618494144),(590,5436878256126,20030295144855),(912,29950002716063,30818846197471),(188,1486138460547,8079761108170),(1222,7237194541199,27312098512561),(1635,9138320297472,31129147265469),(650,11074823808725,22075654181096),(1179,12910441922009,17677137902137),(496,19967038555755,18428409744958),(595,29888290226612,17843098511091),(377,29777188671246,33265833010805),(388,33821789998250,5124383226261),(1683,21379064399356,31376565625540),(383,17397432306568,14850132949474),(68,22663307006503,2958901241591),(1255,16140069241635,3689100976113),(2010,15322897730364,2213693322788),(1345,30659076216246,14607609881654),(533,6272962638697,5496586697759),(976,13212212086138,33585502993154),(142,10241723718520,27840109871794),(184,4870531126368,15167448163958),(1391,9548360938598,14674556426441),(1552,11872721584262,17472056385679),(267,12922653032014,30403726808730),(1796,3297325847581,11420155872780),(307,27420524015997,8889390633020),(1892,1256795641331,12399907904028),(80,9483464754888,4269499554987),(1726,5257743745992,24341122647671),(1840,20529865996391,12150588655832),(1433,12697166852536,6259261473755),(1891,34808110585431,29210115376172),(1699,4563610990480,8113082942468),(1108,4042824399038,12871239625823),(1400,25703137571375,20989808046375),(802,32853234376893,5041833912712),(1716,10832114780016,112562408583),(1075,30151441737544,23185113033599),(565,25638906273450,25759812647603),(1069,10647528280551,31700888450234),(1663,29396487772122,26315793711543),(483,10528375828221,10316542302468),(1740,3824302109185,24259560689725),(441,19731506679012,32817950979726),(1834,16930368768022,8193100436880),(1392,11860440538730,4994442129106),(1208,28075517662730,15973786497078),(1691,28582905261157,16772330006689),(1946,4373752679711,24890814880115),(859,4082276592153,9087975441359),(1188,17513586404685,979811566536),(564,1328976849739,7322775441007),(923,11786686924253,11786946068609),(1009,24175231673356,33807720697206),(1353,5479924720223,10425142472210),(1314,5862285425254,30906314623841),(2041,19862620613281,19464612032035),(1435,28361282122138,11504653655865),(1878,34887910083672,20865741593584),(1625,3060760677117,2843238078142),(732,28420081355414,18760857728554),(169,6966800607138,10830107282334),(665,7777111471055,13250645854191),(237,13537999580678,5170701143207),(997,3448892458525,4406403136173),(1203,19578152327444,7841770145243),(1291,10198481464743,17885600563859),(687,32373094992990,8324689603903),(1731,27734702432042,6471462839984),(390,25136660694030,13105195311211),(498,7643664401898,23332065316338),(34,2943869532470,30292603005296),(1499,7745408006243,21153281872685),(556,35154257749775,13855652756854),(240,20591193845022,24704986555261),(452,5861673011508,4643174086496),(762,6753540669508,10533064691210),(1628,4047399026156,14665383918514),(350,28918289071757,32597688859643),(873,30008350573159,20796842750109),(1671,973677693784,10485828456391),(1604,18502302545336,12475320775902),(300,26471823103113,8727736709421),(1752,7098193326422,22262725944538),(1429,17489617545114,22412725293147),(449,9025435486612,18622758859746),(93,22553763325838,13241632667996),(1674,35077178730677,298107779686),(1176,28058797840480,33846134262252),(1299,21935325239909,31712871057808),(1918,3681415560433,15527684046520),(1095,16128452471329,13074756580581),(1234,12723316765678,33506299640037),(1394,29096455195711,3201773082143),(55,3685731916149,6528136694034),(255,20980866664399,3821646940736),(1301,17166911221338,3943969555886),(387,19839091322047,21305435159811)]
def ops : ℕ := 0xc0008002000a00100048008000c001c005000b001a0040006000e002600480088014001e005c00a80160030006800c801c0036007400f801e004200800120025005000a80110027004600ac0130029fffe00b0016802e005e00c00198031006400d401a0037006c00e001c803e007600f001d003d007e01000208043008a010802200460090011c024804a0098013c025804e009a0140028805400a6014802b005700b0016402a805b00ba016802e006300bc018002f806400c20188032ffff00cc019c034006a00d201b4036006b00dc01bc038807200e601c003a007500ee01d803d807800f401f803c807d00fe01f004080800104020c0420085010c021c044008901140238045808c0124023ffff8090011a02440498095012e025804d009c0128026004c809b013c027405000a20146027c05200a1014e029405500a8014c02a405580ac015a02c405700af016002d005980b2016a02e005b00ba017202f005b80bf017602f405f00c60184030c06380c00182031006280c9fffe032806400cb0198033406700d301a2034006900d601a8033c06a80d701b0036c06c80da01ba037c06f00dc01c4038007180e401c2039c07300e501d003b407480ea01d603b007780f201dc03c7fff80f501e603c007a00f601f003f007b80f901f4040007d80fd0204040407f00ff020604140820107020c042408801080214042c086010d021c043c08901140226045408b81160222046408d81180234047408e011e023e04840918122024004980920125024e04a0094812afffe04ac096012d025c04bc0988130026604c809a8134026e04e009b0139027804ec09d013e027a04fc0a18149028005080a08147029005180a50144028a05300a5814d029c05400a8815302a805480a7815702aa055bfff815802b405640ae015d02b6057c0af016102c005880b1816502c805980b4016a02d8059c0b5816d02e005b80b4817102de05c80bb017302e805dc0bc817802f805ec0ba817d02f405fc0c0018802fc060c0c08185030406100c30187031606240c6018a03200637fff818f031c06440c90193032a06600cd8194032e06640cb019d033e06780d0819a034006880ce01a3034c06a00d481a4034e06ac0d501a5035806b80d681b0035e06c40d901b4036a06d80dd81b3fffe06e40db81bc037006e80e081be038007080de81c5038807200df81c6038e07240e501cb038607300e681cf03a007380e981d103a807480eb01d503ae07600ed01dd03b207700ef01e003b607840ef81e403c407a00f281e303cc079c0f581ec03d407a40f701edfffe07bc0f901f003e807c40f981f603ee07d40fc81f803f607f00ff01fd03f407fc1000208040608081020201040a0824103020a0416081c1060216041a083c1070210042a084410902130428086010c821a042e0877fff821b04380880111821e043e08841110227044a08981148224045808a0115022b045a08bc1170231046008c811a8234046c08cc11c023a047208f011f023b046e08f411f824204800910123024104860920123824504920928126024b049a0938127825104aa0943fff825304b0094812a025a04ac095c12d825904ba0970131825e04c2098012f826504ce0988132026604d009a8135826904d809b4137027004e609bc139027404e209d813c827504f009f013d027d04f609dc13f7fff050009fc1418282050c0a101428281050e0a24145028b05100a34146028e05200a3c1488292052e0a6414a829305280a5814d829a05300a7014e829e053e0a8015082a205460a9415302a4054e0aa015482aa05560ab015682b0055c0acc15782b205620adc15affff056c0ad015c82b805740af015f82bd05760af816002c105840b1016282c3058e0b2416302c805960b3016502cd059c0b3c16a02d305a40b5c16802d805aa0b4416d82d605b40b6416e02dd05be0b8c16f02e105c00b93fff82e605c40b9c17502eb05ca0ba017482ec05da0bc817802ef05e60bb817a02f105ea0bdc17c82f605f40be017d82fc05fa0c0018082fe05fe0c0c183030206080c1c185030806120c14185830d06180c44187030f06200c4c18d031406240c5c18affff06300c5818e031906360c741900323063c0c7c191032606420c90192832706500ca4195832a065c0cbc196833006620ccc199033506580cd819a033706700ce419d033d06780cec19f0341067e0d101a18340fffe0d1c1a10348068a0d181a4834a06980d2c1a6834e069e0d401a9035106aa0d4c1ab035906a80d5c1ac035b06ba0d681b0835f06b80d781b0036306c40d901b4036606d20dac1b2836d06d40dc01b3836e06de0dc41b6037206ec0dd01b9837506ee0de41bc037bfffe0de81be037d06fc0e001c2037f07020e081c18385070c0e1c1c4038907140e2c1c6038d07220e381c7839307200e541ca0392072e0e581cf039b07320e701cc039d07340e7c1d003a507420e901d103a80747fffc1d483ac074c0eac1d503a7075a0eb81d783b107600ed01d983b2076a0ed81db83b9077a0eec1dc03ba077c0efc1de03c007820f081e183c607880f1c1e283c807920f2c1e503cc079a0f441e803d207ac0f3c1e703d307a80f541ed03d707b00f641ee83db07bc0f7c1ee03e007c40f901f0ffff07c60f941f683e607d00fa81f383f007d80fa41f583ef07e20fc81f703f307e80fd41fb03fc07f60fe81fc03f707fc0fe4200840608000ffc20103fd0808101420184070810102ffff84160814104c207040c081e104420484100824103420a8414082e106020f84190834106c20e041d083c108021084220848108c212842808521098215042b084e10b0216842e086010bc2188436086610c821a0435087010dc21c843b087410f421f843e088010f0222ffff088211182210443088e1110224044b08941134224844f08981144228044e08a4114c22b845908ac115022a845b08ba116822c045e08be1170230046108c4118c232046608d21194234046a08ce11b42367fff08d611bc238047108ec11b8239047408e611d423c047708f411f423f847b08f211f823e048009081204242848609061224243848209141230244048b091c1240248848f091a124824a84930932125024b049d0930125c24d049b0938127824f84a409401288251ffff094a128425484a7094c12a025504ad095612b025804ae095e12c825884b4096612d825c04b7096a12e825e04b9097a12ec25f04c0097e130826084c30988132026384c50992131826504cb0998134026684ce099ffffc26904d109aa135c26984d409ac136026c84dc09b4136c26e84e009be137827104e109c8139427384e609c613a027484ea09d613b027904ee09da13bc27a04f009ec13c427b84f509e613e027d04f909f613f027f84fe09fa140028105030a0214142820507fffe141828485080a141430285850d0a1c143c28805110a24144c28a05170a2c145428c05190a36146828e051d0a3e148429005220a3c149029185260a4e149429405290a5414ac296852f0a6014b029705310a6414cffff85340a6c14f029a85380a7214e829d85370a7c14f42a005410a7e15082a205460a86151c2a2854a0a90152c2a4854d0aa015382a985540aa2153c2a905550ab0155c2a6055b0ab215682ab055c0aba15802b0855f0ac615782b105640acc15942b505680ad7fffc2b385690ada15b02b705710ae015c82b785740aea15dc2b985760af815e02bc857a0af615f82be85800afe16042c105880b0616102c2858a0b0e16182c5858c0b12163c2c685920b1c16442cc85900b28164c2ca8596fffe165c2cc059e0b3a16702cf859b0b4016842d105a30b4816a02d285a60b5216ac2d505ac0b4e16c42d685ae0b5e16c02da05b30b6a16d82dc05b20b6e16e82df05bb0b7217082de05bf0b7a17002e085c30b8a17202e305c70b92172c2e205ce0b9817282e685d0fffe173c2ea05d10ba617582e905d70bb817642ec05d50bba17802ed05de0bbe17842f105db0bc8178c2f285e70bcc17a02f605e90bda17a82f705eb0be017bc2f885f30bec17c82fa05f50bf017e42fdffff0bee17e82fe05fe0bfa17fc30286000c02180830186060c08182430386080c14182c306860e0c26183c30606100c22185030b86120c2a185830c061e0c34186c30e861f0c46188030c86220c38188431286240c4e189831486320c5a18a031586310c5418b03170630fffe18bc31a06360c6e18cc31a86390c7018f031f863d0c7618e8321063e0c80191032306470c8a190432406430c981928328064d0ca81924327064b0ca21948329864f0cac195432c06570cb8196432d065dfffe197832d86600cc2198832f86640cca199c33186680cd419a433586660cda19b0338066e0cde19cc33886720ce819d433b06790cf019f433f86770cf419ec33f06810cf81a0c34106870d081a1834606880d0a1a24345868a0d1e1a40346868e0d241a4434a86940d27fffc34b06970d301a6434e869a0d3c1a7c34d86a10d381a8c35006a20d481a9835286aa0d561a9c35406ae0d521abc35606ad0d601ac435986b70d641ae435a86b40d761ad835e86b80d781af835f86c00d741b1036086c20d8a1b1ffff86c30d941b2036306c90d981b4036586cd0d9e1b3836986d60da41b4436a06db0db81b5436e86d80dbc1b8037106e50dbe1b8437386e30dd21b9037406ea0dcc1bb837606f00dea1bac37686ef0de41bc437986f40dec1bdc37c06fa0df3fffc37f06fc0df61c0037f87ea0e081fa43f587ed0fdc1fc43f787ec0fe01fd03f907f70ff01fcc3fb07f50ff21fe83fd87fc0ffa1ff83ff8801100620004010804100a201c4040806101420304058809101c2037fff880f1024204040988141030204440b881a1032206c40b081c103a207c40f0820104a20884118821104c20904138828105220a8415882f106020b84160831106420b441b8834107420cc41c8836107820e041f083b108220d441f883d108621004220845108c1bf7fff88471090212c425084910982134427884e10a62144428085510a4215842a085810b4215c42c885d10b8217c430085e10b62184433086210c8218c432886b10ce21a4436086810dc21a8436887010e221c843a7fff10ea21cc43b087910ee21e843c087e10f621f443f88801102220843e088311082218442888711102224445088d111622304478891111c224044988921128225844a8898112e226444d089e1140227c44e88a211422290451889b114a229c45488a6115022a838088acfffe22ac45708ad116022bc45908b1116822cc45a88b6116e22e445c08bc117c22e845e88c0117622fc46308c21182230c46208c5118e232046688ca1196233846608cf11a0234846a88d111ac235046988d711b0236446dffff11bc236846e08dd11be238047108e411c6239447308e111ce23b447708e811d223a847588ec11de23c847808f111ea23d047988f911ee23e047d88fa11fe240047e08fd11fc24044810907120624104830909121a24284828908121624384860703121ffffc48809111226244848a89171228246848b091b1230247048c891f1240248848e891e124224904950925124e24a0495892912582498497892d126424c04988933125c24d049b093a127024dc49c8935127624f049effff127c250049f89411284250c4a20945128c25204a38949129625344a5094c129c253c4a8895412a425544a9895612ae25604ac895a12b625744af096012be25844b1895c12ce25884b2096512d025984b4896c12dc25a84b6896b12de25c44b809740e0425c84bcffff12e625d44bb097812f425dc4bd897c12fc26084bf89801302260c4c28984130c261c4c4098a1312262c4c7898c131c26344c80993132426444ca0995132e26584cc099a133626704cc899d133c26844d0099ffffe26944d209a3134e26884d409a6135226ac4d809ac135a26cc4d709b1135e26c84da09b5137226e04dd09b6137826dc4dd89bd137c27044e009bf138627084e209c5138c271c4e409c91398272c4e709cd139427404e789d113a4274c4ea89d413bc1c2bfff89d813ac27684ee09d913b6277c4f109e313c227a04f209dd13c027984f289ea13ce27b44f489ef13e027b04f589ee13e627c84f889f513f227d84fa09f713f027e84fe09fb13fa27f850109ff14002804501ffff140c28285028a07141228205078a0b141828345080a0e142228545098a121428286850b0a191430285c50d8a1c143a28785108a24144a287c5100a26144628885138a2a145028ac5160a29145a28c05170a2f146428d051a8a36146628dc51c8a3a147028ec3848a3dfffe28f851f8a401482290851e0a46148a291c5218a48149229105258a4a149a29305270a50149e294c5290a5614a2296052a0a5514b4296c52b8a5914ba297c52e0a6114c029905310a6514d029a45350a66fffe299c5318a6c14da29ac5390a6e14de29c053b8a7114e629d853a0a7814f229d453d8a7c14f429f853f8a7d15042a0c5400a8115082a185440a8515122a345438a8a151e2a305488a93151c2a4854a0a90152e2a5454c8a9a152c2a7054f0a9d15302a7c54d8708fffe2a845500aa2154a2a905538aa615522aa85518aa815562ab05570aaf15622ab45580ab215662ad055a8ab9156e2aec55d0abf156c2af055e8ac1157c2b085600ac315882b145630ac715902b305648aca15962b345677fff15a42b405698acf15a22b5856c8ad515b02b5056b8ada15bc2b8056e0adb15be2b8856e8ae115c62b985750ae415ce2ba05758aef15da2ba45790aec15dc2bc05798af415e22bd457b8af815ec2bec57d0afd15f22bf057f0b0015fe2c045818b070e0ffffc5820b0816042c185848b0516142c345858b0f16182c4058a8b0e16222c4c58b0b1916302c5c58d8b1416342c7458e0b1e163e2c845918b2216402c945930b24164e2ca05950b2d16522cb05958b33165c2cbc5988b341665fffc59b8b35166c2cc059c0b3c16722ce859e8b3b167c2d045a18b4016842d105a30b4716902d145a60b4a169c2d345a48b4b16a02d3c5a88b5316a82d485aa8b5916ae2d585ac0b5c16be2d685ad8b5d16c42d9c5b30b6016c22d905af0b6516c61c2ffff8b6e16d02da45b50b6d16de2dac5b88b7016e42dd05b98b7816ec2de45ba8b7716f42df05bd8b8116fa2dfc5bf0b8217002e105c28b8617062e1c5c50b8817122e345c60b90171c2e2c5c78b9217282e4c5c88b96172bfffc5cc0b9717342e705ce8b9f17362e805cf0ba217422e905d18ba6174e2e945d40ba917562eb05d68bae17542ecc5d80baf17622ed05d90bb6176a2edc5dc0bb917742ef05dd8bbd177e2ef85e00bc417822f1c5e18bca17922f085e40bce178a2f3c3868bcbfffe2f305e88bcd17a02f485e98bd417ac2f545eb8bdb17b02f785ec8bda17b82f745f10be017be2f845f18be417ca2f985f40be717d22fa85f60bed17de2fc05f70bf217d62fc45fc8bf417ee2fd45fc0bf6fffe2fec5fe8bfa17fe2ff86000bfc1804300c6008c04180e30146040c09180c30286068c0b182230306078c0e1824304c6080c141830305860b8c1b182a307060c8c22183c308c60f8c1d183430906128c21184e30986140c29185430b46158c2c185c30c0617870c0e1c30cbfff8c31186c30cc61a8c37186830ec61c0c39187a310861f0c3a1878310461f8c40188631146220c46188e31206248c4c189431386258c5018a2313c6290c5718a6315462a0c5818b2315862d0c5b18b9fffc62e8c5f0e1e318062f0c6118c4318c6320c6618ca31a06348c6c18d431ac6338c6d18dc31bc6388c7418e031d46390c7618ee31cc63c0c7918f831ec63f0c7d18fe32046420c80190a320c6410c861910321c6450c89191c322c6460c8f192432346488c940e22324064affff1926325864c8c98192e326c64d0c9c193e32746500ca8193c32846518ca2194a32906530caa195632a46560cad195e32c06570cb1196632c865a0cb5196e32d865c0cbd197232f065d8cba197e3303fff8cbe198633186610cc4198a331c6608cc8199233306658cca199c33346680ccf19a2335c6690cd319ac335466d0cd919b0337066d8cdd19bc337c6700ce319c233906710ce619ca339c6740cec19d433a46758cee19da33bc6780cf119e433d86798cf419ee1c43fff8cf819f233d467d8cfd19f4340067f8cfc19fc340c6810d041a0a34186840d071a1234286858d0c1a1a34386878d101a32344468a8d121a3434506898d161a30345c68d8d1d1a42347068f8d1e1a40348c6928d24fffe34986960d221a4e34a06948d2a1a6034b46958d311a5e34c86998d341a6a34e069d0d3b1a7234d869e8d3e1a6e350069e0d411a7e35086a18d451a88351c6a30d491a9035286a58d511a9835386a78d4d1aa435406aa0d531aaa355c6ac8d5a1aba35583890d581ac5fffc6ae0d5f1abc359c6b00d631ac235906b30d681aca35a46b58d6d1ad835bc6b70d701ae235c86b98d751ad435d06be0d771b0435d86bc0d791af435ec6be8d7f1afc36046c20d801b2236186c48d85fffe36286c68d8c1b1e364c6c90d8b1b1c36586c80d951b2836606cc8d971b3636786ce0da01b3e36686ce8da21b4836846d18da61b4a36a46d50da71b5636a06d60dad1b5c36bc6d90db01b6236dc6db0db41b6636e06dc8dbb1b7436f06e00dbe1b8237106df87130e2e370ffff8dbd1b8437146e30dc91b90372c6e60dc71b9437346e70dd01ba237486ea0dcf1bae374c6ec0ddb1bb237546eb0dda1bb837746ef8de11bbc37806f18de51bc837986f38deb1bd037a46f50ded1be037b838a8decfffe37bc6f88df41be637d46fb0df71bf037ec6f90dfa1bf237f06fe8dfe1bfe38007008e031c0e38187010e0b1c0a38207048e0d1c0838487060e0a1c2038387088e181c2838547098e191c2c385c70d0e1b1c3838747128e1f1c4238787138e200e2838887137fff1c4838a07118e291c5638b87178e2a1c5a38b07180e321c6238cc71b8e351c7238d07200e361c7038f871f8e3a1c8239087230e441c8638f47228e491c8e39207258e4e1ca039287278e4c1ca63934728ffff1ca4395472b0e541cb2396872b8e5d1cca396072f0e5c1cb6397c7300e611cc4399c7340e631ccc39ac7388e6a1cda39b873c0e6f1ce039d07360e721ce639dc73b0e7a1cf239d473d8e7c1cfa39fc73f0e821d083a007408e851d063a187440e8a1d0e1c58744ffff1d1c3a2c7480e911d183a3c74a0e8d1d263a5474b8e991d243a6874e8e981d363a7074f0ea11d483a8874f8ea61d403a8c7528ea81d4e3aa87548eab1d5a3abc7560eb11d5c3ac07598eb51d683f4c7e90fd41fabfffc7eb0fd91fb63f5c7ec0fda1fba3f7c7ef0fdc1b0e3f807f10fe11fc83f9c7f30fe31fca3fa47f50feb1fd03fbc7f60fed1fe03fc47f98fee1fec3fc87fa0ff51ff03fec7ff0ffd1ff23fdc7fd1001200640007fe10021ffe4014803900620143ae838c9004fffe4020807100920164030808100f201a404c80910112028405480b90162030406480d101d2038407880d9022203e40808129021204640908149026204e40a0815102d205640b88181035205840c48179032206c40d3fff903a207240dc819903b2078410081c1041208840f881f903d208a4118821904a2084413c824104720964124827104c20a6414082b104d20a2414882a905920a8416882b905c20b0417482d905e20be4188830906320c84194833106920ce418075b0718fffe3af8834106a20d641b4836106f20e641b8838107120e841c883b907e20ec41e083c907b20ea41e883f907c20fa420c840108221024210842908721104218847108a2112422c846108f211a424084890922129fffc84b90961d72425484990992138426884c109b213c4274850109f2142428885290a42150428c85390a9214c42a885610ad215642b885790b1216442c085990b4216e42f885a90b8217642f485b10b9217442f085f90c2218c430086210c12190430c8638eb20e34432c86490c5fffe433086510cd219c433c86810d121a6434886b90d421aa436086c90db21ac437486d10e121b8437887010e621be439087290e721dc438887190e821d843a487810ea21da43c487590f221de43d087b90f621e7fffc87c10f521f243e887d90ff21fc440087e910221f844048819104220a441c884910a22164420883110f221a44388899110221844508889116222e444888a911b2230446888c911c2244448088f1123224844748931121223e449c894112b1d701c73fff912a0e3a3adc8949125225c44bc898912d226044cc899112c227244e889a9134226c44dc89c113d227644f889e113f228045188a11141228a450c8a211472290452c8a5114e229845348a4914f22a045488aaffff1d761c6c8a9915122ac45608ab915422b445648af115b22ba457c8b0115c22c245908b1116522cc459c8b1916822d245ac8b5116d22e245b88b7916c22e045d08b9917522e445d88bb917822f245e88bd917c230845f48bf918122fc46088c01186230e3af438f1188fffe3b208c1918b231846248c2918a231a46388c79193232046508c89192232a466c8cb9196233046648cd11a1233846748cf119f2340468c8d291a22348469c8d411ac234c46a48d511ab235a46c08d711b4fffe3afc8d791b1236446cc8dc11b5236c46e48df91b7237646e88de11bd238046f88e211c22382470c8e411c9238c47148e391ca239647308e691cf239c47448e811d423a647488eb11df23b0475c8ee11d923b647548ef11da23ba47848f191e023c847947630720fffe47988f491e723d447ac8f111e823d847c08f891ed23dc47bc8f911f423ea47e08f991f723ec47e88fd91fc23fc47e48fe91ff240048049019202240e4814903120424124834909920b24104830905120e2421fffc90792142424484490a92162430485c90e12222432486890f121f244048749109223243648909139225245048a4915922c244c48bc917122a246048b49191233246248dc91a1239247048ec91a923c246c48e8920123d247c49049219242247e49109230ec40e43fffc9238ec7248a4920924924a2498492c9271252249e4934929925024ae4950928925524ac496c92c125a24ba498092c925c24c6497c92f126224c84984932926724d049a8933126c24da49bc934926b24dc49c87629274fffe49dc939927124ec49e4938127524f449f093c127b24fc49f493f9280250a4a04941128325124a109439288250c4a2c947128a251a4a30949929225204a5094b1295251e4a4494c1299252e4a6894e929c25364a7c94f12a025424a8895292a31d941c889527fff254c4a9c95492aa25584aa095692af25564ac495b12ae25604ac895992b5256e4ad095c12b925744aec95e92bc25824af895f92c025844b1496192c4258c4b1c96412ca259a4b3096492ce25964b3c96812d125a7fffc96d92d525a84b5c96c92d825ba4b6896b12df25bc4b8496912e525c44b7097012e325c84b9897412ea25d64bb497492e725d84bb897812ef25e24bc897a12f325ec4bdc97a92f825f44be497d92fd25f84c0097f92fe26024c14983130226063b2c391ffff1d924c1c982130826144c2c984930c261c4c3c986931026244c5098d9311262a4c4c98c1316262e4c6498f132126384c68991131f26464c809939324263a4c94993132826524cb0997132b26544cc8998132dfffe4cbc9988ece26684ccc99b933a266a4ce499b133b26704cf499e133e267e4d009a2934126864d109a11346268e4d209a4934a269a4d3c9a6134e26964d409a9135126aa4d4c9aa135626ae4d649ac135a26ba4d6c9b1935c26bc4d7c9b0136126c44d94766072426c9fffc9b3936926d64d989b4136c26da4dc09b8936a26de4db89b9137326ec4dd09bb937526f04de49bd137b26f84df49bf938027084df89c0938527104e089c3138727064e249c6139027144e2c9c8938e271a4e3ffff939227264e589ca939427304e5c9cd1399273c4e6c9ce939c27444e849cf93a027484e949d413a3274c4e9c9d593a927544eb09d713ad275e4ec49da13b027644ecc9da93b727704ed89dd13bb27784ef89de93bf27724f049e013c327844f149e20ecd0e4a1c7c9e47fff278c4f249e513c727964f389e613cd27a24f409e793d227a64f509ea93d627b04f689ec93dd27ae4f6c9ee13de27c04f8c9f093df27c44f909f393e827d24f949f313ec27d44fac9f693f027dc4fbc39413f527e84fcffff93f127ee4fc89fc13f627f24fe89fe13ff28044fec9fe93fe28065004a03140d28005010a0294072812502ca04140a28185038a089412282c504ca07941828205050a0a941728325070a0d941a283c507ca11942128505080a0e94241d9e1ca8a13142728445094a157fff285650b0a149430285a50b8a191431285e50d8a1b9433286a50d0a1c143b287a50e8a1c943e287850fca20144328825110a231442288a5120a23944b28925128a26144f289a5148a271451fffe514ca28145628a85160a2c945728aa5168a2d945c28ba5178a2f946128c05188a32946328c85198a34146728d451a4a36146b28da51b8a37947428e051c4a3c147228e651e4a3d947528ec51e8a3e147d28fc51dca41148128fe520ca401484290a3b403949489fffe521ca45148629165220a49148c291e5234a47149029225258a499494292a5260a4b949a2936527ca4e949c29445264a4f14a02942528ca5394a5294852a4a5414a6295452aca5614b0295a52b8a5894b2295e52d0a59ffff296a52e0a5b14b7297252e8a5d94be297a52f0a6094bf29805308a6594c529885318a6414c3299e5324a6514c729985338a6814cd29a25348a6994d429b05354a6b94dd29b45358a6d94df29b25370a7014e229bc538ca7294e129c8539c7688726fffe53a0a7314e929d453b0a7714ed29d653c4a7794f029e453cca7a94f929ec53dca7d94f429f853e8a7e94f829fe5408a7f15032a005410a8315012a105424a8295072a14542ca86150e2a1a5440a8895132a2a5448a879514fffe545ca8b151b2a325460a8f951a2a3a5480a8f15222a485470a9095232a50549ca9295292a5454b0a93152e2a5654b4a9795322a6054c4a9a95362a6e54cca9c15342a7254f4a9d953a2a7c54f0aa015472a7e5508aa195442a8c5514aa50ed20e4e5527fff872b2a985520aa0954d2a9c552caa8154f2aa45550aa995562aa2555caaa95582ab65568aae155e2aba5564ab0155f2ac25590ab115662ad255a8ab195672ad05594ab6956b2ade55d4ab715702ae655cbfff95742ae255dc39795782af655e4abb157d2af455fcabe15812b0055f8ac195822b085624ac295862b16561cac4158a2b185638ac8958d2b205648aca958f2b28564cacb959d2b2c5664acd159f2b305670acf159b2b425680ad215a62b44568cad415a51da61cb0ad57fff2b4e56a4ad695ab2b5c56bcad615b12b6056c8ad995b72b6856e0ada95b92b7856d8add95ba2b7c56fcade95c02b825708ae595c42b86571cae295c82b8c5724ae515cc2b9a5740ae895cf2b9c574cae97fff2ba85754aeb15d72bb25760aed95dc2bb45780af095de2bba577caf195e52bc45798af215e72bd457a4af895e82bd657b4af615ee2bde57c0af915f42bea57d8af995f92bf057dcafd95fd2c0257f8afd15ff2c04580cb0015fc2c0a5818b0216072c103b5439a96092c15fffcb06160e2c165834b0796122c2e584cb0816142c2a5860b0896162c345870b0f16192c3a587cb0d96212c405888b1196272c485898b1496252c5658a8b1696282c5858c8b1716302c5e58c4b1996342c6bfffcb1c16362c6e58e4b1d163b2c7858f8b2116402c7a58fcb2096432c885914b2516472c8c592cb2616482ca65934b2716542ca05924b2a965b2cac595cb2c16592cb45980b2e96622cbc5970b2f96642cca5998b3196672cc259a4b35166e2ce059b476a07362cd659a3fff966f2ce259c8b3616752ce659d8b3e16772ce859e0b3e96792cfc59e8b3d967f2d025a00b4196822d085a18b4596852d0e5a38b44168c2d145a24b4696902d285a60b48968f2d245a4cb4a96962d2e5a6bfff96992d365a70b4e96a02d3c5a8cb53169f2d425a88b5216ae2d4a5aa8b5796ad2d605ac8b5896b42d6a5accb5b16b72d765b04b5d16bc2d705af4b5c96c02d865b08b5f16bf2d8a5b10b6316c72d905b38b6696c92d985b28b6596cf2da05b4cb6a0ed70e6ffffcb6a96d12dac5b6cb6e16d22db25b74bde17c12f765ef4bdf97c42f7c5f0cbe017c22f8a5f18be497c72f985f2cbe417ca2f9c5f34be797d02fa25f4cbea97d42fa45f58beb97da2fb85f60bec97db2fbe5f77fff97de2fc25f88bf217e62fc65f94bf017e72fd45facbf617e82fd25fb8bf697f22fe05ff0bfa17ef2fe25fccbfb17fb2ffc5fdcbfc97fa2ff06008bfa97fd30066000c0097ff300a6030c0218063012601cc05180830166034c08980f302c6040c0996da1dbc1ce3fff8ed6301c6048c0a9814302e6060c0c981b30386068c0f1821303a607cc10182430446098c1418233056609cc161825305260a8c171831305a60c8c19982f306060d4c1c9834307060dcc1b183a307a60f0c200ed8307660fffff98423082610cc23983e30886114c2418463092612cc26184a309e6150c26984e30a66140c28985530a4615cc2b185930b06168c2d985c30ba6178c2f986030c26188c32986630d06190c31986b30da619cc34986c30d461bcc3818712dbe3b6c39d186efffe61d0c3a987630e461ccc3c187a30ee61ecc3e187d30f26200c3f187f31046204c41988431126218c42988a3122621cc469888311c622cc47988c31206248c4a9893312c6250c4c989731386260c4d989d3135fffcc50189e313e6288c5198a1314a6290c5318a7315062a4c5518ac315a62acc5718af316262c8c5a18b5316662c0c5c18b6317262dcc5d98bc317c62e8c6118bd317e6310c6298c3318e6304c6018cb318c6320c6818ca319a6344c6498ce31985b78770873dfffe3b64c6918cf31a8634cc6a98d631b46370c6b98d831ba6364c6d98e031c46378c6f98e431c26394c7418e331ce63a4c7518eb31d863b4c7318ee31de63c0c7b18f131e863ccc7b98f231ea63f4c7d18f931fdfffc76d18f8320063ecc7e190132066408c7f990732086418c84190532126430c85190d32166438c87991232206444c899916322a645cc8a191832326474c8d9920323c6468c91191f324c6484c93991c32466490c941925325264a8c96192b325c64ccb708edd0e7dfffc39d992d325e64c4c991936326864c0c9a9938326e64e8c9d993c327264f8c9f993d32886504ca01942328c650cca299483294651cca4994b329e6530ca7194d32a26548caa195032a66558cae995732aa6560cacffff0e826568cad995e32b86584caf996032c46590cb1996632dc6594cb3996832d265a8cb5996c32e465b4cb8197332e265bccba197532ec65dccbc197a32f265eccbe997f32f86600cc1997e33026608cc2198633146614cc3998b33106624cc696e21dc41ce7fff999033246630cc71991331e6658cca999333306650ccb99993334666ccce999c33406678ccf99a233426690cd199a7334c6694cd419ab335266a8cd619ae335e66c0cd919b1336e66cccda99b8335a66d8cda7fff337266f4cdd99bc337466f8ce019bf33826708ce319c533886720ce199c933966728ce619cd339e6744ce399ce33a46740ce999d433aa675ccec99d633b66760ced19dd33c06770cf099df33c4678ccf219de33ca6798cf419e733d467accf619ed2dc63b7c3a17fff33d267bccf819ee33e467c4cfa19f333ea67dccfb19f833f467eccfc99fd33f867fccff1a0034046810d009a03340a6818d039a0834126828d059a0c341a6838d079a1034266844d0a1a1634246854d0b9a1afffe6860d0e1a1e3432686cd101a1f34446884d0e9a26344a6890d139a29344668a8d141a32345868b4d171a30345668d0d179a39346668d4d189a37347068d8d1d1a3c34766900d1e9a3f347c6904d211a43348c6910d239a4534906938d249a4a34985b80770074334966934d281a4f34a26948d2b1a54fffe6960d2d1a5334b66954d2c9a5d34b86978d311a6734c66980d2f9a5734c86984d329a6634d269a8d369a6834d669b0d379a6e34e069c8d389a7334ea69d0d3b1a7734f069ebfff9a7934f869ecd3f1a82350069f4d429a7f35106a04d419a84351c6a18d449a8735146a30d489a8d351e6a2cd499a92352a6a40d4b1a9735286a60d4c9a9c35366a78d4d1a9d353e6a88d531aa035426a94d519aa735506a90d549aab35546ab0b728ee50e806ab8d57ffff35626ad0d569ab0356a6ac8d5b1ab735746ae0d599abb35726af4d5f1ac535806b04d5f9abc358c6b0cd659ac235886b34d661acf35926b1cd671ad035a26b20d651ad735a46b4cd6a1ad635aa6b73fff9ad835b46b64d6e9ade35be6b88d6d9ae035c86b84d719ae635ca6b9cd749ae835d46bacd779aed35dc6bc0d7c1af135e86bb0d791af735e66becd7b1afc35f46be4d7a9afe35fa6bfcd801b0336046c18d821b0736026c14d841b0c36126c28d8796e61dcc1cf3fff873f36166c44d869b1036246c38d8a1b1636266c54d8c1b1736326c78d8d1b1c363e6c74d909b1b36406c90d919b22364a6c9cd941b2636526ca8d959b2d365c6cc4d979b2c36606cc8d999b34366a6cd8d9c7fff0e8a6cdcd9c9b3a367c6d00d9d9b3c367a6cfcda19b4236826d10da29b4636906d1cda49b4a36966d30da69b4e36a26d40da99b4f36a46d50daa9b5736ac6d64dac1b5a36b66d70dae9b5e36be6d80db09b6536c46d90db19b6836cc6da4db39b6a2dce3b8c3a2164ffffe6db4db59b6c36e26db8db91b6f36ea6dc0dba1b7636ee6de0db99b7936f66df0dbd1b7d36fc6dfcdc01b8137086e08dc29b8637106e0cdc39b8937146e2cdc61b8d371e6e40dc71b9137266e48dca9b9737286e64dcb7fff37386e60dcf1b9b2ca26e80dcd1b9d37426e90dd19b9f37446e98dd29ba9374e6ea0dd51bad375c6eacdd81bac375e6ec4dda1bb237666ed4ddc1bb6376e6ee8ddc9bbb377a6ef8dde1bc4377e6f00de11bc1378a6f18de19bca37985ba877887472dc86f27fff9bce1de66f20de39bcb37a06f44de69bd337a46f50deb9bcf37aa6f60dec9bdb37bc6f58ded1be837b86f7cdf09bdd37c06f8cdf11bea37ca6facdf31be737d26fbcdf61be437dc6fc0df91bed37e63b9cdf8ffff2dd26fd0dfc9bf537ee6fecdfb1bfd37f46fe0dff9bfc37fc7020e001c0338027008e029c04380e7040e031c0b38127030e069c0a381c7044e079c13382e7058e091c1538367064e0a1c1838347074e0f1c1c38407084e0f9c223848708cb760ef20e8dfffc77a16e8384a7098e141c2c385470a4e139c2b385a70b8e189c33385e70c0e1a1c36386470f0e1a9c37387070e8e1c9c3d387670f8e219c3f38847100e221c4538907118e269c4738827124e261c4b3894713bfff9c4f1dec7140b769c5538a67144e291c5438ac715ce2d9c5938b07168e2e1c5e38ba7180e2f9c6238c27190e319c6538ce7198e341c6b38d271b0e351c6f38da71c0e391c7338e271b8e3a9c7838ee71d0e3e1c7b38f27208e3d1c7d38fc720ce4416f01dea1d24e3f9c76fffe7214e401c8939087218e439c8a39167204e461c8f391a7238e4a9c903924725ce499c9839227250e4d1c96393c7274e4c9c9b39387284e4f9ca039447290e539ca63950728ce549ca5395672b4e561caefffe72a8e589cb2396072d0e5a9cb8395e72d8e5c9cb7396672ece5d1cbc397a72fce601cbe39887308e629cc13992731ce631cc839867328e671ccb3998733ce669cd139a07354e691cd639a8734ce6c1cda39b8735ce6c9ce039c2736ce6e9cdf2dde3be43a51ce3fffe73943a41ce439bc739ce731ce239d073a4e751cec39d673b8e781cef39da73c8e789cf339ea73d8e7b9cf439f073e4e7e1cfa39f673f4e809cfe3a0673fce801d043a047420e831d053a14741ce849d0bfffe1d2ce881d0c3a1e7438e889d123a2c7434e899d143a2a745ce901d183a327468e8d9d1c3a3c7474e909d1f3a447490e961d253a4c748ce939d293a5674a0e969d2f3a5474b8e989d303a6a74c8e9b1d333a6874ece9b9d3a3a7074f0ea01d393a7e5bac77c074cfffe5bb8e9f1d3d3a827508ea19d453a887518ea39d483a947530ea69d4b3a92753cea81d513ab6754cea71d543ab2755cea91d5d3ab87558eac1d613abc757ceb01d633ac47590eb39d663ad075a4eb29d6b3ad85bc4eb57fff3ada75b8eb81d6f3ae275d4eba1d733ae475f0ebb9d763af075e4ebd1d7b3afe75f4ebf1d813b007608ec19d853b087618ec39d883b187634ec51d8e3b12762cec91d8f3b20764ceca1d953b227664ecd1d973b307674ece1d963b3c766cb7c0efa0e9a3bdced09d9ffffe768ced11da03b4c7690ed29da93b4e76b4ed51da83b6276aced61dae3b6e76d0ed79db03b6476cceda9db63b7076e8edc9dbe3b7876ecede9dc03b8476fcee09dc63b887714ee41dc73b86772477fffff3b967728ee69dcc3b9e7740ee71dd13ba47750ee99dd93bb67754eeb1ddf3bae7760eee1dda3bba7778ef01de13bce7788ef21de33bca77a0ef51de93bcc77b4ef59dec3be877bcef71df13be077c8ef99df63bee77d4efc9df83bfe77ecefd16f31dfa1d38b7a7fff3bfa7800efe1e013bfc7810f011e073c0a7818f049e0b3c107838f081e033c1a7828f0a1e0c3c1e784cf089e153c307848f0b9e193c2c7868f0e1e1b3c3a7878f0f9e203c427888f131e233c487894f1396f63c5078a4f167fff3c5478b4f159e2e3c5e78c0f189e333c6878c8f1b1e353c6e78e0f1c9e3c3c7a78e8f1f9e413c847920f1f1e453c887900f219e473c8c792cf249e4d3c947930f271e4f3ca4794cf289e503cb27958f2a1e583caa7968f2d9e5c2df23c003969e5dfffe795cf2f9e603cbc7984f311e643ccc798cf339e6b3cd279a8f361e6d3cdc79d4f379e703ce279dcf391e733ce879d8f3d9e783cf279f4f401e7f3d0479f0f3d1e7e3d027a14f419e843d107a1cf431e89fffe7a2cf451e8c3d1c7a58f499e8f3d2e7a68f4c1e9b3d3a7a70f4c9e9f3d3c7a84f501ea33d447a90f531ea53d507aa8f549ea73d5a7ab8f591eb03d5e7ad4f599eb43f487e98fd29eab3f4e7ea0fd59fa93f5a7ea8fd61fb03f5e7eb8fd89fb23d585bd4781074f2de5fffcfda1fb33f6e7ed4fdb1fb93f767ee0fdd1fc03f787ef4fdf1fc13f847efcfe19fc43f8a7f18fe39fc93f947f20fe71fcc3f967f34fe79fd33fa27f48fea9fd63fb67f50fec1fd93fb47f70feb9fe13fba5bf0fef1fdffffe7f80ff11fe53fce7f98ff21fea3fc67fa0ff59fe93fd87fbcff69fee3fe27fc0ff91ff33fe87fd4ffb1ff83ff47fe4ffb9ffe3ff67ffcffe200140008009003200540068011005200d400e8025004200b40208039007a00c402e7ac4b7d0efb0ea3fffcf5da0114026804900a2016402a806100ca01a4036807500e201f4042808900f2020404880950132023405080a5016a027405680bd0172031406480b10182034406680d501da036407480dd01c2039407e80f4f5b7fff4078810501f2042408e810d0232040408a8111024a04e4090812d025204d40988145029205340a0813d02a205940aa815902da05840b48175030205f40c4817902e206440c2819d034206540cc81a5031a06b40d481cd036206e40e081c8f5b96f71dfc1d403a97fff40de81b503aa07640ee81e1038a07440f681e503d207c40fa820103f2081410481fd042a0834110821d04520864112822d046208d411c8245049208f4126824104a2098412a825904ba0994136826904e209dfffe82783a9a09f4146828505020a2414e829105320aa414a82a5055a0a8415c82d905620ad416082bd05920b5416682d105ba0b9417482ed05c20bd417882fd05f20c041888309062a0c3418c830506420c9418e8329065a0cc41a083490669eb82e143bf03aaa0cefffe833d069a0d441a2835906aa0d841b8838d06ca0db41b4837506fa0e041c4839106ba0e141cc839d07420e541d283a9075a0ec41da83bd078a0f041dc83cd07a20f541ec83dd07920fb41f083e507d20fc41fbfffd07fa10041fc8405081a1044204841d0862109420a8429084210e421e8419088a112421a845908ba11842288441089a11a422a847d08ca11b4238847508f2120424284890932123424e84a5092212a425c8495094212b425a84bd09821313d7e5c1c78087621e07fffcb842133426a84b10992134426e84d909d213c427284f909fa13b427a850d0a2a141428085190a121444298851d0a4214a4292853d0a6a14b429c85490a8215142a685550aa215742ac85610ad215942b6857c7827fff42b85bfd0b1a15d42bc85890b0a16442d085810b3216742d685a90b4a17042dc85b10b6a16f42e285cd0bba17542e885c90bc217642f685e90bca17c42fa86010bfa182430286150bf21834308861d0c5a188430c86250c5218e43187ae4b848f050ec7fffcf6521903d8686350c7a191432a865d0c9a194432c86610cca19c433686790cfa19a433a86850d221a0434686890d2a1a8434e86a90d4a1ad435886c10d721a6435e86ad0d921b5436686c50db21b7437086e8f5f7fff3d8a86d10dda1b9437a86f10df21c0438487050e1a1c4438a871d0e421c6439a87250e521cc439c872d0e7a1d243a287410eaa1d343ac875d0ec21db43b287510ed21dc43ba87990efa1de43c087850f121e343ca879d0f421e443d287b8f6216fd1e101d93fff875a43d487c10f6a1ef43e487c50f9a1f443d687dd0fca1fc43ea87e90fb21f843fa87ed0ffa2004402880d0ff220244088815103220744108839104a20c441a8841107a20b44228829109a218442e884910aa214fffe88583aa221b4434887910fa220443a889110e222144448895111a22744548899114222b445288b5118222e445888cd117a231446488d911a223b446a88f111ba2394470890111d223d447c88fd122a2414484891d121a249448889211269ec62e163c243b316fe1e0dfffd125225244968931127224f44ae894d12a225044a2895512b225844b2896912da25c44bc897d12ea26044c28989131a26444d28999133a26544d889a1136a26e44e289bd138226b44d489c913a227644ee3c1ffff970e44f489f513c227c44ea89ed13f227944fe8a05141a28245008a11142a28645108a2d143a28a45188a35147228f45128a51148a29345208a551492297452c8a6114ca29a45368a7514e229e45428a9514fa2a445448a8d155a2a73d8e5c3078507654551fffd15322b1455a8ab9154a2b445548ac915822b345588ad9157a2b5456e8ae515c22be45788ae915ea2bb457e8b01161a2c145888b09163a2c9458a8b2d16422d2458c8b2916722cf45a08b31168a2d445abfffd16ba2d845a68b5916ca2e145b48b7116f22dd45c08b7d171a2db45d68b91172a2e645ce8ba117522ec45d28b89177a2f145dc8bb517922f345e88bc117ba2f845ec8bd517ca2fb45fc8bf117ea2ff46068c011812304460e8c05184230546127b2cb868f0c0eda5c45183230afffe8c2d188a30c46208c351892313461e8c511872315462e8c6118b231b46328c7118d232046428c7518f231f46448c8d192a32446508ca5193232a46588cb9195a32d46628cc919a2337465e8cc1199ffff2e248cd919aa33a46708cf519da33e46728cf119fa34046848d111a0a345468c8d1d1a5a34346948d311a4234e46928d351a8234f46a48d451a9a35546ae8d611ab235946b88d6d1ad235e46c08d7d1b0a35d46c48d8d1b2a36946c88d98f64170f1e161da03b4a36c1e41fffd1b3a36b46d08db51b5237146dc8dc91b7a37346e88ded1baa37046ec8de11bca37a46f88ddd1bf237d47068dfd1c0238447048e191c4238c471e8e251c5a385470e8e291c6a38e47208e451c92393fffe1d9d1ca0f1e472c8e551cc239b47348e791cba39f47328e711d0a39d47448e811d223a3474c8e9d1d2a3a847548ebd1d4a3ab47588ecd1d6a3b047628ec91db23b7476a8ee91da23bb47728ef51dc23bc47808f051df23bf47868f111e29ecc2e203c343b7a3c647908f1ffffa3c247968f251e523cc479c8f351e7a3d047a48f4d1eba3d547ac8f511ec23d147b28f751f023da47bc8f7d1f0a3dc47c88f891f2a3e647c68f9d1f423e947da8fa91f823ee47d68fb11f7a3f2fffe8fc51f9a3f747ea8fd91fe23f847e88fe51fd23fb47fa8ffd20024014804900d1ff2406480a9011206a40748169029207a4094824903920624104822904d20b24154828905d20c241a4832907520da41e483e9071210a42248469091213a4253d925c50790876a2e2bfffd2102426485090a5215242d485690b1217a42e486090c9218a433486c90e521da437486890e121f243a487890fd220a444487a910d2212440488a911d224a44a48909119225a450489a9131227a44e48a85c5bfffa45148aa914922ba45848b2914d22b245c48b6917922fa46048b4918d22ea46448c291b5232a46648ce91a5235246848d691b1237247048de91cd23aa47148e491d123ba47948ec920523d247848fc91f123da4804904920d243248749087b3cb898f0f0eddfffd23e9ecd48fe9221244a4854914922d246248e492292412492493491a925124aa498492c926924ba49b4932927524f24a04938928924fa4a34948929525324a7495692a1250a4a9495492b525624b2496692bffffa4b4496c92b8f6824b1496092d525c24b9497492dd25ea4bb497e930526124c549809311261a4be4994932126324c94996931d26624cd499e933926824d249a2934d26ca4d449aa935d26d24dc49b6937526f24d649b0938526fa4e649c09388f67171c1e461db0f6924e5fffe9391271a4eb49ce93a9276a4e849d893bd27724f249e693c127aa4f149ee93d927a24fa49f093ed27f250149f893f528024f949fe9409281a5064a0a941d282250e4a109429284a50b4a1a9445289ffff4a1e94512861ed14a24945528825174a36948128c25194a34947528e251e4a46947d29125214a48949529425274a5494c1293252d4a5294ad298a52e4a5e94c929625354a6694d129b25374a7094e929da5444a7e94e529e254a4a8a951d2a59ed32e2e3c903b5ffff4a9095252a6a5464a9c95312a8254f4aa295512a925534aba95692aaa5564ab6955d2ae25594ab095812af255f4ac2958d2b225624aca95992b3a5684ad895a52b5256b4ada95b92b7a5714ae495cd2ba2576fffe95d52bba57a4af895e12bca57e4afa96012c1257f4b0896052bda5864b0696152c4a5884b16961d2c5258d4b1896392c925914b2e963d2c825944b2a96792c9a59f4b2c96812d3259b4b3496852d125a74b4696a52d425a44b4a96a92d625ae3daa5c6478f8771fffe5c612d8a5b24b5e96d12d5a5ad4b6096cd2daa5b64b7496e52dba5bb4b7896e12dea5be4b8497052dfa5c34b8e97112e025c64b8a97252e7a5cd4b9697212e625ce4ba097512e8a5d34baa97592e925d74bb3fffd2ec171a4bb4976d2eea5dc4bbc97992f125e04bbe97852f425e74bca97912f5a5ea4bc697b52f625e94bdc97c52f925f34bde97d92f825f84bf897e92fa25fd4bfc97e530125ff4c0898012fda6014c0c981d301a6054c109825307a60a4c167b50b8e8f250ee1fffd306260e2e3e983530826114c28984930aa6134c2c986130d26174c38986d30fa61d4c4a98a930f262b4c4e98b531726264c5098a5318a6324c5898d9317a6334c6098d131ba6384c7298d531da63c4c7498f7fff971b4c8298f931fa6444c849901321a6464c969921322a6474ca89929324a6564c9899353c8278e4ca69e353c8a7924f1e9e4d3ca27964f2a9e5d3cca7984f349e6d3cf279c4f429e893cfa7a34f4e9e753d227a54f409e993d4a7a84f569948f6b971e1e4c1dd7fffa7ae4caa9eb13d6a7af4f6c9ea93d827b34f629ec93da27b54f709ee93dba7b94f769ef13dea7be4f7e9f013e127c54f889f053e1a7c64f8e9f213e4a7ca4f969f313e727d04f9a9f493e7a7d44fa29f5d3eb2658fffe9f553e9a7d94fb49f613eda7dc4fba9f793efa7e14fc49f8d3f027e64fc89fb93f2a7ed4fd29fa93f3a7ef4fd09fc53f627eb4fe09fcd3fba7f94fea9fe13f927f44ff89fe93fb27fd4ffe9fed3ff28005002a00d4022802500aa02132b9ed92e403c9c3b97fff4cb23ca540328074cb4a025405280b501ca031408280d501ea04540c28125026a05140ba8155038a06940ca81e5036a05940ea81f5042a08941328205046a091412a82e504ea0a9414282b5052a0b1416a82f1e45fffd418265b5064a0cd418a834506aa0d941ba8385072950541d283c5076a0f5420283e507ea105421a8455088a109423a8465090a129426a84b509ca125428284c50a4a13d428a85350a8a15942d285550aea16142da85950baa17d42e265d3db05cd47950776fffe5c84f6b1eda4cc2997942f286050c2a18d433a86250c8a195434286650d2a1b9435a86a50e0a1b1436a86f50e6a1c943a287550e2a1e943b287b50eea1fd440a8795106a1f143ea878510aa20943f288051085c93fff9edb4cb8a21cf6fa6605110a219445a8895114a235446288f511ca2454492894512aa241449a896512ea26544c289a5138a27544fa89e5136a289451a8a15148a281452a8a7514ca2a145528a95158a2ad456a8af5166a2c545928ae4cc87b70b9b8f280ee9fffd32fa6625160a2dd45a28b65172a2e145da8b55178a2e945ea8be517ea301460a8c65186a30946228cb518ea32546428c5519ca33146528cf519aa341468a8d251aea34d46aa8d451b4a37946b28dc51b2a36d331a8d8fffe999d471a8df51baa38547228e751c4a381472a8e651d0a3b5474a8ea51d8a3b9475a8ef51e0a3c547a28f251e6a3e547aa8f751f6a3f147b28ff51f0a3e948028fd51fca405481a9065208a409485a9075210a415486a909521499a0f7897271e5a1de0b7da666fffea4314882911521ca43d4892916522aa45148ca913522ea46148da91a5238a48148ea91e5242a47d491a9225248a495495a9275250a4994962929525aa4b9495292f5262a4d549929335260a4d949a29372e44a4e949cffff5270a4ed49ea6205278a4fd4a0293e5284a5054a1a946528ea5154a229485292a5394a6294d5294a5514a5a94f52a0a5454a9295852aea54d4aaa95652b2a5694ae295b52baa5794afa96052c4a5914b3296552c2a58d3349edd2e023c38398ffff2e6899a94b3a96e52d0a5b54b5a96952d4a5c54b8296c52dea5c94ba297652e6a5d54bc297952f6a5f54bd297c52eea5f94c1297f5302a6194c1a980530aa6214c4a9875308a6294c6298e5316a6354c8a990fffea654b91a66b5324a64d4c7a9965328a6654cba99a5330a6754cda9a0533ea6794d1a99c5342a6894d3a9a55352a6914d429a6535aa6a94d5a9b05358a6c94d8a9ae535ea6cd4da29b5536ea6d94dca9b85374a6f54dda9be5380a6f14dfa6653de05cd87988777fffe7bd133629c35382a7094e229c5538ca71d4e429c95394a7314e6a9d1539ca7414e7a9d253a8a74d4e5a9d553aea7594ec29d953b6a7754ed29de53b8a77d4f129e153caa7814f1a9e653c8a7b14f3a9e853daa7acf79ffff53d299bd4f529ee53e0a7bd4f929f353e2a7d14faa9f853eca7dd4fca9fa53faa7f14fda9ff53fca801500aa035404a8155022a085416a819503aa0d5414a8255062a0e541ea84950baa105422a85550b2a135430a85150daa194cda7bd4b9c8f2b0ee7fffd510aa1a4ce0a8755112a1e5438a87d5102a23544ca895513aa245454a8a55142a2c5456a8b95182a2f545aa8c551aaa32546ca8cd51a2a375472a8f151eaa3a5476a8f9520aa38547ea901521aa445484a9155232671548ffffd5242a4a5492a939526aa535496a9415262a5254aaa93d528aa5454b2a95952baa5a54b0a96d5312a5f54b8a98552eaa6054c8a979531aa6554cea999534aa6b54daa9a15352a6c54dea9c15372a7154e4a9cd53aaa78550099b8f7917251e661d58f5e0edc2db07ae933fffff54eca9d153f2a7954eea9ed53d2a7c54faaa1153faa815504aa0d542aa87550caa3d5442a8b5514aa255472a925526aa355462a955520aa4554b2a945530aa9154d2a99552eaa6d54f7fff55385cecf7b9eff1dc8aa7554fa6815544aa81552aaa35550aa99550aaaa554eaaad5562aa9555caab5557aab45560aad9558aab3556aaac955c2ab75572aae955eaabb557eaaf15612abe5580ab05563aac45586ab155632ac95590ab293401ef62e703cbc3bcaacbfffe5cf5568aace559eab31566aad355a4ab5d5682ad655aaab5156c2ad955b4ab7156f2adb55baab7d5702ae155c8ab89571aae555ccab9d5742ae955d4abb5575aaf155d8abb9577aaf055e8abc9579aaf5fffeabe557b172655f0abe957daafe55f8abf557baaff5604ac055802b03560aac195822b075610ac255852b0b561eac315892b10562cac3958a2b0d5622ac5d58cab135634ac6158e2b20562aac7558dab1f5646ac795912b255652ac9159426823df25cf0799077a3dc07be15931efbfffe7bf1590ab275654acb1596ab305656acb959aab325666acbd598ab365668ace159d2b375676ace559eab3c567cacfd5a02b43568cad055a12b44568aad1d5a42b495696ad295a72b4c56a1fffcf7d1f00569a7b895a91e90569ead595aa2b5356a2ad555ac2b5756bead655adab5c56baad695af2b6156c0ad8d5b3ab6256caad915b42b6c56d2ad995b6ab6a56e2adb95b7ab6b56e4adcd5baab7056e8add95bbab7856f2ade95bdab7e4d0e7bf4ba00f2c0ef9fffd5be2b8156faadfc7972b805704ae0d5c22b865712ae1d5c2ab885714ae2d5c6ab8c571eae415c9ab91571cae5d5caab945724ae595cc2b9a5738ae655ceab9b573cae7d5d02ba15744ae915d32ba75752ae947987fff5750aea95d1abab5758aeb95d92bb05766aee55d6abb15768aebd5db2bb75770aed55dd2bbe5778aeed5deabbf5782af015e1abc45784af155e42bc65792af1d5e62bcb5794af415e8abcd579caf3d5eaabd257a6af5d5ea2bdb57b29a0cf80973a1e981dfbfffabda4d0a7c115ee2bdd57b0af595ef2be057c2af7d5f22be757c4af955f1abe957ccafa15f72bec57deafad5f52bf157e6afb55fb2bf057eaafc95fdabf957f0afdd5fa2bfa57f8aff95feabff5804b005601a688580ab003fffac04580c7a45603ac095818b029606ac08581eb039608ac105816b04960aac13582cb06960bac145836b06560f2c185842b07d60eac225840b0716122c23584cb095613ac2b5852b0a96162c2e585ab0bd6142c315864b0c13421efe2e503cd03af7fff586ab0e1344ac335868b0d961bac3d5872b0f961dac3a5878b10161fac415884b115621ac465888b121623ac4c589cb125625ac4d5894b13d6282c5458a2b14962dac5558aeb171629ac5658b2b16162d2c5dfffeb181345ac6158bcb1896322c5f58cab18d6332c6b58d0b19d634ac6a58d8b1c9636ac7058dcb1c563b2c7758eab1bd63a2c7858e6b1e963cac7b58fab1fd6412c7c58fcb201640ac835908b219642ac88590eb22d644ac8c5914b23564726863e045cf87a5878f5921fffd3462c94591eb249648ac93592ab25964bac9a5936b27164cac98593cb29164eac9f5942b2896502ca3594cb29d654aca85954b2ad652acac595cb2b5657acb35962b2c16592cb6596eb2d165aacb85975fffd65dacbc59729a3965f2cbf5980b2f5660acc65984b30d663acc4598ab321666accb5992b33d6662cce59a0b3456652cd459a6b34966aacd659aeb36166d2cd959b6b37166facdd59bcb381670ace259c6b395673ace459d0b3a56752ce64d147c0cba08f530ef6b3ac3837fff59da7b05677acf159e0b3b9679acf459e4b3d567c2cf759ecb3e96762cfb5a00b3e567eacfc59feb3f9680ad025a06b415684ad075a14b4316822d065a16b421686ad0e5a1eb441688ad135a30b4483c89f065a28b45568b7fff5a36b45d68d2d195a38b47d68ead215a3cb495691ad205a48b4996942d225a5cb4a5696ad2f5a62b4c16992d345a66b4d569b2d3a5a72b4dd69c2d3c5a7ab4f96a02d435a76b4fd6a0ad445a8cb5096a3ad455a969a40f6016d71dd01c14f82ffff2e867c21346ad495a94b5316a6ad485a9eb5396a8ad535aaeb5416a92d565ab0b5556aa2d595ab6b5716b02d5d5ac6b5896ad2d5f5abcb5856b32d645ad0b5a96b2ad6b5aceb5a56b72d6c5ae0b5b56b7ffff5ae25d08f849f0b5ae4b5dd6b9a6915ae8b5d96bd2d755af6b5e16be2d795afcb6056bead8c5afeb6096c02d835b0ab6216c22d915b16b61d6c4ad8a5b1ab6396c7ad905b26b6516cb2d955b30b6496ccad975b36b6716cd2d9d5b3cb6813491f072e883cdc3bfa694fffeb67d349ada25b42b68d6d3ada45b4ab6996d6ada85b56b6a56d52daf5b58b6b96d82db25b62b6cd6da2db55b6eb6d96ddadb95b7ab6e16de2dbf5b7cb6e96e02dc15b88b7156e42dc35b8cb7096e3adc9fffe9a3d6e526965b98b72d6e6adce5b9eb7416e92dd35bacb7556ebadd85ba8b7656e8addb5bb4b77d6f02ddd5bc4b7996ee2de35bc2b7796f4ade55bc8b7a96f6ade75bd0b7ad6f8adf05bdeb7b96f62df25be6b7d16faadfd5bf2b7ed6ff26973e145cfc7a687923e1a5d156fbadf8fffe7c756fd2dfc5bfeb7d9702ae005c02b809703ae035c1cb811707ae105c26b84970a2e115c2eb85570c2e165c34b86570e2e1d5c3eb88570f2e1b5c40b8917112e255c46b8a1714ae275c4c5d1ffff9f0c5c547b79715ae2d5c58b8b97182e325c5eb8d5719ae315c68b8f171bae3f5c6cb8f571f2e405c86b8ed7212e455c82b9257222e465c8eb9297242e4d5c9cb945725ae4c5c9eb94972aae545ca0b94d72bae685cacb965734ae5a4d2a7c7cbb10f4f0f27fffd73526985cd6b9b97382e6d5eecbddd7be2f785ef6bde57bf2f7a5f02bdfd7beaf805f04be0d7c22f865f0ebe157c4af885f14be317c82f8d5f16be397c92f8f5f26be517caaf915f2cbe5d7cc2f9a5f3abe65736269bfffebe797cdae715cb0be7d7d02f9c5f42be8d7d22fa85f4abea57d32fa75f54bead7d6afac5f64beb97d9afaf5f60bed17d8afb75f6cbed57dcafba5f70beed7de2fbd5f7ebef97e02fc15f84bf1d7e32fc55f86bf217e22fca5cde9a64f9017481e9c1df7fff97463e3cb81930cae085f96bf257e62fce5fa2bf357eaafd25fa0bf4d7ea2fd95faebf597ec2fdb5fb4bf757ef2fdc5fbebf817f0afe25fc8bf957f1afe65fd0bfa97f3afe95fd6bfb17f8afed5fdebfc17f77fff5ce45d297f91f245fe6b97d7faa6225fecbfdd7fa2ff85ff6bfe57fd30005ffec00d7feaffe6002c00980530066008c01d805b0056010c031804b00d601cc03d8083012602ac04580bb0146026c06d80c301a6032c07180b301d603eb9cd34e9f222e963ba83c82e762e92c083fffa69e6048c08580f3023604cc0898143027605ac0a9817b02b6066c095819302c605cc0d981830376068c0d581d30386072c0c581db03c607ac0f981fb0406086c1058213044608ac125823b0462ec7fffd73a304a6090c12d339304c60a0c135827304f60a2c14d82a305560aec16582c305260b4c17982db05d60b8c17d830306160c8c18d833306260d0c1a9832b06760d2c1ad836b06c60dec1c1837307160e4c1cd83bb07460ecc1d573ca69a3e465d847a80798fffec1e173aae775cf4c1e973db07960f8c1f983db07f6100c1f58413084610ec221840b085610cc239844b08a6116c231846b08f6120c2458493093612ac25984a3098612ec26984db09c6132c27984eb0a26140b9e17407fff6146b9f173fb0a66152c28584fb0a4614ec29585430aa6156c2b585730b2615ec2b1858b0b3616cc2d185ab0b76170c2e585e30bb617ac2e985fb0be6180c30586130c56186c319863b0c86192c32986230cf6196c331866ae7d4d387c84ba60f510f05fffcf92a69f5cfcba05868b0ce61a0c34d86930d461aac35d86c30da61acc36d86cb0dc61bcc37d870b0e261c6c39d87330e061cac3a187530eb61d8c3b587930ef61dcc3a5878b0e461e0c3d987ab0f361e8c3e3fff9f265d049a8187bb0f961f4ba0d87f30ff61f6c3f587e31006206c4058813104620ac421883310c6212c41d885b10d621ec43988831116224c44d88c3114622ac45988bb1196234c47188db11d6244c4818923123623ec479892b1215d089a88f9417641ea81e53fffae865d0aba258932e875d14ba4189531276250ba31894b12c6256c4b5897b12e6260c4c989a31356262c4e589b31386276c4cd89d313c6282c4fd89f313d6286c5098a2b1446292c5018a33148628ec5298a5ae8b5d11fffd746ae8e629eb96d8a6314e629ac5456c331525a58c5418a9b15462acc5558ac315a62aec56d8ae315d62b2c5798afb16262c0c5858b2b16362cec5998b4b16a62d0c5cd8b6b16b62dcc5b18b7b17562e0c5c58ba317662e4ba4d3519f272ea03d583c02e96fffe9a858bc317762f2c5f18bd1f2962f6c5f58bf317f6300c6058c2b1836308c6098c3318b6312c61d8c4318a6320c6358c6318e632ec63d8c931956328c64d8cc319a632cc6658cdb19c633cc6818ceb19ffffec691352ae8f6344c694f46b1a3634cc6858d3b1a96350c6a98d5b1ac635ac6bd8db31ae6362c6d58da31b76360c6e18de31b36364c6e58dd31bd637ec6ed8e1b1c06384c7058e2b1c66388c71d8e531c86392c72d8e631ce639ec74174c26a43e565d947a907953e23fffd8e92e974d5ac7358e8b1d363a8c75d8eb31d563b2c7618ed31df63b6c7718eeb1de63c6c7858f131e563c8c7a58f031e663cec7a98f631ed63dcc7a18f831ef63e4c7c58fb31f463eac7cd8fc31fc63effffd8fd26af3e2aba558fcb1fd63fcc7fd8fdb2026400c811900b205640ec80d904b2086414c831908b206641cc835907b20b6420c8519093213642cc85590bb21a6436c86590f321c643ec875910b223644cc881912b2226452c891913ae9c4d587cb0bb38f350f2dfffd74cae9a5d40ba6d9153228645ac8c5915b22c645ec8cd918322e646cc8c991a3235646ec8e191cb23a6476c8f191eb243647cc901923323f6482c9119213248648ec929926b2496496c931927b251649cc953fffae9e5d3aba7d929325364a0b8e192ab25664aec96592db25c64b0c96992f325d64bec985931326364c0c991932b26764ccc9b1934326a64d2c9b9936b27064d6c9d9938b26f64e6c9d193ab27864f8c9dd93eb27964f4c9ed93f327f5d429aa0f9697691eaa1e67fffa6ae5d46ca017541f2a6502ca099423287650cca0d942b288651cca25945328f6516ca31948b28d652aca419493293652eca5194c32996536ca7194b329d6540ca69950b2a3653cca8995232a6654ecaa1954ffff4d60ba89955b2a5655acab99552ea46558cac595832af3ab4cacd95932b66568cad595bb2bb6572cae195d32c06582caf595f32c2657ecaf196232c6658ecb15961b2c86596cb2596532cd65a2cb3996832cf65a4cb4d96a32d665aeba993589f2e2ecc3d5c3cbae5dfffe99cd96e32d965aacb6d96c32da65bacb7997032df65c2cb8997232e565c6cba197332ec65cecba5975b2ed65decba9978b2ee65e4cbcd97832f565e8cbdd97d32f665f8cbf597c330165fccc0198132fb65fecc1135aaeac660acc1bfffb3036610cc1d984b30f6618cc49987330a6616cc4198ab316661acc4d988b314662ecc6d98c3319663ecc7998d331c6640cc8d98eb3256648cc85993b3286652cc89995b32d6658cca99973330665ecce1730a6743d285a9c75e06d9fffe9885704ae0a6662b82d99ab3346664ccdd99b33336672cced99d333c667accf99a133406682ccfd9a1b344668acd199a3b3496694cd319a7b348669acd2d9a8334e66a2cd499aab35666aecd519ac335966b4ba9d35a335b66b8baa59afaeab66bdfffd9b0336266c6cd859b2336566cccda19b7335d66dacd9d9b4b36a66d6cdbd9b8337366e2cdd59b9337466eccdb19bbb37866f2cded9bd337c66facdf99c133836702ce199c2b38466fece1d9c42e0d4c4678ecb290e640d01fffd7552ec25d88ce299c6338b6712ce399c9b38d6722ce3d9c83392672ace699ca3397672cce659cc339b6746ce799ce339f673ace819d0b3a26748ce999d4b3a76750ce959d533ab6758ceb99d7b3b06764cecd762ffff6762ced5752b3b75cb8cee19db33ba6768cee59deb3bb677ecef19df33c36784cf159e033c1678ecf199e4b3cd6788cf299e5b3ce6790cf319e8b3cf67a6cf419eab3d667a8cf659ebb3d267b8cf619eeb3e067bccf6d9f0b3e25d869ad8f98176a1eb01e6bfffb3e34d64cf7d9f233e767d0cf959f4b3ea67d6cf999f6b3ee67d8cfbd9f833f167e6cfc99fa33f767eccfe19fdb3fa67f2cff19fab40367fccffd9feb4006808d005a02b4066812d009a05340b6810d035a077fff6818d03d359b4146820d045a0b3413682ad061a0934196834d05da0db41c683ad07da0f34206842d08da1234256844d099a14b4286854d09da15b42d6858d0b9a17b4306862d0c9a19b4356870d0d9a1bb43b6872d0e9a1e343e6884bb1935b9f322ed63d703ce7fff5cc099d9a1eae5e5cc4d0fda203444688ad11da21b441688cd121a24b44a6898d139a26b450689ed12da28b45468a6d155a2b345268b0d165a2d345b68b8d15da2eb46068bcd17da31b46468c4d1a1a32b4674d72bb21763b4665d64d1a7fffb46b68d4d1b1a36b46f68dcd1c1a38b47468e6d1d5a39347768f2d1e9a3c347668f8d1f5a3f347b68fed205a4034846904d20da42b488690ed229a47b4866916d225a46b4906918d24da48b4926928d259731a6753d2a5aac76086dafffe7cc57328f594cf09ae1a4ab4976930b999a4cb49a6936d279a4e34a16944d275a5034a3693ed299a5234a56952d29da5534ab6950d2b5a5634ae695ed2c9a5834b36962d2d1a5ab4b6696ed2e1a5cb4be697a3de0f97ffff4d76bb2da5d26ba697ed301a6134c35d92d2f1a60b4c5698ed311a6334c86994d339a64b4cd69aed345a65b4d069a8d331a6b34d369a4d33da6ab4d969b8d361a6eb4db69bcd369a74b4e069c4d38da6fb4e469c2d395a73aecc4d807cccba68f5e0f03fffd7672eca69cc7cd9a75b4ec69d4d3b5a7734ef69e4d3c1a78b4f869e6d3d1a7ab4f669f4d3dda7cb4fd69f6d3f1a7f34ff6a02d401a81b5046a0ad409a83b5066a14d425a84350b6a18d439a8cb5176a2cd463fff9f375da2bb35a8db51c6a3ad469a92351e6a40d489a8fb5216a46d495a93b5266a50d4a5a96352d6a54d4bda97352b6a62d4c1a9bb5326a66d4d5a9c35366a72d4eda9f35346a7ad50da9d35456a7ed4f1aa235406a82d525aa3b5485da09af0f9a17681eb41e747ae87836a945ab3fffb5466a96d545aa7354c6a9ad541aaa35526a9ed55daa9b5586aacd555aacb55a6ab6d571ab0b55d6abcd581aafb5646ac6d589ab2b5666ad2d59dab4356a6ae0d5cdab8b5776ae4d5d5abb7fff1e721e15abc357a6ae85aa1abe357b6afed5f9abcb57d6b00d605ac1b5826b08d619ac435876b0ad625ac5358b6b1ad639ac6358f6b20d645ac935936b32d651acbb5956b36d659aceb5986b3ed689acd35a16b40d68dacf35a86b48bb4935e9f352ed83d6c3cfa6c13e70bab7fffa6da5da6d69dad2b5a96b54d6b1ad737606b5ad6c1ad5b5a66b62dd85bb1b75f6b6cdd89bb237686ecedd95bb537666edcdda5bb5b76c6edaddc1bb7b7716ee6ddd1bb937776ef2ddd5bbb3778fffe7cf135fa6db5d9ed6bd76ab5b26ef8ddedbbfb77a6efade15bc037836f02de09bc2378c6f1ade39bc8378f6f22de51bc937936f2ade5dbccb7966f30de6dbce379d6f3cde69bcfb7a16f40de8dbd237a26f4ede95bd337a86f52d6d577926c33e725db47be079bfffebb51ad9a6d95d5cdeb1adcb7b16f54deb5bd7b7ae6f74df01bde37bb6f64dec1bdcb7bf6f7adef9be237c36f82df09be2b7c66f8edf25be437ca6f98df2dbe8b7cd6f9cdf3dbe937d06fa6df5dbeab7da6fb7fffd35f37d95dacbbbdbea35b46b74df71beb37de6fbadf7dbf4b7e66fd0dfa9bf3b7ec6fdadfb9bf8b7ef6fd6dfc9bf837f46fe6dfd9bfbb7f86feadfe5bfd37fb6ff8dffdbfeb8007002e009bff38037008e021c0538077028e02dadbaef04dbc7cf4bb80f5f0f3dfffcb9635b85daee061c0335be7012e031c0ab813702ce05dc0cb81a7036e075c0f381f7044e081c0e38237048e099c10b8257052e0b1c14382b704ee0a9c16b8317060e0cdc17b834705ce0d9c1ab8377080e10d779ffff70825cc1ae138396b78e0e1c213844708ae119c25b849708ee129c27b84c7090e135c27385070a2e159c29385770a6e151c2ab85870b4e16dc2cb85d70b8e179c30386270cce18dc32386570dce1bdc36b86170e0e1c9c3a35bb5de29b70fa5176e1ef21e8177a35bdfffed701ae1b5bf70e2e1cdc3b387570eee1e5c3d387b70fce1e1c3eb87c7102e1fdc4038867104e20dc4238857110e21dc44b88d7114e239c45b893711ee245c49389b7120e269c4eb89e7138e285c4fffff5dead705ae235c67140e289ae2b8a6714ae28dc53b8a97148e2a1c55b8aa715ce2b5c5638b0715ee2c5c5938b47166e2ddc5ab8ba716ce2edc5c38be7178e2fdc6038c77194e321c65b8c9719ae331c5eb8d2719ce33dc6ab8d06b98bbdd36f9f3b2ee23de83d2ffff3e963df533cb56b4b307d3536eb56c6adae351c68b56e71a6e371c6c38d671b2e36dc6eb8df71c4e35dc6f38da71c2e391c71b8e071d4e3a1c73b8e971e8e3adc72b8ec71eae3b5c7c38f671f2e3e9c7bb8fdfffe3badae51f0f3dc6d72d370b5cd71f6d755c7e26e272009b09c7f38ff7204e405c823906720ae425c8539037210e41dc85b90e721ee435c88390c7224e445c8b39177228e461c8ab9197234e491c91b921724ae49dc9139267254d73977b26e03e9c5dbc7bf07a6fffebac1c96b5d17256e4a1aea392c7252e4bdc9739317260e4d1c993933726ae4d9c9d3938726ee4f1c9cb93b727ae4fdca1393e7288e515ca339417286e51dca7395072a2e53dca9b95272aae551cab395772b0bbe1ae9395b72b9fffdcad35d072bee579caeb96172b2e581cb2396272c6e595cb3b96672d0e5a9cb4b96c72d6e5c5cb7b97272dce5cdcb8397c72e8e5f9cbdb97d7300e5fdcc139847306e621cc339857302e61dcc4b98a7316e635aeb2eaf4d887b84b810f100e601e87fffb5cf4d8ad761ae9b98e731ee631cc83991732ae649aebb9947326e659ccbb9997330e671cceb99f7336e6a1ccf39a07342e6a5cd539ac7356e6b5cd739af7360e6c5cd939b77368e6d5cd9b9b67370e6e7fff87a26bb4d775364b5db7376e6e9cde35c8737ee6f5ce139c07382e6f9ce1b9c97388e715ce539c8738ce72dce639cd73aae739ceb39d773b2e71dccd396d7280e44dc7338b97118e17dc1938056fb0deadbbf39db73b0e771ced35dc5df89ce0fa617721ef61e8d77c974ffffebbe9af035de4d8ce785af2b5e173bce781ceeb9e573c4e78dcefb9e473cee799cf439ec73d2e7a9cf5b9ed73dce7bdcf8b9f373e8e7c9cfc39f573f6e7c1cfb39f973f4e811d03b9f77406e809d0426e4fffe5d39aecaefb6bc6d791d02aefe6bbee819d04ba0a7418e82dd07ba0d7422e851d073a127420e84dd0e3a17742ae859d0c3a1a743ce875d0cba1f7440e86dd113a217446e899d123a25744ee8a1d17ba307466e8c5d193a346bd0bbf53739f512eea3dfc3d47fff2e06d799af49ee46bd6e8d5d1b3a377474e8e1d1cba3b7478e8f5d1f3a3f7480e909d21ba417488e921d22ba47748ce92dd26ba4e7492e929d263a4f74a2e955d293a5474a0e94dd2f3a5c74bee981d30ba623ea6d788ba935e7fffed7b1d2eba6574c6e999d323a6774d8e9a1d353a6b74d2e9b5d373a7174dee9d5d383a7374e4e9d1d3bba7b74ece9f9d3c3a7974fae9e9d3e3a7f7500ea05d463a897504ea2dd453a8d751cea41d493a8f7522d7a975a26cc3dca5c1878907344a80b4ad6953a936a1bfffda87ba94752cea5dd4c3a957532ea6dd4e3a9a753aea7dd4f3aa07542ea89d523aa3754aea99d53baa87554eaadd56baa9755eeab9d5bbaac7572eae1d5e3aba757aead9d5dbac0757e9b997802f016beeeaf9af73ac27586eb05d62bac47592eb1bfffbac77590eb29d66bacb7598eb3dd673ad075a4eb45d6abad475aeeb71d6b3ad375ceeb61d6cbadb75d6eb69d71bae575c8ebc1d733ae875d2ebb1d773af175deeba9a882d274a7c7554ab60d830b35fffcfa826c775dad7e1af6baf675eaebcdd793af475eeebe1d7cbafb75f4ebf5d7e3aff75fcec01d823b027602ec0dd82bb067610ec1dd84bb107624ec4dd8a3b117632ec55d8c3b16762eec6dd8d3b1f7638ec77fff9f4f6bf2d7ed371bb1e7642ec89d903b247646ecadd933b29764aeca9d93bb30765eeca1d963b337664ecb5d98bb357668ecb9d9ebb3f767ced09d9b3b407686ed05da23b45768eed21da7bb467692ed29da5bb4d7698ed45da835fa5dfe9b94fab97771ec01e9dafe2f0376a7fffddaabb4e76a4ed51dab3b5a76aeed6ddac3b5c76b2ed75daf3b5f76c0ed85db53b6376c4edb1db6bb6b76dcedc5db83b6f76e6edc9dba3b7676eaede1dbbbb7b76f4edf1dbebb8076f2edfddbf7fff5e04ee05dc1bb82770ad7f5dc33b84770eee25dc43b977732ee69dcc3b9f7736ee71dd03b9e7746ee89dd0bb9d7748ee99dd2bba77754eea5dd43bab7758eeb5dd73baf7762eec1dd9bbb57764fd21ddc3f4c776ceed1fa4bbb76bfebc113741f542ee63e043d4af1ffffe7d49ddd35fe6c02eef1ddcbbbb7788eef5de2bbc67792ef1dde53bcb779aef39de8bbc8779eef4dde83bd677aeef49dec3bd47798ef65deabbda77b6ef89df23bdd77b8efc5df9bbe177bcefd1dfbbbf6fffe7d55782b60377c6d801df93bf577f6efe5dfc3bfe77f4eff1e003c0177faf009e023c037e9afd39fa53f517ea0fd2dfa7bf547ea4fd4dfaabf567eaefd65fac3f5a7eb6fd79fae3f5d7ec0fd7dfb0bf627ec6fd95fb43f6477fed80979027333eac5dd07c287aa5e3bfffd39baeb36bded7c9dc53b8b6be2d7cddc63b8d7eccee3ddc83b8e7ed2fdadfb3bf6c7edcfdb5fbabf767ed4fdbdfbd3f777ef2fdedfbc3f7d7ef8fe01fbf3f7f7f02fe0dfc23f827f0efe19fc2bf887f129cd3fffb6096c08bc79b02bc0777beb831b033c05780cf021fc7bc097816fe2dfc63f8d7f14fe39fc83f927f28fe45fc9bf957f2cfe65fcbbf9c7f30fe6dfcd3fa27f48fe99fd1bfa57f50fea9fd4bfa77f58feb5fd5bfae7f5ef029b03af214e6c7d60bbc8f800f565d513532e926c11fffde063c0f7820d829b06bc0e7822fec5e0f3c0d7f60fed1fd9bfb57f6cfeddfdc3fb27f72feedfdd3fbc7f7efef5fe1bfbe7f80ff05fe23fc27f8aff3dfe8bfc67f90ff41fe3bfd27fa8ff5ffffb6112ea2d82d758a6a77826ef81e0a360f782af059e103fc9782eff55fecbfd87fb4ff79feebfd67fa6ff71ff03fdb7fc4ff7dff1bfe17fc8ff99ff2bfeb7fceffa1ff63fe97fd4fff1ff6bfee7fe0ffbdffa3ff27fe2ffd5e09360c5e469bb8fad17761dd21e91374ffff5db0d83971d3c227fe6f07de10c0007848f0a1ffb3ffe7fff000e0013ffd800300120034007800b0022004c00d8021002e005400e80190046007c013802b004a00bc014802d006200cc01a8039006e010b6104e6abc1bfffbc23784af09971cbc2a803cf09e00fc01d8047008a0104029805700b2017c02a805d00c2016c032806b00c6019c03b806900da01bc039807500e2020403c807b011601f403f808f010a021c04180890122024bc296c28bb693761f102e523ce83abffff5d6a3c4533bb6127856f0b1e183c2d785cf0c60233c2f8099012a02b404d8097013a027c05780b3016a028405c80b1016e02ec05e80c50186031c06080c9019a02fc06780d101a6035c73180db01aa399c0654e76d857fffaed91e26f0c9e1a3c33786cf0f5e1d4070786b01b2037406f80e701c6039407480eb01da03c407980ef01ee03d407c80fb020e0424086810f022604440858115023a045c735811b1d7a39b47378e6502323afc08f786ed84d783a67a3e7c5d4c7b30784fffe38ec7610eed1dd83bbc7770f141e303c6478a8f1a1e763cd879c0f3e1e783cf479f8f611ec43d1c7b18f641eca3da87b38f691eda3da07b60f821f063e187c20f891f103e1c7c50f8f1f163e387c60f8d1f21fffc7c88f6e1e803c747780ec31d2c39a471e0e0f1bc436d46c40d5b1a5c340466a0ca718f431346100bf3178c2e645b60b3f16242b9455c0a8b14bc28c450209d7135425f44a8092311ec232444e086f1084205604847628130f0e1b0c2f1c4e727d70bbc0f920f62ba51b0d3c39fffed891e1dbc3c812cf0fe048c0928129024e04d4095812f027a04cc09c8137027604fc0a08145028e050c0a58149029a053c0aa815302c205940b1816b02a2059c7608ec91d863b1c78e8f171e33fffb6266c4ef0f9e202e917884f13605a40b8816d02de05d40bb8173030205e40bd817d0312060c0bf818b030e06140c78191032606340cb8199033606540cf819d034606840d281a71e3e3dcc7908f231d9639a40d48f750355e2836255e4c9cf0fac977a1f2a1eb3fffaf227898d8a1e25c0d67883035de21c0dd81bf037a07040e181c9038e07140e681cf039607440e981df03aa079c0ed81e103ca075c0ec81eb03c607b40ee81e903de07d47388f251ee23ddc7bc8f1b1f9a3df7fff5e48d8a5e273c4f78a50405e2bc0f981f103f207ec0ff81fd0402081c10a8217043208140fb821b04420874104821f044608ac1138229045e08b411882331f9e08dc11a82251ef63f2c7e88f811e4e3b34739823b1fa60913c546c54bc953781f5d2efa3e4c3d77fff3eb6bad9794af286be8ef95b0bbbe677cf0471df4411f77d2efaa091c121823d0492092c120824f049a094412b825304aa096412f825d04c6096c139827104de098413c827504ee0a2413e827b04fe0a0c140fffe7d79793aedc5d78d8ade29b62d78aaf145e2e3c5682850515e2c4143828d051e0a4c14a829105360a5c14f829d05320a8c15282a1054e0aac15782a9055a0ac415982b5056e0ae415e82bb05920b3c16582d105ae3f6416678b6d8b9795273a3ec05dec7d287bc5d6ebae7fffb62c78b4f179e323c596c60d8ca0b4bc5f82d905bde2ec16d82e105aa0b7417182e505d20b9c17582ed05de0bd417982f105f20bdc17d82fd06020bfc1828303060e0c24186831106160c3c1898314bcadb17af086c67fffdb1bbc6278c2f199e303c6378cf062e0ca41968323064a0c9c197832b06720ccc198833706760cf419a833f068e0d0c1a0834506920d2c1a6834f06a20d4c1aa835706b60d841ac836506be0d8c7bf835cf195b18aeb84d947b98b820f1b0e64d8d7fffb63878d27d8e0d9c1b4836af1e20dbc1b6837106fe0e0c1c0838706fa0e141c58389071a0e441c7839507260e5c1d1839907360e741cf83a1074a0e9c1d483af204e40947ed902b205240b4818908520fffffb6393e74d945e35c1d683aaf1a20ec41d983b5076e0ee41dd83c3077e0ef41e083c507c20f2c1ec83c707ba0f5c1e483df07b60f8c1f283e907ce0fcc1f5908707de0fd4817908b20663f5c7c18f291d9e39d41fb908307f1e3d363b5e589cf8faf978e1f541f07fffaeba83ec7c49b2b365383f0f1b5e3741fd78f2f1ee0ffc200840507fa101c2048403081a102c20a84110826105c207841f0832106c211841d084a10842198435206a42048469089211e436484890dd21c2437ffff78faf1f0f872edb6ca4d96610c3c7f8436f20210ec21f8439088610f42208445089a111c228844f08a6112422a844b08b6117422b845f08c2119c231846521b611a489a90e3212a40dc7ea8f871e5a3b4c73c846b21ca1163c7e6ca8bcb539e9f612f283eac3e126edfffed8d1b2abc837902f209e42b65a790908dde43c236847908e611c423b847508fa122c23d848f08fe124424684950932124c24e849b092e127c25084a3094e12a425584ad096612c425284af097e12dc25cfffed95d375365c6cb0f225e45bc867918f22212ebc8d84b50982130c25e84c5098e133426484cf09a2132c26a84d309ae139427384e909b213b427584ef09ea13c427c84fb09fa141427984ff09ee141c280850b0a06439c284794ed9757a4a73f3ef05e447d307bdfffed9793a03c8e79150a1a144428785130a2e145428c851b0a3a147c29085250a4614a4293852b0a6214b429785330a8214fc2a185450a8e15242a6854b2076153c7ee90e921d644e489b913b228644cc89f913c9d07fffb65b7924f296154c2a885590aaa155c2ad855d0ac215a42af85630aca159c2b585710ada15bc2bb85730aea15e42bd85810afe16242be85870b1a160c8a2918d228e43b484990391fbe3e147958ed11cee16148c7858af23db2faf2f4e887d94bbe0f940f5a7cfdb0b7fff1ed67d01b0cbc447920f1bde49bc7178d8f251e533c917950f2b5e563ca9795cf2ade553cb0795ef2cde58bcb47964f2d5e5b3cb8796ef2e9e5cbcbb797af2f1e5fbcc17980f2f9e613cc4798cf314fbb8f97fffed98cfb1366079a4f321e653cd379aaf30de6a3cd7798ef269e383c457830efadddf3b9176c8ecddd853add7560ea0dd2b3a2973f8e73dcd139757290e46dc7738c17128e19dc1d380d6fc0decdbc342cd8fe10b3de6cb6615e129bacfa097571ede1e1bfffa59c4bea99392cca6ce4d969aa5366a6aa4d909bc5367a6ef4de49b41379a6f44dec9c7d38f271d4e389c6d38d27194e309c5d38b27154e289c4d38927114e209c3d387270d4e189c2d38527094e109c1d38327424e8ffffd37ca6d54d5699f932826244bee97292cea5704a869459274a4bc491e918921aa40847b68eb91c0a354464e8be9166a2a044e6891910ca1ec437e86490b2a13842168379058a08440ae80a8ffe9fd0859923221683cd66ccabc293909f422eac3dc03c3a7493efbfffdb1d363c4e867de93a2b63e6c7af1a9e4abc9679370b3a168bc9985a70b4a16a42d585b10b5a16cc2da85b90b5e16f42dd85c50b6e16fc2e085c70b9a17242e985c30b96790c2e78e7b3c6e1744f1afffe9d21b321f193dced98933e361b79b0d9a1e6d3cdc79ba9b5a17542eb85dcf37a176c2ef85e10bb2178c2f285f30bee17ec2f385f50c0617e42fe85ff0c0e181430086090c1e182c30b8f890c1a7ba4f499e393d1e465430a79b6d9fd798a74c3ef65e3c7d407c05d7bfffcf75b5f04da8d8fde6fb64279c10c31e70c30879c50c42184c30d861d0c3e188c312862d0c5218ac3198631232e189c8a0862f233246748c9919b23d247bc8d191eb3c7a479cf4b9eeb23e27a44f4e9e99fffd797272579c87ba1b3f3ce36d04d7d5e72c31d8638f39a18d431b86410c7a18fc32686510c9e194c32a86590cae196c76a865d1d023e2c81e8f2f23da3f8c8fb91a1229243c484b9e3f3dda7d0cf779e953c767bdc8fa8660f39db1b2f304e8c7d98bc98fac0f7e9bd7fffb5c76cceda0537b8f434df0da15e64bc9779990cc5e74432f8664f3ba199c334866f0ce219d4335866d0cf219f434286730cee19ec33f86830d021a1c35686b70d4e7bc43559f453e8e7d24fa59f513f393a5274b6d01fffc78b368479d2d871e7836877a090d51e7fa6d186b10d661ad3d0286bb0d721af435786bf0d861b1436086c90d8e1b3436586d70da61b4473e86cf0daa3e3cfd18e973e9a7e84fa99ef93d3e7914fcf929d0db5e80b6835dba9bf4f8a172b1e841d67fff9f645e649d39b443c98793ed9ae1b63c9d86def2721b7437186e50dc21ba437686e70dd61bc437986f50e021bbc38187090e0a1c2c38887070e1a1c543878e851f267eacffb8edb3de67e94fd39ffd400a8147fff3ecebccd3a8368b7a0af419b44bd0387170d11e84c38d87130e321c7438f87210e4a1c8c39687270e5e1cac39487330e6e1cec39887351f2a1d0439e8e871dc21d0cffca0531dae7fecfd49f4f3dea7a6cf209fff23e61ce3d076d0cbd293b19f7c2f243eb83e2ffff4e9ada31b45368d78e4f401e843d0a7a16f431e873d0d7a20f43de8a3d117a24f455e8c3d137a38f481e8b3d177a32f469e963d217a5cf4b5e98bd2f7a68f4c1e99bd327a72f4e9e9abd377a70f4d9e9e3d3dfffe9d3de9f368e6d20da3de9fbd407a76f509ea0bd437a36f3ade66bca078e6f119e0cbbec777eee49db2bb387616eb79d58ba8474aee8a9cfeb9d07346e5d9ca4b91c71dee309c4ab8687076e039bf0b7b46f0f40024aa43a27a88da457a5a7613ef25e407d387be2f07fffd3a936946c82da49ea33d4a7a8f0e7e1d1bd45874d0e921d2c3a7875b0eba3e943b087650ec61dac3af87670ede428c8778769213a1db484c91ff21f649548fc925123fa49349259249248e491492192409d83fff97556cccf52db5636407a9af539eb043b987710eea1ddc3bc877d0ef61dfc3c187850f021e1c3c48e7f0f1a1e443c78ed921363e3494d90f5253e4284900919f229a43cc84f903f1fca3e447988edd1d06801c92b878af521b55af344ea27da4bbf0f990f60bc2ffffb6205e1af565b49bd5a6d2cf47e1e5bd5d87930f2a1e643cf879b0f3a1e943da87b7234e1ea48a591fb0f42494c952924f25564a8495192a724b24ab49a793ad3f5a817d02ba0ab41668155057a0ad41717a6b6adfffef57175f36697ab6da621ee3d5e87bb0f7de8f43de87c10f8e1f143e187cb1d12411c3e68edf0fa63ce47cb90a521fa455490293511fda4ac49319209235e82d5058a05940127ebcfaa9efb3d42791d05b93ab0fa9eb136955e189c8cfa297581ee61e29760ffff5e6ada5deafbd637ac2f5961f3bd6487d70f921f6c3e887d90fbe1f743f087e50fc61fb43f587e70fd21fbc3fa88170fee3b8c3f8914f21ee43e487f915140b6817505da003420a841d088a1094216857ffff5e6edabdeb3aebf7accf5a1eb5434587f30ff1ea4c40a880f0ff6207c4088813104a206c40e882d1032209c410882310d23e7c7488831215a3bac4159161421e441d08ca0bf40ca802cfd89f573dfa7a8cf24a161256a230bd696e10bd313b21f842f363ea43e4ffff6e0b1065b3537067ad70ff9eb63d6d8829106deb8441a882f107220ec436886b1e9621c44218f45118a21bc43a8f3d1e764abc79b8f351e66496c959930b26124c1c982930326024bfc97e92fb25f24bdc97afffed9b1b5736b079def5b9eb7c43b7ae710e621e441f887d10f62204463888311a2221c46488d3119e3cfc7458ee51f32429c8809157275e4d4c8ac92b924be481c8d5915b221a42d48218fe91f4e3d347788e9942264c3c4657ae2dc1d7a827653f005e547d787c35e21fffd390369979d8f3b5e75369c79e5100620f44208847108a21fc44488d511b64694986931326ae4d749ad935526b24d7c9b0936527624ed49d993a92806858d031a0614372859505ea10d42de885d10aa115fffd79ca7247ae4d911b58bd7488851199ebac46b88d8f4763b9c46e88df11c224747a08e8d20923fbc8548ef31f36440c8ae920b23624edc9b19317257e49950dda167422e8315035a0113f6e7d74f819ea93c9e88649dd8976f5d9b4eaf4e4ecc7df8bcb0fad0f89fffc7ceb6432f00dacdebbbd4c7af0f5f1ec343ff7af7109debd4424884af61e2134429885110aa222c44688e312424114820904d209e412c82ca16b20a6416d0b6a17142e687150e0a1694436887510fa2234427fff8f962efed919ec436b27a9ef62dec4bd797b1911c9ec53cf488e7123e225447488ed1d1e3d0c478892714563e748828ee9215641444e8915324062495114a1bd42ea846d060a067401a7eccfac9eff3d4a792d11394051251ec6b6b45ea49da0fc097981f621f1bfffb66d7b1cf651ec8c34d86990d2e1a5434986910d1e1a3442b889310ba23bc47588f511ee23f447988ff126223e4495892f124624cc496893d126a24dc49c893b128224fc4a28947128625ec4bc897f12fa28c7fff6e12f63dec9c4a48982f656254c4c08985131a28b44ea8987129e23ec44b8859100e1e9c3a986f90d3e19142f585910a6e13742418429079e0dd418d82c104ce08340d9815901fe02940257ff0ff2dfcf3f71a22127722a13d906cdebd3d3b39f822f323ec03e397823ed6d9b9b38b6b5fffe9d61b5b3d227b2510b5ebec44787a311322243d9789031202241451990b3241a2624517921b241e4844909921524c2847c90ea1c7450289fd116a27b44f2870d13aa27344e289bd1362f35fffdb4db6b73dd4dae1ecb361e7b30f665ece44c788a09b4e252c4a6899313a6262c7498f4713223bb482a8fa1221242bc8af921713ae8c849358a37445e86fd0bca121418e81b50099fb93ebe7c14f559e514512501c51a7b34dc2d79b275a3ed05e187cf87b4fffef66decfb6b9899713b2276c5438a8915264c645458adf151a27749b4936d26ce4f049de93c327964efca06940b281e5174a2f946328d685ed0e49413439e873516ca1d544fa8a0d13ba2cf459a8b2d164a2c7fffdb6c3d9e8994f68a277c51e899d14822a3c74e8a391f563bdc4f2899b1ea24b0c7f9916720be42e4889925d236a4ddc9349221282a4f1d191931d450a88950e8a177423a830d034a00f3f6a7d6cf809ea73c9a8b4ca308a96f685b862f544ec47dfcbce0fb30f94da697877fff4e4ef495e933d277a4912a2257ca04895513324af49b8937327a24f34a329419282e519ca08942528de506ca38946928da51d516ba1d344568b5516da1cb464a8f8d16ea2d1464e8ca5195a32d47a93b6370efffebb79edabdb67b67133e2783db48ea113ce3ebc77d8f551fce42f495b906322da458c912910f262246a49b5926728e6507c9e2a32f45be8a1d119a1d942fe8495065a071402e7ef4fb19f093d5e79551ec94b915c1edcb6dc5e1e9ca0fa1975a1ee21e23fffaf117b6ef6edb24b6747b70f6f1edd44008957121a256488b890724da26848b49277134a49c493792c724fe51fc960941d28f24aeca3d94bb297e52dca6694bd29865754a6094c529965734ae595c92b8e5717fff7afebc55b23bdbd6ceef6fdef03dc089e312b6268c4f589ad134e28eca3b94d12b9e5744aec95d32c3e576cab5951129a6520ca1093cf26ea4c6c9629273243246cc8b2910b2162415c7f88fa31e923bbc74aa3312da627a3de16d76bd613b49f832f3a3ec83e5ffff6db310c17ab36737b851159ee4c4fe89ed147dedf452291cb13ee471c52191c3238246fc8de91bb237246dca1494c9284e52048d69485298e533ca9495272a4a5354a90951f2a3a546ca8c95172a2a544cb96fffef691ef12ee17b3ad9c1b5ec4f88a4713522a5457189f31492536c57296792fc65e24b9796d52cf65884aeb956d2a46535ca3e942327924dbc98a92c924f2487c8e2916b222242dc82e8feb1f523d3c77a8e9b47ae625c5737bcadb697aba76a3f0a5e787da07ccfffed9d5ed03da37b4c7af5ed4bda789ef135627e444e89fb2012292c802900320023ffc7fe8ffb1ff23fdc7fa94d929ba54bca9995372b1254acac295832b0255fcabe957b2af255dcaba95732ae255bcbc397e0db75ee0bec4fffef6a0f613dc47bcd13fe29344d88a4f140a2bb4c78989530765f9cbc697332db259fcb1295dd2b1a54b4a6f948928564f549bd9321259649d491591d122ee44748619069201e3ed47ad8f011d4e8ce4c778a5afa51b612edf4df47c4cb950f410eb1fffdb3917883dd8f551ea9bc9e7aa2f48dee3bd7e7aa4f6a9ed5bd807b8af70dee53dc87b8cf72dee6bdce7bcef731ef1bde47bdaf7b1ef73de87bd2f7a9ef5bdef7c20f7c9f06be0f7c22f839f1ebe127c76f850bcbffff7d86f8f0f76b6df7c2ef7c1ee9bda57b02f559e94bcf17996f289e3abc487836efb9de0bb9476ceece9d86bae07566ea19d2cba2c73fee749cd2b9787296e479c78b8c4712ee1a9c1eb8106fc6ded9bc4d19995311671f20370a5e789d4cfb517811f301ebd79c7fff7bead9d9ee7bdf889aedb6e561ca17953914a2294cac795e331325784aef989b31426274c4f98a3314a629cc5598a931628a34c57a2e145c68cf519ba33546768e2d1c4a387470a8e0d1c0a37f46fa8deffff5e74d921ee8498f6cf0f8fa295c52a7d8326f229648b8942d290e53849e9958b2bca5b5cb11953b2e6259f4bc598ad2fca60fd1ef98b3467e8b95145a23143ae85f5091a0c940de8054fdd9f613e0e7ab4f29a38d31e62cebe9e6dbcbd453b59f872f423ee03e47fff4e451536280af127d8515ddf63c5488aeb24f5f64c57892cd15d24f8c9f092cf27ba4f6c9ec93d72a7a5644af395eb2d3a57b4af796972d2a5a4cb48968f2d1a5a2cb4496872d0a5a0cb40983d31ea6694cd179e6bceffffa6fb7c75140df09cc5b8a9916822cf457b8bef172a63dcc5d98412fd25e3cb9a96db2d32589caf995952a7e5394a45943127ca4df499192d724fa488c8e4916f222a42ec83090071f5a3d4c77c8e9f471e669c5cf7d8adb8178a27263e8c5d747ba078b6dc3fffdf1fbdf37becf905f21c59f89f516864a1452e8b4525be538c9f394ef25a24f7ca7494e72d36565cb4f9593300e54d4c0195e92ffe5ff4bfd97f92fee5fd4bf997f12fde5fb4bf59843340666accff99fdfffdee8bec66d74fa55efa3e1599a915e62d1c5cb8b93335a3284c7c98b5308a6014bc897372dba5a8cb1495f52b365504a76948d28664fac9bf932525b24a0c91491cf22ea446c8609067201a3ecc7ac8eff1d4a8f6cd008becf909b712f534eda7e2cbd10fb90fa1fffdf4cbe978b9916922fd45f895992d4a57c4bcb8b4f17365e64bcf979d2f365e4cbca97a32f6e5e94bd097b12f4e5eb4bd597a945ce8e451a0a39347c291151f3a3dd47ca90f521da439486e90d5219a431485df0b7fff7d91189a4c9c5518b4b17462fcc57a9381286a5674a4794eb3172550cc0695f72dc258b4b509a0530925ebcc7e99b12e768fad1caa34545d68a4511ba1dd430684a5067a07540367f04fb39f0d3d6679652209a0b194df4b370d5e809d50fb617851f341eccfb77fff7be2db8deeabdfb7bf4f7e6297c4d98a0b137228045348a0914c22a8454f92d3153a4b7496a93ed287250dca1fa39f28828e6d1cca39747d28fb51f9a44347e28fd521fa44749269245247a44d49169227fff3ededaf1f4d3e187c90fb29eea44b18a0f1212298c5a889bd154e2bec5ce96e917ee58d4ba18c47317e6144c8299b9340e91251f7a39d46868ba5147a23543b68605093a0cd40e68064fdf9f653e167ac4f2ba48d36ca328bdfc6dc8bd713b71f862f503efc3e79e686c3e993ffffa6517beed875b10bdac7bff1419ed7444d88a3121624544888a11265a4ca4999932f26564cc499c933747f28fdd227a4974896926524fa4f948a29275279a4f149de93b5275a4e949ce9395271fffe9d5d394b6e56d3cf7f5f4c1e657c371149f2245528b56d44a31245d099012dca2be4b18973f194a6024c269a0f336a926d22ca3ff474a8d2d178a297447a878d0c4a12f41aa81ed0109fc73eda7c4cf5c9e5f49f6684c5fd7d96dc417aaa7713f105e7c7db07cdfffedc3de67b6e679eaf749e7c3cf77aa0f76deff3dd87bb2f865f113e497c8af805f23be4a7c98f939f283e467c9ef935f3cbe787ceef9d9f3abe747ce6f9c9f38be707cdef9b9f36be6c7cd6f9a9f34be687ccffffdb74becc7d36da7df25be1f7c04f759ed6bd837aaef4a9e7b3cd07946f1d9e24bc1c77deef09dcabb687676ec39d70bab4750ee969d16ba0073a6e699cbcb94c723ee3c9c62b89870d6e0f9c08b7e46f6ede2a93d4db58bf8f9e9b892f5e4ee07e28bd18fb50fa3fffdb89c5a68ba5195232b45fe96a72dc65b7cb738cab2dda5bacb7b96ef2de65bc4b7a96fd2e065c04b7fa4a32df65be524aa4a14952929d252a50149ee941527ea5a94a0696952d1a5a14b3e96752cda5994b2ffffc5556dcf189e50ec5d58bff27062d5457f94912c56567caa296ab317a57e4c0597b52e0a5ce4c7d99af308e6825283a4af48a68fed1d0a34745da8a4d11ca1df430a84ad068a077403a7f0cfb49f0f3d6a796d2d59b6d1965f6737115eb29dd0fc717a51f741f4ffffbdb17c347e31f01bdda7baef811f0e3e1e7c00f88df0ebe2c7c56f895f133e287c4ef8a5f16be247ca4f945f10be207cfaf94df2a3f2a7cf6f955f4ebe9c7d9afb41f91bf227e42fc81f8fbf1e7e3afc71f8dffff3ee2fb3df50be7c7caef8a9f033ddd7b64f611eac3d2b79f2f345e523c777894f075df83bc3772ceda5d9e3b0f75c4ead5d443a5b745ce805cea39a772f4e535c9038f3718ce265c36383f7024df95bdc378ba5ad36ce3143f246dd0bd693b79f892f403edc3e72e674cfad92ffffb6457c5f16b630045388a65294251145af949b293250f4a4a94932f6653ccbdc98c1339e6734ce599c9338e6714c0099c1337e66f4cdd9ac7336e6b0ccd99abf357a6aecd5c9ab7356a6accd584ee6bcf9b78b6bf7d4116a7fffcdb48ba91602312cd0d99d1195e6434c619859302a5eecba597072d5258f4afd95a12a8e53d4a4f944927de4e1499d92e1250e48b48e99179223e431483590111f6e3d747818ea949666b3c6017c62d929732267b3d245aa476006d75eb6bb8df4fc3d6ffff116e22d445988b1115e22ec45588a9114e243c4b3895d113e285c4b0896512d628545548aaf15622ab45ae8b59156e2ebc57e8c5f18ba2e9c62c8c5718aa314c6828d031a0233fc67e8cfbfffd79ebe7e5dc9197631846038bad16c62c145598a6b142626dc4b689131172217c40287ab0ea21bdc34e86430bd2163c29a84db0902109c1e6837306320afc132820b0362055c07e80a30091ffbbfca7f3afdc296bcdb98d08fca1b772f5d4ee47e34bd20fbb0fa5fffdb50272a6d869dd9f68b6be7c66f81625a450f7c61143225bc9c38a1d14da286c9c6938927264e2c9c8a50d272a91552b0a4ff4aba956d2aca5574aaa954d2a8a54f4a9a952d2a4a5474a8a950d2a0a53f4a7bfffa7554e5cdba9b513e567d45160df3fc4da7da916c232c35118c6717665ef4c298c052c6e5d14c839b6f4b666855284a4b148ae8ff51d1a34945de8a5511da1e1430e84b5069a079403e7f14fb59f113d6e79752b29ac91a19f92b7145ebe9dd4fc797a61f781f51b62ffff5dc0f96df523e2e8b692c6658bcb2396392c7658fcb2096432c8a5924b2a96532ca2593cb26964b4c36942d2d3a4ad495696d52d8a60d4c169825303a6054c0698052ffa5fd4bf697e52fba5f54be697c2f616e2cf977fffcaa48c08fb4e53c4ad17e4d2bfa595cce198132d5e631cba0984f2f7e5c24c819ac536e297152b3a511496e9175201a3a9469e8bd514da24143ce8635099a0d940fe8094fe59f713e2e7af4f31a6113422341bea76d82bb9937f1f172e5c3d143ae2ee5fffed8893813e087b0b14ddb6345818ab515722afc55d8b0b288e2c24a7c8b0d2b525694ad3a56b2b5a96e5307a6174c2a984d335a6194cce9995331a6614cbe997532da6594cae9955329a6514c9e9935325fffedc6978ba7007d0114e5f6ab6a18b0f1582316c65a8d0f13765c2c5b3985736f2302cba49a19359a98752dba5694a1e92d522da401474e8d35179a299447e87950c5a13141ae81f50119fc93ede7c54f5d9e614ce2642c5dc7e4edb017b127773f205e9c7de87d58c0dfffe32dc6898d0b2e8e3444b56973d2e9a5d3cba897552eae5d6cba997652ec65d64baf975d4cd2970d2dda5bf4abe9c8d336a71f4e3a9c6d38ca7174e2a9c4d388a70f4e1a9c2d384a7074e0a9c0d380a6ff1826331ffff8abd29fa31b4aa796032cba2c4cb58976b33aa603cc2598c931fe6834be29711358299bd30fa5c14ae2945d25ea46348128ebd1aaa2fb4542891d0f6a1934272837d042a02b3fa27ddcf8e9ec33cd29c9cdba8d1afb59b75af134e587d10bad8f720f13fffd775b6c47cb2db21f2d3e607cb8f97a299c6078c151822305ca4b8c1b2aa65555312954d294699dd395a6754ce6958d33ca7214ef29cb53baa7734ee29dbd3b6a76b4ed29d9d3b2a7634ec29d7d3aea75b4eb1b8bbe58fffebb89f4136797d471621f94c5b28c631972617bcfa9a21176a644cdbd8c234e526b5533da6214b8e95b5289a4b948be90151d5a35145ee8a75121a1e9431e84d506da081404e7f34fb99f193d7e79953bb98c51a39f6936ec5e309cacfa397591eea1e33fffb71b7b60dc75f314b5b976131a66044c0c9acb319a675cd689ad733b26b4cd6da5cb35ba9b55369a6d14d9e9b352dea6c94d8e9b15361a6c14d7e9af535da6b94d6e9ad5359a6b14d5e9ab5355a6a94d4e9a97fff6c9adbb5f544a7d96b52f865804bb47db32cb65c3cce9981d30b66344c879a1d4ef69cbcd71a67d4c4697252b7a51549769185203a3ad46a68be514fa24543d6864509ba0dd410680a4fe79f753e367b04f33a6d7370a3303f2b6e2abd953bc1f912f543ef83ec7fff3f26dbbdb65be617cbe9de5f32c58b8a791636288458a8a752b5e555cad895ff4cfe9b65398a77d4efea0dd3c0a6cb4f12a0bd416a82b5052a09d412a8235042a07d40ea81b5032a05d40aa8135022a03d406fffedbc1f6d36c93ddefa06306468b7d4b163231bc66198549b62676c5dd990936fa9e0d392a6e34d1298bd2eaa57b4a42931d236a41347728d7d182a2ab44a287dd0cea14341d2823d01a9fdb3f027c9cf669e735062685c5b57e5cdc717b0277e3f2a5eb07e187d66de5fffdb7abea67d54fa15f55c53d8b25176e2efc5e18bb14e7a5964b3096652cc69ccd3c2a83d4f0ea0e5475a8e95066a39541aa8e151bea37546da8d951aea355469a8d1519ea335465a8c9518ea315461a8c0dc65f54ffff6d8efa122c8c60e8d28fcc22dcc63a8cbd30c1e7e4d1199155076677d3c5a73b4dc29a1d316a5d34af2947d262a46b48228edd1aea3034552893d0faa19b4282839d046a0333fb27dfcf929ecb3ce2a3b4dc08bc0fb61b7b2f194e5a7d20baf0f760f1bfffdb66277c7c16db362cac58e8ac5164e581cb0496bb163e607cc3b954b30e6605cc37986d30d661a4c33986530c665bccb6985d32d2659ccb2996332c2657ccae995b32b2655ccaa995332a2653cca6994b3293fffb71e4e5ed9e9f5646328c1f36fe2dc4d708d15345a677465f991f319661c4c0d97c12ece5c34b5996672c1a56ccaac94ff294a512c9f89397267a4b8c944922f23aa45ec89090c720da404c7dc8f5f1e0a3aad41f99791789f96b6f45ec89decfc917a91f801f5d78b7fff6d4ada8df43be838b6d16422b245ba96bd16f62ddd420a8492d7e582cb60a89b5132a25d44aa8935122a23d446a88b5112a21d442a8835102a1fd43ea87b50f2a1dd43aa87350e2a1bd436a86b50d2a19ffff6e30bc69b653eaf8acafb5e2cb45b78c69343e3324cb589c551c664454229b834f229cdd36ea6834c52973d2baa51b4982919d206a3b346b28bfd152a24b43e2865d09ea0e3411280bcfea9f7b3e427b1cf36a89f35b23463f2c6d4cbd8d3bd1f942f563f083ecb6f87d5bfffe61d3e669879322e6464c95991b32426474c91a78d4fde649d3f599254fce9f953f1a7e14fbe9f753eda7d94fae9f553e9a7d14f9e9f353e5a7c94f8e9f153e1a7c14f7e9ef53dda7b94f6e9ed53d9fffedbcdf323ede976f2e2a633cbe4987d35be64a4d1299e132e2a3bd450a84730469e4d39ca6df4d0a98ad2e8a5774a3a930d234a40f476a8d6d180a2a7449a87cd0cca13f41ca822d0189fd73efa7c8cf649e6f4fda6e1c6907e5edc857b3a77d3f2e5eb87e287da7c18f8e1f057fff7c64f81df1a3e377d12fa19f58be8a7d10fa2df593eb37e14fac1f573ee07db6fb75f823f037e04fc05f803eff7dfcfbf5f7e3efb7df4fbe5f7c3ef77decfbd5f7a3ef37de4fbc5f783eef7ddcfcc7fffbedf7d6afa31f31be367c12f771ed7bd827aaaf4a1e7dbcce7942f1d1e23bc1a77daef01dc9bb667672ec31d6fbab2750ae961d15b9fe73a2e691cbbb94a723ae3c1c61b89670d2e0f1c07b7e26f6ade229e54dbb8cd2fc15b91af3f4eac7db4bc20f9b0f65fffd3c037227db8fc1a288c5638b7d15a62de4b8d8bbd2e329e5d451a8e751e25f2d47aa8f354b2a3ed52aaa5354a2a93d526aa4b5492a91d522aa435482a8fd51eaa3b5472a8dd51aaa335462a8bd516aa2b5453fffb6f97dc29bf22b345e37e1118d62e046629a27371265cc4dfa8f9514ea12d3f9a7994e7e9b95345a6314bae95f5291a4c948de90551dda361460e8ab5129a1f9433e8515075a091406e7f74fc19f293d9e79d552b9aed1a3df99b7245ed49e04fcc17af1f8c1f77fff87b67dc514fa2b5456b8a77159e2cbc5bf8c25185e30b46108c2918e231dc6138c791a5a333c6918c731afe35f46bd8d791aee35d46b98d711ade35b46b58d691ace35946b18d611abe35746ad8d591aae35507dcfffefb9234946658c7b18562f245c18b2915a22a0c51489c112ea246c4608867101a1ecc3ac86ff0d4a192c2f885970a7a138c244842f07aa0dec19082c704da084c0dc815f020a02ac0287ff6ff39fd0bf74aa5b37163613f0b6e3ebd093ac9f702f0e3e783daffff5e86dc95f83c5988bcf179a2f6cbba97732e2e635c5e5992d35266a44d479a8d35166a24d439a8535066a04d3f9a7d34f669e4d3b9a7534e669c4d379a6d34d669a4d339a6534c66984d2f9a5d34b66964d2b5ecdfffdb7bbeb78c7d19a230ccdc68bd135ca2b0cd1599e532ee64d4c6d9881304e5f34bbc971f2d8a59acb0895b72aba540ca54944f27ea4e6c9a092e7251a48cc8ec917f224a432c83890171f7a3d8c7848eaf54c66a746957e18dc9d7a0a75b3ee45e247d007b78bd5fffdf9a46188c35187230ec63f8c8f191a322c6448c87190a320c6408c971926324466a8d871c6e33346c18e311c5e38b47158e291c4e38947118e211c3e387470d8e191c2e38547098e111c1e38347058e09fffdf86c6c58d2f19ae326c61b8bd9170a2ccc56c8a7f144a270c4b88917117a218c40487af0eaa1bec35086470bda164c29c84df090a10ac1e88377063a0b0c134820f036a056c08080a70099ffcbfcc7f3efdca9fc4dc98e3afcc9b7d2f684efe7e58bd68fc10fb7fffd3983ee3993132ea65eccbe9983330a663ccc09987509aa2954d8a9af535a65fd4d4a9a7534aa68d4d0a99f533aa66d4cca997532aa64d4c8a98f531aa62d4c4a987530aa60d4c0a97f52faa5ed4bca97752ebfffbf0e4e632fa66a54c70993b305a621cd75aa61346e67bcccaa8fd515aa14d3fca79f4e8a9bad348a6374bba960d294a4cf48ea906d1e0a367461a8acd12ca1ff434a852d078a097407a7f8cfc49f2f3daa79ed4d99b8f1c65f9c364c5ed89e0cfcd17b11f881f7e2b77fff8b3717ba2f8464a8bdf17ae33645e98c9919ba336c66f8d271bd2379c6c48de31bc2377c6ee8ddb1bb2375c6ea8dd31ba2373c6e68dcb1b92371c6e28dc31b8236fc6de8dbb1b7236dc6da8db31b6236bc721ffff1b1e34d46728c9d187e2f945c38b3515b62a0451389cd12e6246445f886510161ec43ab86fd0d4619242f785950a761384243842d07a60de418f82c504d608440db815d020602a40277ff4ff35fd03f73aa65373e37abf126e50bd1d3af1f752f183e8c3dd3514fffed44de7ebcfe89c694f627244e5a9072ee2273d480a8ff52aea5554a997cf529ea5354a5a949528ea5154a1a941527ea4f549da939526ea4d5499a931525ea4b5495a929524ea495491a921523ea47548d6df8dcb1f72c69cffff1b2668c46f27e6f1c72a9a4dcaa9b8950aa415455a8514fee9e753a1a6e94d1e98d52eda5814a4e9335239a419477e8d95185a2b144ae87f50d1a14941de825501d9fe13f0e7cb4f699e7952be6bbc6707d1cda9d76026d73ddc5c1478e07331f38fc27fffc6987e1f1a81b7f46f999335376a84c6f6a9b5541aa82d504aa07326ea80d500a9ff53faa7ed4fca9f753eaa7cd4f8a9ef53daa7ad4f4a9e753caa78d4f0a9df53baa76d4eca9d753aaa74d4e8a9ce3f23fffbee68d36daa23644d1c8be6fcd638f552e9b99536ea565481a8a9509e9fd53cda7414dce9a35319a5d94afe9495265a471482e8ef51b1a309455e89550fda1a1428e83b5049a0393fbe7e14f959ed13ceea844d518df4fc4db902f464eba7dd0bc58fa20f73fffdf88ccc59a2f345268d4d2499e93476a99d536a95d5586ab0555faabd557668cd55baab55566aac5557aaad5556aaa5553aaa55546aa8554faa9d5536aa6554baa955526aa45547aa8d5516aa25543aa855505f9b7fff982931ba6a7ccf59991310668fcd73aa5f540aa6ad4a8a8f7513aa10d3f4a78f4e6a9b6d340a6274b9a95cd28ca4bf48ca902d1d8a35745fa8a8d124a1ef432a84ed070a087405a7f4cfbc9f1f3d8a79ad55c9b971be1f8837265e8a9d70fb9978a1f421ee3fffbeb47d71193e30f46749ae919c6690cd7c99e7353234ccd799b47368a6d0cda09b3f367a6cecd9c9b37366a6cccd989b2f365a6cacd949b27364a6c8cd909b1f363a6c6cd8c9b17362a6c4cd889b0f361a6c2bf398df6fbaffffc6738e3f18826e6c5c79af1352e68f4cf19989325e6354c3d98212f8e5db4b8996b92cbe5814ad5955129ee5274a2193e9271e4cd496d9281244e47348b99119217e41948058fb11eae3bf4751aac73696350beb66d9cbbb13819f1a2e623d203afffff7d2119de33daee77d1f35edf5ccd229b49304a6e9cda89b533742714cdce9c4f389a712ce249c473722710ce209c3f387a70ece1c9c37386a70cce189c2f385a70ace149c27384a708ce109c1f383a706ce0c7e76bd123607fff7d231c69f1acdd19b4d35ea6a6cd2099ed331a64e4c6c987f30565f44bbb971d2d8659a4b0795b52ab65404a53944d27e64e6499f92e5251648c48eb917d2246432483790151f763d847838ead5592711469e7d74db4577426ff3e2c5cb47a2075b2eb9fffe2e345c57bbf1711f73c5c8988552c2a9bd507ab1d558aac6558bab155626ac45587ab0d5616ac25583ab055606ac0557faafd55f6abe557baaf555e6abc5577aaed55d6aba5573aae555c6ab8556faaddfffe37b975f8d3afa4a3634e288be8f77aab2d535aa17537aa56d484a8af50aa9fed3d0a7474dda9a4d31ca5df4b0a94ad268a477483a8f0d1b4a30f456a896d100a1a7429a83cd04ca03f3fca7e2cf989ed73cfaac6cd7e8e40fcf1b94af694f0c7e74bda0fcb0fc4d9effffc7228d3f1c8e3924dab98df374a6eacdd49bad38b2715ce2a9cad395672a4e539ca539467284e4f9c9d39367264e4b9c9539267244e479c8d39167224e439c8539067204e3f9c7d38f671e4e3b9c7538e7fffc6fc6dfb1a8a3654e2d8c43375e6d3cd7d9aa1348e67dccc9994331d2623cc1a97db2f025c9cb6696732c3256fcab2950b2962515c9fe93a326924bbc94a923b23c2461c89690d320f2407c7e28f6b1e223add50a9caf1c99f9eb67c5ed69e08fcc97b01f8e1f7bfffccce7e28db51f7446cc8d9b19d6a58d590ac2f563eb0ad614ac27584ab08d610ac1f583ab06d60cac17582ab04d608ac0f581ab02d604ac07580ab00d600abff57faafed5fcabf757eaafcd5f8abef57daafaffff6e5cfba9f5ec6788d97396237f5595aad154e2a8754e1a969521ea2d542da8014f4e9d35379a6994c7e97952c5a53149ae91f5211a3c946de8c5515da261440e86b50a9a0f9413e8114ff59f913e6e7b74f41ac2d36aa3943f3a6da0bdb53c21f9b2f643f243f07fff9a50dbedf8bc6ffabdf1bf638055ecab2357aaaf4d5e8abcf579aaf2d5e4abc7578aaf0d5e0abbf577aaeed5dcabb7576aaecd5d8abaf575aaead5d4aba7574aae8d5d0ab9f573aae6d5ccab97572aae4d5c8fffefc6236736cf8cf35862717c701ab2f55aaa9ed510a9c752daa44d45ca85f500a9ead3a8a6f74d3a990d2f4a58f4a6a936d240a427479a8dcd18ca2bf44ca882d0d8a15741fa828d0249fef3f2a7cecf709e8757ae72e47277e7cdc0d7b7a7893f405edc7e707e56d53355633d55f17d275873fffc67cab255916b0f5643ac335906b20563fac7d58f6b1e563bac7558e6b1c5637ac6d58d6b1a5633ac6558c6b18562fac5d58b6b16562bac5558a6b145627ac4d5896b125623ac44dcae6ec3f418d47fffeb0dd5ee8e4b5652ab3d53aaa1b5382a59d486a8b350b29ffd3d2a74b4de29a5d31ea5e34b1294bd26aa47b48428f1d1b6a3134572897d102a1ab42a283dd04ea0433fd27e3cf9a9edb3d02b214e598cecfa35b522ebb4da47ba4b800f170e5dfffd7b94d828e54dbfdf9fce2e9cbd39767884e5b9cb53c367864f0b9e153c267844f079e0d3c167824f039e053c067804eff9dfd3bf677e4efb9df53be677c4ef79ded3bd677a4ef39de53bc67784eef9ddd3bb7fffbf168da0bba672fce306da5376a6d6cd809aa7349a67ccccc993f31ca622cc1897d72efa5c8cb64966f2c2a56ecab09507295a514c9fc939f268a4bac948923723ba460c89490cf20ea406c7e08f671e1a3acd6449e1f1cb5fa237015ee69e28fd097b81f9e1f9bfffbf199c6d1c0a71a3f159c6538c67724ee39dc53b867704edf9dbd3b7676e4edb9db53b6676c4ed79dad3b5676a4ed39da53b467684ecf9d9d3b367664ecb9d953b267644ec79d8d3b167624ec39d853b067604f0effff1b45f5dce609c66f8e66eccdac9aff354a692ccf89997327a638cc44982f2faa5decb9096c72cda584cadc955f2a0a52aca2893f7273a4d0c974928f246a476c8c09127219a41cc80c8fbf1eca3c2c758ac8d3b9e381bf1a6e5ebd213af9f762f1a3e903ddffff9dcd3c46b694ee8aa775b3e772d6cdad995b2eb6556c9ad915b1eb6356c5ad895b0eb6156c1ad815afeb5f56bdad795aeeb5d56b9ad715adeb5b56b5ad695aceb5956b1ad615abeb5756adad595aaeb5556a9ffff3baa6d7ce63ac915882af9cddcab3355b2a9fd512a9cb52e2a45d45ea86350129ebd3aaa6fb4d42991d2f6a5934a72937d242a42b47a28ddd18ea2c344d2883d0daa15b4202829d0269ff33f327cfcf729e8b5b42789c72b7e84dc017b827873f3c5ed47e607e3ffff592e36956a57dd35a8eb5146cfad415a7eb4f569dad395a6eb4d5699ad315a5eb4b5695ad295a4eb495691ad215a3eb47568dad195a2eb455689ad115a1eb435685ad095a0eb415681ad0159feb3f567dacf9fffeb673eec8d49591eb0d55ed8da9564eab35539aa19537ea595485a8b150ae9ff53d1a7494dde9a5531da5e14b0e94b5269a479483e8f151b5a311456e8975101a1a9429e83d504da0413fce7e34f999ed93cfeb50cf128e52fd01b952f6e4f0a7e70bd98fca0fc3fffe36acebd8da73aee75d4eb99d713ade75b4eb59d693ace7594eb19d613abe7574ead9d593aae7554ea99d513a9e7534ea59d493a8e7514ea19d413a7e74f4e9d9d393a6e74d4e999d313a5e74b4e959d293a4e78a4ee9ffff1a9a7314e358c45376e6d74d819aa9349e67d4ccd994131ce6234c1997d92efe5c94b6596712c2e56f4ab19509295e51549fd93a1268e4bb4949923923be461489590d120ee40747e18f691e1e3ad56a79d791b59f76b7025e369cc8fa497601eee1e3bfffb7306eb8dd6db96b7596eb0dd5dbab37556ea8dd4dba937516ea0dd3dba7374d6e98dd2dba537496e90dd1dba337456e88dd0dba137416e80dcfdb9f373d6e78dcedb9d37396e70dcddb9b37356e68dccdb997fff6e62dc11b6ab6aa6cfad939b11b5f66b92d671ab7b5426a2ad3a1a5db48e68c2d0d1a03b3da675ace019a9b32665f2cb3194fb272648ac8618f5b1be6322c59189bb10a61bac2c1841b0566052bff17e7afa2ada93c5a397bf466ebabdd13c59fa22f723f403f3ffff6c9f38267044e079c0d38167024e039c0538067004dff9bfd37f66fe4dfb9bf537e66fc4df79bed37d66fa4df39be537c66f84def9bdd37b66f64deb9bd537a66f44de79bcd37966f24de39bc537866f04ddf9e2f3bb275fffff9cc338e1b284dde9b6336126abcd2a99fb3342651cc76989330725f7cbc2972b2da259dcb0e95c32ad2543ca5a945b28024e9c9a692f3253248fc8f2918b2262435c83e90231f923dbc78a8ebb5926705c6a57d78db4d77527013e305cbc7a3075dffff571a39755c48be3570aae0d5c0ab7f56faaded5bcab7756eaadcd5b8ab6f56daadad5b4ab6756caad8d5b0ab5f56baad6d5acab5756aaad4d5a8ab4f569aad2d5a4ab47568aad0d5a0ab3f567aaced59cab37fffeb68d6a48d4f592ab0ed5f08beb565aab4d53caa1f538aa5ad488a8b750baa00d3d4a74f4dea9a6d320a5e74b1a94cd26ca47f484a8f2d1b8a317457a898d104a1af42aa83ed050a0473fda7e4cf9c9edf3d0aae1cf158e58fd0dbad2f714f107e7cbdb0fcd0fc9fffeb26bebeacf159deb3b5675ace959ceb395671ace159beb37566dacd959aeb355669acd1599eb335665acc9598eb315661acc1597eb2f565dacb9596eb2d5659acb1595eb2b5655aca9594eb295651aca1593dfa2d6d3ad4dfffeb26561fabe55716acc556baa7d5446a7254b7a9155176a185403a7ad4ea69be534fa6454bd6964529ba4dd490690a51e7a37546368b05133a20d4366856507fa0a540967fc4fcb9f3d3dc67a256799ccb1aa5f6036d75ddc9c14f8e17331e941d867497fff9d213a3e7474e8d9d193a2e7454e899d113a1e7434e859d093a0e7414e819d0139fe73f4e7d9cf939ee73d4e799cf139de73b4e759ce939ce7394e719ce139be7374e6d9cd939ae7354e699cd1399e7334f189dd73afbfffce649c6f382a6eecdb09b07355a694ccfc999f328a63acc4898372fba5e0cb9496cf2cea586cae095672a1a52cca2c93ff274a4d2c9789297247a478c8c4912f21aa41ec8108fc71eda3c4c75cacf53a463543ebf6dacbbb53821f1b2e643d243b07fffae035c02b7fd6feadfb5bf2b7dd6faadf35be2b7bd6f6adeb5bd2b79d6f2ade35bc2b77d6eeaddb5bb2b75d6eaadd35ba2b73d6e6adcb5b92b71d6e2adc35b82b6fd6deadbb5b72b6dd6daadb35b62b6bd6d6ffff5b56b54567bac9d5886afa55c7ab3555b6aa05513a9cd52e6a46545fa86550169ec53aba6fd4d4699252f7a5954a769385243a42d47a68de518fa2c544d688450dba15d420682a50279ff53f367d04f739e8d5c0a78cc7307e8edd797baa78c3f465ee87e887e8
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 22275 22725)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 22275 22725 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n88 := eval% (catRows 22275 (row 11 45 45 P) 88 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n88eq : catRows 22275 (row 11 45 45 P) 88 0 = block0n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block88n89 := eval% (catRows 22275 (row 11 45 45 P) 89 88)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88n89eq : catRows 22275 (row 11 45 45 P) 89 88 = block88n89 := by decide +kernel
def block0n177 := block0n88 + (block88n89 <<< 1960200)
theorem block0n177eq : catRows 22275 (row 11 45 45 P) 177 0 = block0n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 0 block0n88 block88n89 block0n88eq block88n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block177n89 := eval% (catRows 22275 (row 11 45 45 P) 89 177)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block177n89eq : catRows 22275 (row 11 45 45 P) 89 177 = block177n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block266n89 := eval% (catRows 22275 (row 11 45 45 P) 89 266)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block266n89eq : catRows 22275 (row 11 45 45 P) 89 266 = block266n89 := by decide +kernel
def block177n178 := block177n89 + (block266n89 <<< 1982475)
theorem block177n178eq : catRows 22275 (row 11 45 45 P) 178 177 = block177n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 177 block177n89 block266n89 block177n89eq block266n89eq
def block0n355 := block0n177 + (block177n178 <<< 3942675)
theorem block0n355eq : catRows 22275 (row 11 45 45 P) 355 0 = block0n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 0 block0n177 block177n178 block0n177eq block177n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block355n88 := eval% (catRows 22275 (row 11 45 45 P) 88 355)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block355n88eq : catRows 22275 (row 11 45 45 P) 88 355 = block355n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block443n89 := eval% (catRows 22275 (row 11 45 45 P) 89 443)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block443n89eq : catRows 22275 (row 11 45 45 P) 89 443 = block443n89 := by decide +kernel
def block355n177 := block355n88 + (block443n89 <<< 1960200)
theorem block355n177eq : catRows 22275 (row 11 45 45 P) 177 355 = block355n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 355 block355n88 block443n89 block355n88eq block443n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block532n89 := eval% (catRows 22275 (row 11 45 45 P) 89 532)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block532n89eq : catRows 22275 (row 11 45 45 P) 89 532 = block532n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block621n89 := eval% (catRows 22275 (row 11 45 45 P) 89 621)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block621n89eq : catRows 22275 (row 11 45 45 P) 89 621 = block621n89 := by decide +kernel
def block532n178 := block532n89 + (block621n89 <<< 1982475)
theorem block532n178eq : catRows 22275 (row 11 45 45 P) 178 532 = block532n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 532 block532n89 block621n89 block532n89eq block621n89eq
def block355n355 := block355n177 + (block532n178 <<< 3942675)
theorem block355n355eq : catRows 22275 (row 11 45 45 P) 355 355 = block355n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 355 block355n177 block532n178 block355n177eq block532n178eq
def block0n710 := block0n355 + (block355n355 <<< 7907625)
theorem block0n710eq : catRows 22275 (row 11 45 45 P) 710 0 = block0n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 0 block0n355 block355n355 block0n355eq block355n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block710n88 := eval% (catRows 22275 (row 11 45 45 P) 88 710)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block710n88eq : catRows 22275 (row 11 45 45 P) 88 710 = block710n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block798n89 := eval% (catRows 22275 (row 11 45 45 P) 89 798)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block798n89eq : catRows 22275 (row 11 45 45 P) 89 798 = block798n89 := by decide +kernel
def block710n177 := block710n88 + (block798n89 <<< 1960200)
theorem block710n177eq : catRows 22275 (row 11 45 45 P) 177 710 = block710n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 710 block710n88 block798n89 block710n88eq block798n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block887n89 := eval% (catRows 22275 (row 11 45 45 P) 89 887)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block887n89eq : catRows 22275 (row 11 45 45 P) 89 887 = block887n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block976n89 := eval% (catRows 22275 (row 11 45 45 P) 89 976)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block976n89eq : catRows 22275 (row 11 45 45 P) 89 976 = block976n89 := by decide +kernel
def block887n178 := block887n89 + (block976n89 <<< 1982475)
theorem block887n178eq : catRows 22275 (row 11 45 45 P) 178 887 = block887n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 887 block887n89 block976n89 block887n89eq block976n89eq
def block710n355 := block710n177 + (block887n178 <<< 3942675)
theorem block710n355eq : catRows 22275 (row 11 45 45 P) 355 710 = block710n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 710 block710n177 block887n178 block710n177eq block887n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1065n88 := eval% (catRows 22275 (row 11 45 45 P) 88 1065)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1065n88eq : catRows 22275 (row 11 45 45 P) 88 1065 = block1065n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1153n89 := eval% (catRows 22275 (row 11 45 45 P) 89 1153)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1153n89eq : catRows 22275 (row 11 45 45 P) 89 1153 = block1153n89 := by decide +kernel
def block1065n177 := block1065n88 + (block1153n89 <<< 1960200)
theorem block1065n177eq : catRows 22275 (row 11 45 45 P) 177 1065 = block1065n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 1065 block1065n88 block1153n89 block1065n88eq block1153n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1242n89 := eval% (catRows 22275 (row 11 45 45 P) 89 1242)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1242n89eq : catRows 22275 (row 11 45 45 P) 89 1242 = block1242n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1331n89 := eval% (catRows 22275 (row 11 45 45 P) 89 1331)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1331n89eq : catRows 22275 (row 11 45 45 P) 89 1331 = block1331n89 := by decide +kernel
def block1242n178 := block1242n89 + (block1331n89 <<< 1982475)
theorem block1242n178eq : catRows 22275 (row 11 45 45 P) 178 1242 = block1242n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 1242 block1242n89 block1331n89 block1242n89eq block1331n89eq
def block1065n355 := block1065n177 + (block1242n178 <<< 3942675)
theorem block1065n355eq : catRows 22275 (row 11 45 45 P) 355 1065 = block1065n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 1065 block1065n177 block1242n178 block1065n177eq block1242n178eq
def block710n710 := block710n355 + (block1065n355 <<< 7907625)
theorem block710n710eq : catRows 22275 (row 11 45 45 P) 710 710 = block710n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 710 block710n355 block1065n355 block710n355eq block1065n355eq
def block0n1420 := block0n710 + (block710n710 <<< 15815250)
theorem block0n1420eq : catRows 22275 (row 11 45 45 P) 1420 0 = block0n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 0 block0n710 block710n710 block0n710eq block710n710eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1420n88 := eval% (catRows 22275 (row 11 45 45 P) 88 1420)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1420n88eq : catRows 22275 (row 11 45 45 P) 88 1420 = block1420n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1508n89 := eval% (catRows 22275 (row 11 45 45 P) 89 1508)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1508n89eq : catRows 22275 (row 11 45 45 P) 89 1508 = block1508n89 := by decide +kernel
def block1420n177 := block1420n88 + (block1508n89 <<< 1960200)
theorem block1420n177eq : catRows 22275 (row 11 45 45 P) 177 1420 = block1420n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 1420 block1420n88 block1508n89 block1420n88eq block1508n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1597n89 := eval% (catRows 22275 (row 11 45 45 P) 89 1597)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1597n89eq : catRows 22275 (row 11 45 45 P) 89 1597 = block1597n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1686n89 := eval% (catRows 22275 (row 11 45 45 P) 89 1686)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1686n89eq : catRows 22275 (row 11 45 45 P) 89 1686 = block1686n89 := by decide +kernel
def block1597n178 := block1597n89 + (block1686n89 <<< 1982475)
theorem block1597n178eq : catRows 22275 (row 11 45 45 P) 178 1597 = block1597n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 1597 block1597n89 block1686n89 block1597n89eq block1686n89eq
def block1420n355 := block1420n177 + (block1597n178 <<< 3942675)
theorem block1420n355eq : catRows 22275 (row 11 45 45 P) 355 1420 = block1420n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 1420 block1420n177 block1597n178 block1420n177eq block1597n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1775n88 := eval% (catRows 22275 (row 11 45 45 P) 88 1775)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1775n88eq : catRows 22275 (row 11 45 45 P) 88 1775 = block1775n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1863n89 := eval% (catRows 22275 (row 11 45 45 P) 89 1863)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1863n89eq : catRows 22275 (row 11 45 45 P) 89 1863 = block1863n89 := by decide +kernel
def block1775n177 := block1775n88 + (block1863n89 <<< 1960200)
theorem block1775n177eq : catRows 22275 (row 11 45 45 P) 177 1775 = block1775n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 1775 block1775n88 block1863n89 block1775n88eq block1863n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1952n89 := eval% (catRows 22275 (row 11 45 45 P) 89 1952)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1952n89eq : catRows 22275 (row 11 45 45 P) 89 1952 = block1952n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2041n89 := eval% (catRows 22275 (row 11 45 45 P) 89 2041)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2041n89eq : catRows 22275 (row 11 45 45 P) 89 2041 = block2041n89 := by decide +kernel
def block1952n178 := block1952n89 + (block2041n89 <<< 1982475)
theorem block1952n178eq : catRows 22275 (row 11 45 45 P) 178 1952 = block1952n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 1952 block1952n89 block2041n89 block1952n89eq block2041n89eq
def block1775n355 := block1775n177 + (block1952n178 <<< 3942675)
theorem block1775n355eq : catRows 22275 (row 11 45 45 P) 355 1775 = block1775n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 1775 block1775n177 block1952n178 block1775n177eq block1952n178eq
def block1420n710 := block1420n355 + (block1775n355 <<< 7907625)
theorem block1420n710eq : catRows 22275 (row 11 45 45 P) 710 1420 = block1420n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 1420 block1420n355 block1775n355 block1420n355eq block1775n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2130n88 := eval% (catRows 22275 (row 11 45 45 P) 88 2130)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2130n88eq : catRows 22275 (row 11 45 45 P) 88 2130 = block2130n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2218n89 := eval% (catRows 22275 (row 11 45 45 P) 89 2218)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2218n89eq : catRows 22275 (row 11 45 45 P) 89 2218 = block2218n89 := by decide +kernel
def block2130n177 := block2130n88 + (block2218n89 <<< 1960200)
theorem block2130n177eq : catRows 22275 (row 11 45 45 P) 177 2130 = block2130n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 2130 block2130n88 block2218n89 block2130n88eq block2218n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2307n89 := eval% (catRows 22275 (row 11 45 45 P) 89 2307)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2307n89eq : catRows 22275 (row 11 45 45 P) 89 2307 = block2307n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2396n89 := eval% (catRows 22275 (row 11 45 45 P) 89 2396)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2396n89eq : catRows 22275 (row 11 45 45 P) 89 2396 = block2396n89 := by decide +kernel
def block2307n178 := block2307n89 + (block2396n89 <<< 1982475)
theorem block2307n178eq : catRows 22275 (row 11 45 45 P) 178 2307 = block2307n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 2307 block2307n89 block2396n89 block2307n89eq block2396n89eq
def block2130n355 := block2130n177 + (block2307n178 <<< 3942675)
theorem block2130n355eq : catRows 22275 (row 11 45 45 P) 355 2130 = block2130n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 2130 block2130n177 block2307n178 block2130n177eq block2307n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2485n88 := eval% (catRows 22275 (row 11 45 45 P) 88 2485)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2485n88eq : catRows 22275 (row 11 45 45 P) 88 2485 = block2485n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2573n89 := eval% (catRows 22275 (row 11 45 45 P) 89 2573)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2573n89eq : catRows 22275 (row 11 45 45 P) 89 2573 = block2573n89 := by decide +kernel
def block2485n177 := block2485n88 + (block2573n89 <<< 1960200)
theorem block2485n177eq : catRows 22275 (row 11 45 45 P) 177 2485 = block2485n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 2485 block2485n88 block2573n89 block2485n88eq block2573n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2662n89 := eval% (catRows 22275 (row 11 45 45 P) 89 2662)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2662n89eq : catRows 22275 (row 11 45 45 P) 89 2662 = block2662n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2751n89 := eval% (catRows 22275 (row 11 45 45 P) 89 2751)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2751n89eq : catRows 22275 (row 11 45 45 P) 89 2751 = block2751n89 := by decide +kernel
def block2662n178 := block2662n89 + (block2751n89 <<< 1982475)
theorem block2662n178eq : catRows 22275 (row 11 45 45 P) 178 2662 = block2662n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 2662 block2662n89 block2751n89 block2662n89eq block2751n89eq
def block2485n355 := block2485n177 + (block2662n178 <<< 3942675)
theorem block2485n355eq : catRows 22275 (row 11 45 45 P) 355 2485 = block2485n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 2485 block2485n177 block2662n178 block2485n177eq block2662n178eq
def block2130n710 := block2130n355 + (block2485n355 <<< 7907625)
theorem block2130n710eq : catRows 22275 (row 11 45 45 P) 710 2130 = block2130n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 2130 block2130n355 block2485n355 block2130n355eq block2485n355eq
def block1420n1420 := block1420n710 + (block2130n710 <<< 15815250)
theorem block1420n1420eq : catRows 22275 (row 11 45 45 P) 1420 1420 = block1420n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 1420 block1420n710 block2130n710 block1420n710eq block2130n710eq
def block0n2840 := block0n1420 + (block1420n1420 <<< 31630500)
theorem block0n2840eq : catRows 22275 (row 11 45 45 P) 2840 0 = block0n2840 :=
  PivotSteps.join 22275 (row 11 45 45 P) 1420 1420 0 block0n1420 block1420n1420 block0n1420eq block1420n1420eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2840n88 := eval% (catRows 22275 (row 11 45 45 P) 88 2840)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2840n88eq : catRows 22275 (row 11 45 45 P) 88 2840 = block2840n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2928n89 := eval% (catRows 22275 (row 11 45 45 P) 89 2928)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2928n89eq : catRows 22275 (row 11 45 45 P) 89 2928 = block2928n89 := by decide +kernel
def block2840n177 := block2840n88 + (block2928n89 <<< 1960200)
theorem block2840n177eq : catRows 22275 (row 11 45 45 P) 177 2840 = block2840n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 2840 block2840n88 block2928n89 block2840n88eq block2928n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3017n89 := eval% (catRows 22275 (row 11 45 45 P) 89 3017)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3017n89eq : catRows 22275 (row 11 45 45 P) 89 3017 = block3017n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3106n89 := eval% (catRows 22275 (row 11 45 45 P) 89 3106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3106n89eq : catRows 22275 (row 11 45 45 P) 89 3106 = block3106n89 := by decide +kernel
def block3017n178 := block3017n89 + (block3106n89 <<< 1982475)
theorem block3017n178eq : catRows 22275 (row 11 45 45 P) 178 3017 = block3017n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 3017 block3017n89 block3106n89 block3017n89eq block3106n89eq
def block2840n355 := block2840n177 + (block3017n178 <<< 3942675)
theorem block2840n355eq : catRows 22275 (row 11 45 45 P) 355 2840 = block2840n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 2840 block2840n177 block3017n178 block2840n177eq block3017n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3195n88 := eval% (catRows 22275 (row 11 45 45 P) 88 3195)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3195n88eq : catRows 22275 (row 11 45 45 P) 88 3195 = block3195n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3283n89 := eval% (catRows 22275 (row 11 45 45 P) 89 3283)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3283n89eq : catRows 22275 (row 11 45 45 P) 89 3283 = block3283n89 := by decide +kernel
def block3195n177 := block3195n88 + (block3283n89 <<< 1960200)
theorem block3195n177eq : catRows 22275 (row 11 45 45 P) 177 3195 = block3195n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 3195 block3195n88 block3283n89 block3195n88eq block3283n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3372n89 := eval% (catRows 22275 (row 11 45 45 P) 89 3372)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3372n89eq : catRows 22275 (row 11 45 45 P) 89 3372 = block3372n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3461n89 := eval% (catRows 22275 (row 11 45 45 P) 89 3461)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3461n89eq : catRows 22275 (row 11 45 45 P) 89 3461 = block3461n89 := by decide +kernel
def block3372n178 := block3372n89 + (block3461n89 <<< 1982475)
theorem block3372n178eq : catRows 22275 (row 11 45 45 P) 178 3372 = block3372n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 3372 block3372n89 block3461n89 block3372n89eq block3461n89eq
def block3195n355 := block3195n177 + (block3372n178 <<< 3942675)
theorem block3195n355eq : catRows 22275 (row 11 45 45 P) 355 3195 = block3195n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 3195 block3195n177 block3372n178 block3195n177eq block3372n178eq
def block2840n710 := block2840n355 + (block3195n355 <<< 7907625)
theorem block2840n710eq : catRows 22275 (row 11 45 45 P) 710 2840 = block2840n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 2840 block2840n355 block3195n355 block2840n355eq block3195n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3550n88 := eval% (catRows 22275 (row 11 45 45 P) 88 3550)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3550n88eq : catRows 22275 (row 11 45 45 P) 88 3550 = block3550n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3638n89 := eval% (catRows 22275 (row 11 45 45 P) 89 3638)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3638n89eq : catRows 22275 (row 11 45 45 P) 89 3638 = block3638n89 := by decide +kernel
def block3550n177 := block3550n88 + (block3638n89 <<< 1960200)
theorem block3550n177eq : catRows 22275 (row 11 45 45 P) 177 3550 = block3550n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 3550 block3550n88 block3638n89 block3550n88eq block3638n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3727n89 := eval% (catRows 22275 (row 11 45 45 P) 89 3727)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3727n89eq : catRows 22275 (row 11 45 45 P) 89 3727 = block3727n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3816n89 := eval% (catRows 22275 (row 11 45 45 P) 89 3816)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3816n89eq : catRows 22275 (row 11 45 45 P) 89 3816 = block3816n89 := by decide +kernel
def block3727n178 := block3727n89 + (block3816n89 <<< 1982475)
theorem block3727n178eq : catRows 22275 (row 11 45 45 P) 178 3727 = block3727n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 3727 block3727n89 block3816n89 block3727n89eq block3816n89eq
def block3550n355 := block3550n177 + (block3727n178 <<< 3942675)
theorem block3550n355eq : catRows 22275 (row 11 45 45 P) 355 3550 = block3550n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 3550 block3550n177 block3727n178 block3550n177eq block3727n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3905n88 := eval% (catRows 22275 (row 11 45 45 P) 88 3905)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3905n88eq : catRows 22275 (row 11 45 45 P) 88 3905 = block3905n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3993n89 := eval% (catRows 22275 (row 11 45 45 P) 89 3993)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3993n89eq : catRows 22275 (row 11 45 45 P) 89 3993 = block3993n89 := by decide +kernel
def block3905n177 := block3905n88 + (block3993n89 <<< 1960200)
theorem block3905n177eq : catRows 22275 (row 11 45 45 P) 177 3905 = block3905n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 3905 block3905n88 block3993n89 block3905n88eq block3993n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4082n89 := eval% (catRows 22275 (row 11 45 45 P) 89 4082)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4082n89eq : catRows 22275 (row 11 45 45 P) 89 4082 = block4082n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4171n89 := eval% (catRows 22275 (row 11 45 45 P) 89 4171)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4171n89eq : catRows 22275 (row 11 45 45 P) 89 4171 = block4171n89 := by decide +kernel
def block4082n178 := block4082n89 + (block4171n89 <<< 1982475)
theorem block4082n178eq : catRows 22275 (row 11 45 45 P) 178 4082 = block4082n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 4082 block4082n89 block4171n89 block4082n89eq block4171n89eq
def block3905n355 := block3905n177 + (block4082n178 <<< 3942675)
theorem block3905n355eq : catRows 22275 (row 11 45 45 P) 355 3905 = block3905n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 3905 block3905n177 block4082n178 block3905n177eq block4082n178eq
def block3550n710 := block3550n355 + (block3905n355 <<< 7907625)
theorem block3550n710eq : catRows 22275 (row 11 45 45 P) 710 3550 = block3550n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 3550 block3550n355 block3905n355 block3550n355eq block3905n355eq
def block2840n1420 := block2840n710 + (block3550n710 <<< 15815250)
theorem block2840n1420eq : catRows 22275 (row 11 45 45 P) 1420 2840 = block2840n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 2840 block2840n710 block3550n710 block2840n710eq block3550n710eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4260n88 := eval% (catRows 22275 (row 11 45 45 P) 88 4260)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4260n88eq : catRows 22275 (row 11 45 45 P) 88 4260 = block4260n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4348n89 := eval% (catRows 22275 (row 11 45 45 P) 89 4348)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4348n89eq : catRows 22275 (row 11 45 45 P) 89 4348 = block4348n89 := by decide +kernel
def block4260n177 := block4260n88 + (block4348n89 <<< 1960200)
theorem block4260n177eq : catRows 22275 (row 11 45 45 P) 177 4260 = block4260n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 4260 block4260n88 block4348n89 block4260n88eq block4348n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4437n89 := eval% (catRows 22275 (row 11 45 45 P) 89 4437)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4437n89eq : catRows 22275 (row 11 45 45 P) 89 4437 = block4437n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4526n89 := eval% (catRows 22275 (row 11 45 45 P) 89 4526)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4526n89eq : catRows 22275 (row 11 45 45 P) 89 4526 = block4526n89 := by decide +kernel
def block4437n178 := block4437n89 + (block4526n89 <<< 1982475)
theorem block4437n178eq : catRows 22275 (row 11 45 45 P) 178 4437 = block4437n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 4437 block4437n89 block4526n89 block4437n89eq block4526n89eq
def block4260n355 := block4260n177 + (block4437n178 <<< 3942675)
theorem block4260n355eq : catRows 22275 (row 11 45 45 P) 355 4260 = block4260n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 4260 block4260n177 block4437n178 block4260n177eq block4437n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4615n88 := eval% (catRows 22275 (row 11 45 45 P) 88 4615)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4615n88eq : catRows 22275 (row 11 45 45 P) 88 4615 = block4615n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4703n89 := eval% (catRows 22275 (row 11 45 45 P) 89 4703)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4703n89eq : catRows 22275 (row 11 45 45 P) 89 4703 = block4703n89 := by decide +kernel
def block4615n177 := block4615n88 + (block4703n89 <<< 1960200)
theorem block4615n177eq : catRows 22275 (row 11 45 45 P) 177 4615 = block4615n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 4615 block4615n88 block4703n89 block4615n88eq block4703n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4792n89 := eval% (catRows 22275 (row 11 45 45 P) 89 4792)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4792n89eq : catRows 22275 (row 11 45 45 P) 89 4792 = block4792n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4881n89 := eval% (catRows 22275 (row 11 45 45 P) 89 4881)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4881n89eq : catRows 22275 (row 11 45 45 P) 89 4881 = block4881n89 := by decide +kernel
def block4792n178 := block4792n89 + (block4881n89 <<< 1982475)
theorem block4792n178eq : catRows 22275 (row 11 45 45 P) 178 4792 = block4792n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 4792 block4792n89 block4881n89 block4792n89eq block4881n89eq
def block4615n355 := block4615n177 + (block4792n178 <<< 3942675)
theorem block4615n355eq : catRows 22275 (row 11 45 45 P) 355 4615 = block4615n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 4615 block4615n177 block4792n178 block4615n177eq block4792n178eq
def block4260n710 := block4260n355 + (block4615n355 <<< 7907625)
theorem block4260n710eq : catRows 22275 (row 11 45 45 P) 710 4260 = block4260n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 4260 block4260n355 block4615n355 block4260n355eq block4615n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4970n88 := eval% (catRows 22275 (row 11 45 45 P) 88 4970)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4970n88eq : catRows 22275 (row 11 45 45 P) 88 4970 = block4970n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5058n89 := eval% (catRows 22275 (row 11 45 45 P) 89 5058)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5058n89eq : catRows 22275 (row 11 45 45 P) 89 5058 = block5058n89 := by decide +kernel
def block4970n177 := block4970n88 + (block5058n89 <<< 1960200)
theorem block4970n177eq : catRows 22275 (row 11 45 45 P) 177 4970 = block4970n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 4970 block4970n88 block5058n89 block4970n88eq block5058n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5147n89 := eval% (catRows 22275 (row 11 45 45 P) 89 5147)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5147n89eq : catRows 22275 (row 11 45 45 P) 89 5147 = block5147n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5236n89 := eval% (catRows 22275 (row 11 45 45 P) 89 5236)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5236n89eq : catRows 22275 (row 11 45 45 P) 89 5236 = block5236n89 := by decide +kernel
def block5147n178 := block5147n89 + (block5236n89 <<< 1982475)
theorem block5147n178eq : catRows 22275 (row 11 45 45 P) 178 5147 = block5147n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 5147 block5147n89 block5236n89 block5147n89eq block5236n89eq
def block4970n355 := block4970n177 + (block5147n178 <<< 3942675)
theorem block4970n355eq : catRows 22275 (row 11 45 45 P) 355 4970 = block4970n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 4970 block4970n177 block5147n178 block4970n177eq block5147n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5325n89 := eval% (catRows 22275 (row 11 45 45 P) 89 5325)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5325n89eq : catRows 22275 (row 11 45 45 P) 89 5325 = block5325n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5414n89 := eval% (catRows 22275 (row 11 45 45 P) 89 5414)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5414n89eq : catRows 22275 (row 11 45 45 P) 89 5414 = block5414n89 := by decide +kernel
def block5325n178 := block5325n89 + (block5414n89 <<< 1982475)
theorem block5325n178eq : catRows 22275 (row 11 45 45 P) 178 5325 = block5325n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 5325 block5325n89 block5414n89 block5325n89eq block5414n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5503n89 := eval% (catRows 22275 (row 11 45 45 P) 89 5503)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5503n89eq : catRows 22275 (row 11 45 45 P) 89 5503 = block5503n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5592n89 := eval% (catRows 22275 (row 11 45 45 P) 89 5592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5592n89eq : catRows 22275 (row 11 45 45 P) 89 5592 = block5592n89 := by decide +kernel
def block5503n178 := block5503n89 + (block5592n89 <<< 1982475)
theorem block5503n178eq : catRows 22275 (row 11 45 45 P) 178 5503 = block5503n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 5503 block5503n89 block5592n89 block5503n89eq block5592n89eq
def block5325n356 := block5325n178 + (block5503n178 <<< 3964950)
theorem block5325n356eq : catRows 22275 (row 11 45 45 P) 356 5325 = block5325n356 :=
  PivotSteps.join 22275 (row 11 45 45 P) 178 178 5325 block5325n178 block5503n178 block5325n178eq block5503n178eq
def block4970n711 := block4970n355 + (block5325n356 <<< 7907625)
theorem block4970n711eq : catRows 22275 (row 11 45 45 P) 711 4970 = block4970n711 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 356 4970 block4970n355 block5325n356 block4970n355eq block5325n356eq
def block4260n1421 := block4260n710 + (block4970n711 <<< 15815250)
theorem block4260n1421eq : catRows 22275 (row 11 45 45 P) 1421 4260 = block4260n1421 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 711 4260 block4260n710 block4970n711 block4260n710eq block4970n711eq
def block2840n2841 := block2840n1420 + (block4260n1421 <<< 31630500)
theorem block2840n2841eq : catRows 22275 (row 11 45 45 P) 2841 2840 = block2840n2841 :=
  PivotSteps.join 22275 (row 11 45 45 P) 1420 1421 2840 block2840n1420 block4260n1421 block2840n1420eq block4260n1421eq
def block0n5681 := block0n2840 + (block2840n2841 <<< 63261000)
theorem block0n5681eq : catRows 22275 (row 11 45 45 P) 5681 0 = block0n5681 :=
  PivotSteps.join 22275 (row 11 45 45 P) 2840 2841 0 block0n2840 block2840n2841 block0n2840eq block2840n2841eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5681n88 := eval% (catRows 22275 (row 11 45 45 P) 88 5681)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5681n88eq : catRows 22275 (row 11 45 45 P) 88 5681 = block5681n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5769n89 := eval% (catRows 22275 (row 11 45 45 P) 89 5769)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5769n89eq : catRows 22275 (row 11 45 45 P) 89 5769 = block5769n89 := by decide +kernel
def block5681n177 := block5681n88 + (block5769n89 <<< 1960200)
theorem block5681n177eq : catRows 22275 (row 11 45 45 P) 177 5681 = block5681n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 5681 block5681n88 block5769n89 block5681n88eq block5769n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5858n89 := eval% (catRows 22275 (row 11 45 45 P) 89 5858)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5858n89eq : catRows 22275 (row 11 45 45 P) 89 5858 = block5858n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5947n89 := eval% (catRows 22275 (row 11 45 45 P) 89 5947)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5947n89eq : catRows 22275 (row 11 45 45 P) 89 5947 = block5947n89 := by decide +kernel
def block5858n178 := block5858n89 + (block5947n89 <<< 1982475)
theorem block5858n178eq : catRows 22275 (row 11 45 45 P) 178 5858 = block5858n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 5858 block5858n89 block5947n89 block5858n89eq block5947n89eq
def block5681n355 := block5681n177 + (block5858n178 <<< 3942675)
theorem block5681n355eq : catRows 22275 (row 11 45 45 P) 355 5681 = block5681n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 5681 block5681n177 block5858n178 block5681n177eq block5858n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6036n88 := eval% (catRows 22275 (row 11 45 45 P) 88 6036)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6036n88eq : catRows 22275 (row 11 45 45 P) 88 6036 = block6036n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6124n89 := eval% (catRows 22275 (row 11 45 45 P) 89 6124)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6124n89eq : catRows 22275 (row 11 45 45 P) 89 6124 = block6124n89 := by decide +kernel
def block6036n177 := block6036n88 + (block6124n89 <<< 1960200)
theorem block6036n177eq : catRows 22275 (row 11 45 45 P) 177 6036 = block6036n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 6036 block6036n88 block6124n89 block6036n88eq block6124n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6213n89 := eval% (catRows 22275 (row 11 45 45 P) 89 6213)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6213n89eq : catRows 22275 (row 11 45 45 P) 89 6213 = block6213n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6302n89 := eval% (catRows 22275 (row 11 45 45 P) 89 6302)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6302n89eq : catRows 22275 (row 11 45 45 P) 89 6302 = block6302n89 := by decide +kernel
def block6213n178 := block6213n89 + (block6302n89 <<< 1982475)
theorem block6213n178eq : catRows 22275 (row 11 45 45 P) 178 6213 = block6213n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 6213 block6213n89 block6302n89 block6213n89eq block6302n89eq
def block6036n355 := block6036n177 + (block6213n178 <<< 3942675)
theorem block6036n355eq : catRows 22275 (row 11 45 45 P) 355 6036 = block6036n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 6036 block6036n177 block6213n178 block6036n177eq block6213n178eq
def block5681n710 := block5681n355 + (block6036n355 <<< 7907625)
theorem block5681n710eq : catRows 22275 (row 11 45 45 P) 710 5681 = block5681n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 5681 block5681n355 block6036n355 block5681n355eq block6036n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6391n88 := eval% (catRows 22275 (row 11 45 45 P) 88 6391)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6391n88eq : catRows 22275 (row 11 45 45 P) 88 6391 = block6391n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6479n89 := eval% (catRows 22275 (row 11 45 45 P) 89 6479)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6479n89eq : catRows 22275 (row 11 45 45 P) 89 6479 = block6479n89 := by decide +kernel
def block6391n177 := block6391n88 + (block6479n89 <<< 1960200)
theorem block6391n177eq : catRows 22275 (row 11 45 45 P) 177 6391 = block6391n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 6391 block6391n88 block6479n89 block6391n88eq block6479n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6568n89 := eval% (catRows 22275 (row 11 45 45 P) 89 6568)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6568n89eq : catRows 22275 (row 11 45 45 P) 89 6568 = block6568n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6657n89 := eval% (catRows 22275 (row 11 45 45 P) 89 6657)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6657n89eq : catRows 22275 (row 11 45 45 P) 89 6657 = block6657n89 := by decide +kernel
def block6568n178 := block6568n89 + (block6657n89 <<< 1982475)
theorem block6568n178eq : catRows 22275 (row 11 45 45 P) 178 6568 = block6568n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 6568 block6568n89 block6657n89 block6568n89eq block6657n89eq
def block6391n355 := block6391n177 + (block6568n178 <<< 3942675)
theorem block6391n355eq : catRows 22275 (row 11 45 45 P) 355 6391 = block6391n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 6391 block6391n177 block6568n178 block6391n177eq block6568n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6746n88 := eval% (catRows 22275 (row 11 45 45 P) 88 6746)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6746n88eq : catRows 22275 (row 11 45 45 P) 88 6746 = block6746n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6834n89 := eval% (catRows 22275 (row 11 45 45 P) 89 6834)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6834n89eq : catRows 22275 (row 11 45 45 P) 89 6834 = block6834n89 := by decide +kernel
def block6746n177 := block6746n88 + (block6834n89 <<< 1960200)
theorem block6746n177eq : catRows 22275 (row 11 45 45 P) 177 6746 = block6746n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 6746 block6746n88 block6834n89 block6746n88eq block6834n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6923n89 := eval% (catRows 22275 (row 11 45 45 P) 89 6923)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6923n89eq : catRows 22275 (row 11 45 45 P) 89 6923 = block6923n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7012n89 := eval% (catRows 22275 (row 11 45 45 P) 89 7012)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7012n89eq : catRows 22275 (row 11 45 45 P) 89 7012 = block7012n89 := by decide +kernel
def block6923n178 := block6923n89 + (block7012n89 <<< 1982475)
theorem block6923n178eq : catRows 22275 (row 11 45 45 P) 178 6923 = block6923n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 6923 block6923n89 block7012n89 block6923n89eq block7012n89eq
def block6746n355 := block6746n177 + (block6923n178 <<< 3942675)
theorem block6746n355eq : catRows 22275 (row 11 45 45 P) 355 6746 = block6746n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 6746 block6746n177 block6923n178 block6746n177eq block6923n178eq
def block6391n710 := block6391n355 + (block6746n355 <<< 7907625)
theorem block6391n710eq : catRows 22275 (row 11 45 45 P) 710 6391 = block6391n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 6391 block6391n355 block6746n355 block6391n355eq block6746n355eq
def block5681n1420 := block5681n710 + (block6391n710 <<< 15815250)
theorem block5681n1420eq : catRows 22275 (row 11 45 45 P) 1420 5681 = block5681n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 5681 block5681n710 block6391n710 block5681n710eq block6391n710eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7101n88 := eval% (catRows 22275 (row 11 45 45 P) 88 7101)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7101n88eq : catRows 22275 (row 11 45 45 P) 88 7101 = block7101n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7189n89 := eval% (catRows 22275 (row 11 45 45 P) 89 7189)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7189n89eq : catRows 22275 (row 11 45 45 P) 89 7189 = block7189n89 := by decide +kernel
def block7101n177 := block7101n88 + (block7189n89 <<< 1960200)
theorem block7101n177eq : catRows 22275 (row 11 45 45 P) 177 7101 = block7101n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 7101 block7101n88 block7189n89 block7101n88eq block7189n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7278n89 := eval% (catRows 22275 (row 11 45 45 P) 89 7278)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7278n89eq : catRows 22275 (row 11 45 45 P) 89 7278 = block7278n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7367n89 := eval% (catRows 22275 (row 11 45 45 P) 89 7367)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7367n89eq : catRows 22275 (row 11 45 45 P) 89 7367 = block7367n89 := by decide +kernel
def block7278n178 := block7278n89 + (block7367n89 <<< 1982475)
theorem block7278n178eq : catRows 22275 (row 11 45 45 P) 178 7278 = block7278n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 7278 block7278n89 block7367n89 block7278n89eq block7367n89eq
def block7101n355 := block7101n177 + (block7278n178 <<< 3942675)
theorem block7101n355eq : catRows 22275 (row 11 45 45 P) 355 7101 = block7101n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 7101 block7101n177 block7278n178 block7101n177eq block7278n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7456n88 := eval% (catRows 22275 (row 11 45 45 P) 88 7456)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7456n88eq : catRows 22275 (row 11 45 45 P) 88 7456 = block7456n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7544n89 := eval% (catRows 22275 (row 11 45 45 P) 89 7544)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7544n89eq : catRows 22275 (row 11 45 45 P) 89 7544 = block7544n89 := by decide +kernel
def block7456n177 := block7456n88 + (block7544n89 <<< 1960200)
theorem block7456n177eq : catRows 22275 (row 11 45 45 P) 177 7456 = block7456n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 7456 block7456n88 block7544n89 block7456n88eq block7544n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7633n89 := eval% (catRows 22275 (row 11 45 45 P) 89 7633)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7633n89eq : catRows 22275 (row 11 45 45 P) 89 7633 = block7633n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7722n89 := eval% (catRows 22275 (row 11 45 45 P) 89 7722)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7722n89eq : catRows 22275 (row 11 45 45 P) 89 7722 = block7722n89 := by decide +kernel
def block7633n178 := block7633n89 + (block7722n89 <<< 1982475)
theorem block7633n178eq : catRows 22275 (row 11 45 45 P) 178 7633 = block7633n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 7633 block7633n89 block7722n89 block7633n89eq block7722n89eq
def block7456n355 := block7456n177 + (block7633n178 <<< 3942675)
theorem block7456n355eq : catRows 22275 (row 11 45 45 P) 355 7456 = block7456n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 7456 block7456n177 block7633n178 block7456n177eq block7633n178eq
def block7101n710 := block7101n355 + (block7456n355 <<< 7907625)
theorem block7101n710eq : catRows 22275 (row 11 45 45 P) 710 7101 = block7101n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 7101 block7101n355 block7456n355 block7101n355eq block7456n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7811n88 := eval% (catRows 22275 (row 11 45 45 P) 88 7811)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7811n88eq : catRows 22275 (row 11 45 45 P) 88 7811 = block7811n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7899n89 := eval% (catRows 22275 (row 11 45 45 P) 89 7899)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7899n89eq : catRows 22275 (row 11 45 45 P) 89 7899 = block7899n89 := by decide +kernel
def block7811n177 := block7811n88 + (block7899n89 <<< 1960200)
theorem block7811n177eq : catRows 22275 (row 11 45 45 P) 177 7811 = block7811n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 7811 block7811n88 block7899n89 block7811n88eq block7899n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7988n89 := eval% (catRows 22275 (row 11 45 45 P) 89 7988)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7988n89eq : catRows 22275 (row 11 45 45 P) 89 7988 = block7988n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8077n89 := eval% (catRows 22275 (row 11 45 45 P) 89 8077)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8077n89eq : catRows 22275 (row 11 45 45 P) 89 8077 = block8077n89 := by decide +kernel
def block7988n178 := block7988n89 + (block8077n89 <<< 1982475)
theorem block7988n178eq : catRows 22275 (row 11 45 45 P) 178 7988 = block7988n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 7988 block7988n89 block8077n89 block7988n89eq block8077n89eq
def block7811n355 := block7811n177 + (block7988n178 <<< 3942675)
theorem block7811n355eq : catRows 22275 (row 11 45 45 P) 355 7811 = block7811n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 7811 block7811n177 block7988n178 block7811n177eq block7988n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8166n88 := eval% (catRows 22275 (row 11 45 45 P) 88 8166)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8166n88eq : catRows 22275 (row 11 45 45 P) 88 8166 = block8166n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8254n89 := eval% (catRows 22275 (row 11 45 45 P) 89 8254)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8254n89eq : catRows 22275 (row 11 45 45 P) 89 8254 = block8254n89 := by decide +kernel
def block8166n177 := block8166n88 + (block8254n89 <<< 1960200)
theorem block8166n177eq : catRows 22275 (row 11 45 45 P) 177 8166 = block8166n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 8166 block8166n88 block8254n89 block8166n88eq block8254n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8343n89 := eval% (catRows 22275 (row 11 45 45 P) 89 8343)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8343n89eq : catRows 22275 (row 11 45 45 P) 89 8343 = block8343n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8432n89 := eval% (catRows 22275 (row 11 45 45 P) 89 8432)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8432n89eq : catRows 22275 (row 11 45 45 P) 89 8432 = block8432n89 := by decide +kernel
def block8343n178 := block8343n89 + (block8432n89 <<< 1982475)
theorem block8343n178eq : catRows 22275 (row 11 45 45 P) 178 8343 = block8343n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 8343 block8343n89 block8432n89 block8343n89eq block8432n89eq
def block8166n355 := block8166n177 + (block8343n178 <<< 3942675)
theorem block8166n355eq : catRows 22275 (row 11 45 45 P) 355 8166 = block8166n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 8166 block8166n177 block8343n178 block8166n177eq block8343n178eq
def block7811n710 := block7811n355 + (block8166n355 <<< 7907625)
theorem block7811n710eq : catRows 22275 (row 11 45 45 P) 710 7811 = block7811n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 7811 block7811n355 block8166n355 block7811n355eq block8166n355eq
def block7101n1420 := block7101n710 + (block7811n710 <<< 15815250)
theorem block7101n1420eq : catRows 22275 (row 11 45 45 P) 1420 7101 = block7101n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 7101 block7101n710 block7811n710 block7101n710eq block7811n710eq
def block5681n2840 := block5681n1420 + (block7101n1420 <<< 31630500)
theorem block5681n2840eq : catRows 22275 (row 11 45 45 P) 2840 5681 = block5681n2840 :=
  PivotSteps.join 22275 (row 11 45 45 P) 1420 1420 5681 block5681n1420 block7101n1420 block5681n1420eq block7101n1420eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8521n88 := eval% (catRows 22275 (row 11 45 45 P) 88 8521)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8521n88eq : catRows 22275 (row 11 45 45 P) 88 8521 = block8521n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8609n89 := eval% (catRows 22275 (row 11 45 45 P) 89 8609)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8609n89eq : catRows 22275 (row 11 45 45 P) 89 8609 = block8609n89 := by decide +kernel
def block8521n177 := block8521n88 + (block8609n89 <<< 1960200)
theorem block8521n177eq : catRows 22275 (row 11 45 45 P) 177 8521 = block8521n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 8521 block8521n88 block8609n89 block8521n88eq block8609n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8698n89 := eval% (catRows 22275 (row 11 45 45 P) 89 8698)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8698n89eq : catRows 22275 (row 11 45 45 P) 89 8698 = block8698n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8787n89 := eval% (catRows 22275 (row 11 45 45 P) 89 8787)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8787n89eq : catRows 22275 (row 11 45 45 P) 89 8787 = block8787n89 := by decide +kernel
def block8698n178 := block8698n89 + (block8787n89 <<< 1982475)
theorem block8698n178eq : catRows 22275 (row 11 45 45 P) 178 8698 = block8698n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 8698 block8698n89 block8787n89 block8698n89eq block8787n89eq
def block8521n355 := block8521n177 + (block8698n178 <<< 3942675)
theorem block8521n355eq : catRows 22275 (row 11 45 45 P) 355 8521 = block8521n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 8521 block8521n177 block8698n178 block8521n177eq block8698n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8876n88 := eval% (catRows 22275 (row 11 45 45 P) 88 8876)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8876n88eq : catRows 22275 (row 11 45 45 P) 88 8876 = block8876n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8964n89 := eval% (catRows 22275 (row 11 45 45 P) 89 8964)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8964n89eq : catRows 22275 (row 11 45 45 P) 89 8964 = block8964n89 := by decide +kernel
def block8876n177 := block8876n88 + (block8964n89 <<< 1960200)
theorem block8876n177eq : catRows 22275 (row 11 45 45 P) 177 8876 = block8876n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 8876 block8876n88 block8964n89 block8876n88eq block8964n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9053n89 := eval% (catRows 22275 (row 11 45 45 P) 89 9053)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9053n89eq : catRows 22275 (row 11 45 45 P) 89 9053 = block9053n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9142n89 := eval% (catRows 22275 (row 11 45 45 P) 89 9142)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9142n89eq : catRows 22275 (row 11 45 45 P) 89 9142 = block9142n89 := by decide +kernel
def block9053n178 := block9053n89 + (block9142n89 <<< 1982475)
theorem block9053n178eq : catRows 22275 (row 11 45 45 P) 178 9053 = block9053n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 9053 block9053n89 block9142n89 block9053n89eq block9142n89eq
def block8876n355 := block8876n177 + (block9053n178 <<< 3942675)
theorem block8876n355eq : catRows 22275 (row 11 45 45 P) 355 8876 = block8876n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 8876 block8876n177 block9053n178 block8876n177eq block9053n178eq
def block8521n710 := block8521n355 + (block8876n355 <<< 7907625)
theorem block8521n710eq : catRows 22275 (row 11 45 45 P) 710 8521 = block8521n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 8521 block8521n355 block8876n355 block8521n355eq block8876n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9231n88 := eval% (catRows 22275 (row 11 45 45 P) 88 9231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9231n88eq : catRows 22275 (row 11 45 45 P) 88 9231 = block9231n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9319n89 := eval% (catRows 22275 (row 11 45 45 P) 89 9319)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9319n89eq : catRows 22275 (row 11 45 45 P) 89 9319 = block9319n89 := by decide +kernel
def block9231n177 := block9231n88 + (block9319n89 <<< 1960200)
theorem block9231n177eq : catRows 22275 (row 11 45 45 P) 177 9231 = block9231n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 9231 block9231n88 block9319n89 block9231n88eq block9319n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9408n89 := eval% (catRows 22275 (row 11 45 45 P) 89 9408)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9408n89eq : catRows 22275 (row 11 45 45 P) 89 9408 = block9408n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9497n89 := eval% (catRows 22275 (row 11 45 45 P) 89 9497)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9497n89eq : catRows 22275 (row 11 45 45 P) 89 9497 = block9497n89 := by decide +kernel
def block9408n178 := block9408n89 + (block9497n89 <<< 1982475)
theorem block9408n178eq : catRows 22275 (row 11 45 45 P) 178 9408 = block9408n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 9408 block9408n89 block9497n89 block9408n89eq block9497n89eq
def block9231n355 := block9231n177 + (block9408n178 <<< 3942675)
theorem block9231n355eq : catRows 22275 (row 11 45 45 P) 355 9231 = block9231n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 9231 block9231n177 block9408n178 block9231n177eq block9408n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9586n88 := eval% (catRows 22275 (row 11 45 45 P) 88 9586)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9586n88eq : catRows 22275 (row 11 45 45 P) 88 9586 = block9586n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9674n89 := eval% (catRows 22275 (row 11 45 45 P) 89 9674)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9674n89eq : catRows 22275 (row 11 45 45 P) 89 9674 = block9674n89 := by decide +kernel
def block9586n177 := block9586n88 + (block9674n89 <<< 1960200)
theorem block9586n177eq : catRows 22275 (row 11 45 45 P) 177 9586 = block9586n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 9586 block9586n88 block9674n89 block9586n88eq block9674n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9763n89 := eval% (catRows 22275 (row 11 45 45 P) 89 9763)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9763n89eq : catRows 22275 (row 11 45 45 P) 89 9763 = block9763n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9852n89 := eval% (catRows 22275 (row 11 45 45 P) 89 9852)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9852n89eq : catRows 22275 (row 11 45 45 P) 89 9852 = block9852n89 := by decide +kernel
def block9763n178 := block9763n89 + (block9852n89 <<< 1982475)
theorem block9763n178eq : catRows 22275 (row 11 45 45 P) 178 9763 = block9763n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 9763 block9763n89 block9852n89 block9763n89eq block9852n89eq
def block9586n355 := block9586n177 + (block9763n178 <<< 3942675)
theorem block9586n355eq : catRows 22275 (row 11 45 45 P) 355 9586 = block9586n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 9586 block9586n177 block9763n178 block9586n177eq block9763n178eq
def block9231n710 := block9231n355 + (block9586n355 <<< 7907625)
theorem block9231n710eq : catRows 22275 (row 11 45 45 P) 710 9231 = block9231n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 9231 block9231n355 block9586n355 block9231n355eq block9586n355eq
def block8521n1420 := block8521n710 + (block9231n710 <<< 15815250)
theorem block8521n1420eq : catRows 22275 (row 11 45 45 P) 1420 8521 = block8521n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 8521 block8521n710 block9231n710 block8521n710eq block9231n710eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9941n88 := eval% (catRows 22275 (row 11 45 45 P) 88 9941)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9941n88eq : catRows 22275 (row 11 45 45 P) 88 9941 = block9941n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10029n89 := eval% (catRows 22275 (row 11 45 45 P) 89 10029)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10029n89eq : catRows 22275 (row 11 45 45 P) 89 10029 = block10029n89 := by decide +kernel
def block9941n177 := block9941n88 + (block10029n89 <<< 1960200)
theorem block9941n177eq : catRows 22275 (row 11 45 45 P) 177 9941 = block9941n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 9941 block9941n88 block10029n89 block9941n88eq block10029n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10118n89 := eval% (catRows 22275 (row 11 45 45 P) 89 10118)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10118n89eq : catRows 22275 (row 11 45 45 P) 89 10118 = block10118n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10207n89 := eval% (catRows 22275 (row 11 45 45 P) 89 10207)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10207n89eq : catRows 22275 (row 11 45 45 P) 89 10207 = block10207n89 := by decide +kernel
def block10118n178 := block10118n89 + (block10207n89 <<< 1982475)
theorem block10118n178eq : catRows 22275 (row 11 45 45 P) 178 10118 = block10118n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 10118 block10118n89 block10207n89 block10118n89eq block10207n89eq
def block9941n355 := block9941n177 + (block10118n178 <<< 3942675)
theorem block9941n355eq : catRows 22275 (row 11 45 45 P) 355 9941 = block9941n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 9941 block9941n177 block10118n178 block9941n177eq block10118n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10296n88 := eval% (catRows 22275 (row 11 45 45 P) 88 10296)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10296n88eq : catRows 22275 (row 11 45 45 P) 88 10296 = block10296n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10384n89 := eval% (catRows 22275 (row 11 45 45 P) 89 10384)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10384n89eq : catRows 22275 (row 11 45 45 P) 89 10384 = block10384n89 := by decide +kernel
def block10296n177 := block10296n88 + (block10384n89 <<< 1960200)
theorem block10296n177eq : catRows 22275 (row 11 45 45 P) 177 10296 = block10296n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 10296 block10296n88 block10384n89 block10296n88eq block10384n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10473n89 := eval% (catRows 22275 (row 11 45 45 P) 89 10473)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10473n89eq : catRows 22275 (row 11 45 45 P) 89 10473 = block10473n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10562n89 := eval% (catRows 22275 (row 11 45 45 P) 89 10562)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10562n89eq : catRows 22275 (row 11 45 45 P) 89 10562 = block10562n89 := by decide +kernel
def block10473n178 := block10473n89 + (block10562n89 <<< 1982475)
theorem block10473n178eq : catRows 22275 (row 11 45 45 P) 178 10473 = block10473n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 10473 block10473n89 block10562n89 block10473n89eq block10562n89eq
def block10296n355 := block10296n177 + (block10473n178 <<< 3942675)
theorem block10296n355eq : catRows 22275 (row 11 45 45 P) 355 10296 = block10296n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 10296 block10296n177 block10473n178 block10296n177eq block10473n178eq
def block9941n710 := block9941n355 + (block10296n355 <<< 7907625)
theorem block9941n710eq : catRows 22275 (row 11 45 45 P) 710 9941 = block9941n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 9941 block9941n355 block10296n355 block9941n355eq block10296n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10651n88 := eval% (catRows 22275 (row 11 45 45 P) 88 10651)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10651n88eq : catRows 22275 (row 11 45 45 P) 88 10651 = block10651n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10739n89 := eval% (catRows 22275 (row 11 45 45 P) 89 10739)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10739n89eq : catRows 22275 (row 11 45 45 P) 89 10739 = block10739n89 := by decide +kernel
def block10651n177 := block10651n88 + (block10739n89 <<< 1960200)
theorem block10651n177eq : catRows 22275 (row 11 45 45 P) 177 10651 = block10651n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 10651 block10651n88 block10739n89 block10651n88eq block10739n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10828n89 := eval% (catRows 22275 (row 11 45 45 P) 89 10828)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10828n89eq : catRows 22275 (row 11 45 45 P) 89 10828 = block10828n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10917n89 := eval% (catRows 22275 (row 11 45 45 P) 89 10917)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10917n89eq : catRows 22275 (row 11 45 45 P) 89 10917 = block10917n89 := by decide +kernel
def block10828n178 := block10828n89 + (block10917n89 <<< 1982475)
theorem block10828n178eq : catRows 22275 (row 11 45 45 P) 178 10828 = block10828n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 10828 block10828n89 block10917n89 block10828n89eq block10917n89eq
def block10651n355 := block10651n177 + (block10828n178 <<< 3942675)
theorem block10651n355eq : catRows 22275 (row 11 45 45 P) 355 10651 = block10651n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 10651 block10651n177 block10828n178 block10651n177eq block10828n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11006n89 := eval% (catRows 22275 (row 11 45 45 P) 89 11006)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11006n89eq : catRows 22275 (row 11 45 45 P) 89 11006 = block11006n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11095n89 := eval% (catRows 22275 (row 11 45 45 P) 89 11095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11095n89eq : catRows 22275 (row 11 45 45 P) 89 11095 = block11095n89 := by decide +kernel
def block11006n178 := block11006n89 + (block11095n89 <<< 1982475)
theorem block11006n178eq : catRows 22275 (row 11 45 45 P) 178 11006 = block11006n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 11006 block11006n89 block11095n89 block11006n89eq block11095n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11184n89 := eval% (catRows 22275 (row 11 45 45 P) 89 11184)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11184n89eq : catRows 22275 (row 11 45 45 P) 89 11184 = block11184n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11273n89 := eval% (catRows 22275 (row 11 45 45 P) 89 11273)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11273n89eq : catRows 22275 (row 11 45 45 P) 89 11273 = block11273n89 := by decide +kernel
def block11184n178 := block11184n89 + (block11273n89 <<< 1982475)
theorem block11184n178eq : catRows 22275 (row 11 45 45 P) 178 11184 = block11184n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 11184 block11184n89 block11273n89 block11184n89eq block11273n89eq
def block11006n356 := block11006n178 + (block11184n178 <<< 3964950)
theorem block11006n356eq : catRows 22275 (row 11 45 45 P) 356 11006 = block11006n356 :=
  PivotSteps.join 22275 (row 11 45 45 P) 178 178 11006 block11006n178 block11184n178 block11006n178eq block11184n178eq
def block10651n711 := block10651n355 + (block11006n356 <<< 7907625)
theorem block10651n711eq : catRows 22275 (row 11 45 45 P) 711 10651 = block10651n711 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 356 10651 block10651n355 block11006n356 block10651n355eq block11006n356eq
def block9941n1421 := block9941n710 + (block10651n711 <<< 15815250)
theorem block9941n1421eq : catRows 22275 (row 11 45 45 P) 1421 9941 = block9941n1421 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 711 9941 block9941n710 block10651n711 block9941n710eq block10651n711eq
def block8521n2841 := block8521n1420 + (block9941n1421 <<< 31630500)
theorem block8521n2841eq : catRows 22275 (row 11 45 45 P) 2841 8521 = block8521n2841 :=
  PivotSteps.join 22275 (row 11 45 45 P) 1420 1421 8521 block8521n1420 block9941n1421 block8521n1420eq block9941n1421eq
def block5681n5681 := block5681n2840 + (block8521n2841 <<< 63261000)
theorem block5681n5681eq : catRows 22275 (row 11 45 45 P) 5681 5681 = block5681n5681 :=
  PivotSteps.join 22275 (row 11 45 45 P) 2840 2841 5681 block5681n2840 block8521n2841 block5681n2840eq block8521n2841eq
def block0n11362 := block0n5681 + (block5681n5681 <<< 126544275)
theorem block0n11362eq : catRows 22275 (row 11 45 45 P) 11362 0 = block0n11362 :=
  PivotSteps.join 22275 (row 11 45 45 P) 5681 5681 0 block0n5681 block5681n5681 block0n5681eq block5681n5681eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11362n88 := eval% (catRows 22275 (row 11 45 45 P) 88 11362)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11362n88eq : catRows 22275 (row 11 45 45 P) 88 11362 = block11362n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11450n89 := eval% (catRows 22275 (row 11 45 45 P) 89 11450)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11450n89eq : catRows 22275 (row 11 45 45 P) 89 11450 = block11450n89 := by decide +kernel
def block11362n177 := block11362n88 + (block11450n89 <<< 1960200)
theorem block11362n177eq : catRows 22275 (row 11 45 45 P) 177 11362 = block11362n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 11362 block11362n88 block11450n89 block11362n88eq block11450n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11539n89 := eval% (catRows 22275 (row 11 45 45 P) 89 11539)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11539n89eq : catRows 22275 (row 11 45 45 P) 89 11539 = block11539n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11628n89 := eval% (catRows 22275 (row 11 45 45 P) 89 11628)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11628n89eq : catRows 22275 (row 11 45 45 P) 89 11628 = block11628n89 := by decide +kernel
def block11539n178 := block11539n89 + (block11628n89 <<< 1982475)
theorem block11539n178eq : catRows 22275 (row 11 45 45 P) 178 11539 = block11539n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 11539 block11539n89 block11628n89 block11539n89eq block11628n89eq
def block11362n355 := block11362n177 + (block11539n178 <<< 3942675)
theorem block11362n355eq : catRows 22275 (row 11 45 45 P) 355 11362 = block11362n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 11362 block11362n177 block11539n178 block11362n177eq block11539n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11717n88 := eval% (catRows 22275 (row 11 45 45 P) 88 11717)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11717n88eq : catRows 22275 (row 11 45 45 P) 88 11717 = block11717n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11805n89 := eval% (catRows 22275 (row 11 45 45 P) 89 11805)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11805n89eq : catRows 22275 (row 11 45 45 P) 89 11805 = block11805n89 := by decide +kernel
def block11717n177 := block11717n88 + (block11805n89 <<< 1960200)
theorem block11717n177eq : catRows 22275 (row 11 45 45 P) 177 11717 = block11717n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 11717 block11717n88 block11805n89 block11717n88eq block11805n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11894n89 := eval% (catRows 22275 (row 11 45 45 P) 89 11894)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11894n89eq : catRows 22275 (row 11 45 45 P) 89 11894 = block11894n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11983n89 := eval% (catRows 22275 (row 11 45 45 P) 89 11983)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11983n89eq : catRows 22275 (row 11 45 45 P) 89 11983 = block11983n89 := by decide +kernel
def block11894n178 := block11894n89 + (block11983n89 <<< 1982475)
theorem block11894n178eq : catRows 22275 (row 11 45 45 P) 178 11894 = block11894n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 11894 block11894n89 block11983n89 block11894n89eq block11983n89eq
def block11717n355 := block11717n177 + (block11894n178 <<< 3942675)
theorem block11717n355eq : catRows 22275 (row 11 45 45 P) 355 11717 = block11717n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 11717 block11717n177 block11894n178 block11717n177eq block11894n178eq
def block11362n710 := block11362n355 + (block11717n355 <<< 7907625)
theorem block11362n710eq : catRows 22275 (row 11 45 45 P) 710 11362 = block11362n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 11362 block11362n355 block11717n355 block11362n355eq block11717n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12072n88 := eval% (catRows 22275 (row 11 45 45 P) 88 12072)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12072n88eq : catRows 22275 (row 11 45 45 P) 88 12072 = block12072n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12160n89 := eval% (catRows 22275 (row 11 45 45 P) 89 12160)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12160n89eq : catRows 22275 (row 11 45 45 P) 89 12160 = block12160n89 := by decide +kernel
def block12072n177 := block12072n88 + (block12160n89 <<< 1960200)
theorem block12072n177eq : catRows 22275 (row 11 45 45 P) 177 12072 = block12072n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 12072 block12072n88 block12160n89 block12072n88eq block12160n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12249n89 := eval% (catRows 22275 (row 11 45 45 P) 89 12249)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12249n89eq : catRows 22275 (row 11 45 45 P) 89 12249 = block12249n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12338n89 := eval% (catRows 22275 (row 11 45 45 P) 89 12338)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12338n89eq : catRows 22275 (row 11 45 45 P) 89 12338 = block12338n89 := by decide +kernel
def block12249n178 := block12249n89 + (block12338n89 <<< 1982475)
theorem block12249n178eq : catRows 22275 (row 11 45 45 P) 178 12249 = block12249n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 12249 block12249n89 block12338n89 block12249n89eq block12338n89eq
def block12072n355 := block12072n177 + (block12249n178 <<< 3942675)
theorem block12072n355eq : catRows 22275 (row 11 45 45 P) 355 12072 = block12072n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 12072 block12072n177 block12249n178 block12072n177eq block12249n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12427n88 := eval% (catRows 22275 (row 11 45 45 P) 88 12427)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12427n88eq : catRows 22275 (row 11 45 45 P) 88 12427 = block12427n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12515n89 := eval% (catRows 22275 (row 11 45 45 P) 89 12515)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12515n89eq : catRows 22275 (row 11 45 45 P) 89 12515 = block12515n89 := by decide +kernel
def block12427n177 := block12427n88 + (block12515n89 <<< 1960200)
theorem block12427n177eq : catRows 22275 (row 11 45 45 P) 177 12427 = block12427n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 12427 block12427n88 block12515n89 block12427n88eq block12515n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12604n89 := eval% (catRows 22275 (row 11 45 45 P) 89 12604)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12604n89eq : catRows 22275 (row 11 45 45 P) 89 12604 = block12604n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12693n89 := eval% (catRows 22275 (row 11 45 45 P) 89 12693)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12693n89eq : catRows 22275 (row 11 45 45 P) 89 12693 = block12693n89 := by decide +kernel
def block12604n178 := block12604n89 + (block12693n89 <<< 1982475)
theorem block12604n178eq : catRows 22275 (row 11 45 45 P) 178 12604 = block12604n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 12604 block12604n89 block12693n89 block12604n89eq block12693n89eq
def block12427n355 := block12427n177 + (block12604n178 <<< 3942675)
theorem block12427n355eq : catRows 22275 (row 11 45 45 P) 355 12427 = block12427n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 12427 block12427n177 block12604n178 block12427n177eq block12604n178eq
def block12072n710 := block12072n355 + (block12427n355 <<< 7907625)
theorem block12072n710eq : catRows 22275 (row 11 45 45 P) 710 12072 = block12072n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 12072 block12072n355 block12427n355 block12072n355eq block12427n355eq
def block11362n1420 := block11362n710 + (block12072n710 <<< 15815250)
theorem block11362n1420eq : catRows 22275 (row 11 45 45 P) 1420 11362 = block11362n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 11362 block11362n710 block12072n710 block11362n710eq block12072n710eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12782n88 := eval% (catRows 22275 (row 11 45 45 P) 88 12782)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12782n88eq : catRows 22275 (row 11 45 45 P) 88 12782 = block12782n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12870n89 := eval% (catRows 22275 (row 11 45 45 P) 89 12870)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12870n89eq : catRows 22275 (row 11 45 45 P) 89 12870 = block12870n89 := by decide +kernel
def block12782n177 := block12782n88 + (block12870n89 <<< 1960200)
theorem block12782n177eq : catRows 22275 (row 11 45 45 P) 177 12782 = block12782n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 12782 block12782n88 block12870n89 block12782n88eq block12870n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12959n89 := eval% (catRows 22275 (row 11 45 45 P) 89 12959)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12959n89eq : catRows 22275 (row 11 45 45 P) 89 12959 = block12959n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13048n89 := eval% (catRows 22275 (row 11 45 45 P) 89 13048)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13048n89eq : catRows 22275 (row 11 45 45 P) 89 13048 = block13048n89 := by decide +kernel
def block12959n178 := block12959n89 + (block13048n89 <<< 1982475)
theorem block12959n178eq : catRows 22275 (row 11 45 45 P) 178 12959 = block12959n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 12959 block12959n89 block13048n89 block12959n89eq block13048n89eq
def block12782n355 := block12782n177 + (block12959n178 <<< 3942675)
theorem block12782n355eq : catRows 22275 (row 11 45 45 P) 355 12782 = block12782n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 12782 block12782n177 block12959n178 block12782n177eq block12959n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13137n88 := eval% (catRows 22275 (row 11 45 45 P) 88 13137)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13137n88eq : catRows 22275 (row 11 45 45 P) 88 13137 = block13137n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13225n89 := eval% (catRows 22275 (row 11 45 45 P) 89 13225)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13225n89eq : catRows 22275 (row 11 45 45 P) 89 13225 = block13225n89 := by decide +kernel
def block13137n177 := block13137n88 + (block13225n89 <<< 1960200)
theorem block13137n177eq : catRows 22275 (row 11 45 45 P) 177 13137 = block13137n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 13137 block13137n88 block13225n89 block13137n88eq block13225n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13314n89 := eval% (catRows 22275 (row 11 45 45 P) 89 13314)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13314n89eq : catRows 22275 (row 11 45 45 P) 89 13314 = block13314n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13403n89 := eval% (catRows 22275 (row 11 45 45 P) 89 13403)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13403n89eq : catRows 22275 (row 11 45 45 P) 89 13403 = block13403n89 := by decide +kernel
def block13314n178 := block13314n89 + (block13403n89 <<< 1982475)
theorem block13314n178eq : catRows 22275 (row 11 45 45 P) 178 13314 = block13314n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 13314 block13314n89 block13403n89 block13314n89eq block13403n89eq
def block13137n355 := block13137n177 + (block13314n178 <<< 3942675)
theorem block13137n355eq : catRows 22275 (row 11 45 45 P) 355 13137 = block13137n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 13137 block13137n177 block13314n178 block13137n177eq block13314n178eq
def block12782n710 := block12782n355 + (block13137n355 <<< 7907625)
theorem block12782n710eq : catRows 22275 (row 11 45 45 P) 710 12782 = block12782n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 12782 block12782n355 block13137n355 block12782n355eq block13137n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13492n88 := eval% (catRows 22275 (row 11 45 45 P) 88 13492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13492n88eq : catRows 22275 (row 11 45 45 P) 88 13492 = block13492n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13580n89 := eval% (catRows 22275 (row 11 45 45 P) 89 13580)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13580n89eq : catRows 22275 (row 11 45 45 P) 89 13580 = block13580n89 := by decide +kernel
def block13492n177 := block13492n88 + (block13580n89 <<< 1960200)
theorem block13492n177eq : catRows 22275 (row 11 45 45 P) 177 13492 = block13492n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 13492 block13492n88 block13580n89 block13492n88eq block13580n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13669n89 := eval% (catRows 22275 (row 11 45 45 P) 89 13669)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13669n89eq : catRows 22275 (row 11 45 45 P) 89 13669 = block13669n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13758n89 := eval% (catRows 22275 (row 11 45 45 P) 89 13758)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13758n89eq : catRows 22275 (row 11 45 45 P) 89 13758 = block13758n89 := by decide +kernel
def block13669n178 := block13669n89 + (block13758n89 <<< 1982475)
theorem block13669n178eq : catRows 22275 (row 11 45 45 P) 178 13669 = block13669n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 13669 block13669n89 block13758n89 block13669n89eq block13758n89eq
def block13492n355 := block13492n177 + (block13669n178 <<< 3942675)
theorem block13492n355eq : catRows 22275 (row 11 45 45 P) 355 13492 = block13492n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 13492 block13492n177 block13669n178 block13492n177eq block13669n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13847n88 := eval% (catRows 22275 (row 11 45 45 P) 88 13847)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13847n88eq : catRows 22275 (row 11 45 45 P) 88 13847 = block13847n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13935n89 := eval% (catRows 22275 (row 11 45 45 P) 89 13935)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13935n89eq : catRows 22275 (row 11 45 45 P) 89 13935 = block13935n89 := by decide +kernel
def block13847n177 := block13847n88 + (block13935n89 <<< 1960200)
theorem block13847n177eq : catRows 22275 (row 11 45 45 P) 177 13847 = block13847n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 13847 block13847n88 block13935n89 block13847n88eq block13935n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14024n89 := eval% (catRows 22275 (row 11 45 45 P) 89 14024)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14024n89eq : catRows 22275 (row 11 45 45 P) 89 14024 = block14024n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14113n89 := eval% (catRows 22275 (row 11 45 45 P) 89 14113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14113n89eq : catRows 22275 (row 11 45 45 P) 89 14113 = block14113n89 := by decide +kernel
def block14024n178 := block14024n89 + (block14113n89 <<< 1982475)
theorem block14024n178eq : catRows 22275 (row 11 45 45 P) 178 14024 = block14024n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 14024 block14024n89 block14113n89 block14024n89eq block14113n89eq
def block13847n355 := block13847n177 + (block14024n178 <<< 3942675)
theorem block13847n355eq : catRows 22275 (row 11 45 45 P) 355 13847 = block13847n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 13847 block13847n177 block14024n178 block13847n177eq block14024n178eq
def block13492n710 := block13492n355 + (block13847n355 <<< 7907625)
theorem block13492n710eq : catRows 22275 (row 11 45 45 P) 710 13492 = block13492n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 13492 block13492n355 block13847n355 block13492n355eq block13847n355eq
def block12782n1420 := block12782n710 + (block13492n710 <<< 15815250)
theorem block12782n1420eq : catRows 22275 (row 11 45 45 P) 1420 12782 = block12782n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 12782 block12782n710 block13492n710 block12782n710eq block13492n710eq
def block11362n2840 := block11362n1420 + (block12782n1420 <<< 31630500)
theorem block11362n2840eq : catRows 22275 (row 11 45 45 P) 2840 11362 = block11362n2840 :=
  PivotSteps.join 22275 (row 11 45 45 P) 1420 1420 11362 block11362n1420 block12782n1420 block11362n1420eq block12782n1420eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14202n88 := eval% (catRows 22275 (row 11 45 45 P) 88 14202)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14202n88eq : catRows 22275 (row 11 45 45 P) 88 14202 = block14202n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14290n89 := eval% (catRows 22275 (row 11 45 45 P) 89 14290)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14290n89eq : catRows 22275 (row 11 45 45 P) 89 14290 = block14290n89 := by decide +kernel
def block14202n177 := block14202n88 + (block14290n89 <<< 1960200)
theorem block14202n177eq : catRows 22275 (row 11 45 45 P) 177 14202 = block14202n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 14202 block14202n88 block14290n89 block14202n88eq block14290n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14379n89 := eval% (catRows 22275 (row 11 45 45 P) 89 14379)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14379n89eq : catRows 22275 (row 11 45 45 P) 89 14379 = block14379n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14468n89 := eval% (catRows 22275 (row 11 45 45 P) 89 14468)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14468n89eq : catRows 22275 (row 11 45 45 P) 89 14468 = block14468n89 := by decide +kernel
def block14379n178 := block14379n89 + (block14468n89 <<< 1982475)
theorem block14379n178eq : catRows 22275 (row 11 45 45 P) 178 14379 = block14379n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 14379 block14379n89 block14468n89 block14379n89eq block14468n89eq
def block14202n355 := block14202n177 + (block14379n178 <<< 3942675)
theorem block14202n355eq : catRows 22275 (row 11 45 45 P) 355 14202 = block14202n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 14202 block14202n177 block14379n178 block14202n177eq block14379n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14557n88 := eval% (catRows 22275 (row 11 45 45 P) 88 14557)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14557n88eq : catRows 22275 (row 11 45 45 P) 88 14557 = block14557n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14645n89 := eval% (catRows 22275 (row 11 45 45 P) 89 14645)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14645n89eq : catRows 22275 (row 11 45 45 P) 89 14645 = block14645n89 := by decide +kernel
def block14557n177 := block14557n88 + (block14645n89 <<< 1960200)
theorem block14557n177eq : catRows 22275 (row 11 45 45 P) 177 14557 = block14557n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 14557 block14557n88 block14645n89 block14557n88eq block14645n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14734n89 := eval% (catRows 22275 (row 11 45 45 P) 89 14734)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14734n89eq : catRows 22275 (row 11 45 45 P) 89 14734 = block14734n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14823n89 := eval% (catRows 22275 (row 11 45 45 P) 89 14823)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14823n89eq : catRows 22275 (row 11 45 45 P) 89 14823 = block14823n89 := by decide +kernel
def block14734n178 := block14734n89 + (block14823n89 <<< 1982475)
theorem block14734n178eq : catRows 22275 (row 11 45 45 P) 178 14734 = block14734n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 14734 block14734n89 block14823n89 block14734n89eq block14823n89eq
def block14557n355 := block14557n177 + (block14734n178 <<< 3942675)
theorem block14557n355eq : catRows 22275 (row 11 45 45 P) 355 14557 = block14557n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 14557 block14557n177 block14734n178 block14557n177eq block14734n178eq
def block14202n710 := block14202n355 + (block14557n355 <<< 7907625)
theorem block14202n710eq : catRows 22275 (row 11 45 45 P) 710 14202 = block14202n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 14202 block14202n355 block14557n355 block14202n355eq block14557n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14912n88 := eval% (catRows 22275 (row 11 45 45 P) 88 14912)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14912n88eq : catRows 22275 (row 11 45 45 P) 88 14912 = block14912n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15000n89 := eval% (catRows 22275 (row 11 45 45 P) 89 15000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15000n89eq : catRows 22275 (row 11 45 45 P) 89 15000 = block15000n89 := by decide +kernel
def block14912n177 := block14912n88 + (block15000n89 <<< 1960200)
theorem block14912n177eq : catRows 22275 (row 11 45 45 P) 177 14912 = block14912n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 14912 block14912n88 block15000n89 block14912n88eq block15000n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15089n89 := eval% (catRows 22275 (row 11 45 45 P) 89 15089)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15089n89eq : catRows 22275 (row 11 45 45 P) 89 15089 = block15089n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15178n89 := eval% (catRows 22275 (row 11 45 45 P) 89 15178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15178n89eq : catRows 22275 (row 11 45 45 P) 89 15178 = block15178n89 := by decide +kernel
def block15089n178 := block15089n89 + (block15178n89 <<< 1982475)
theorem block15089n178eq : catRows 22275 (row 11 45 45 P) 178 15089 = block15089n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 15089 block15089n89 block15178n89 block15089n89eq block15178n89eq
def block14912n355 := block14912n177 + (block15089n178 <<< 3942675)
theorem block14912n355eq : catRows 22275 (row 11 45 45 P) 355 14912 = block14912n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 14912 block14912n177 block15089n178 block14912n177eq block15089n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15267n88 := eval% (catRows 22275 (row 11 45 45 P) 88 15267)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15267n88eq : catRows 22275 (row 11 45 45 P) 88 15267 = block15267n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15355n89 := eval% (catRows 22275 (row 11 45 45 P) 89 15355)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15355n89eq : catRows 22275 (row 11 45 45 P) 89 15355 = block15355n89 := by decide +kernel
def block15267n177 := block15267n88 + (block15355n89 <<< 1960200)
theorem block15267n177eq : catRows 22275 (row 11 45 45 P) 177 15267 = block15267n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 15267 block15267n88 block15355n89 block15267n88eq block15355n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15444n89 := eval% (catRows 22275 (row 11 45 45 P) 89 15444)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15444n89eq : catRows 22275 (row 11 45 45 P) 89 15444 = block15444n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15533n89 := eval% (catRows 22275 (row 11 45 45 P) 89 15533)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15533n89eq : catRows 22275 (row 11 45 45 P) 89 15533 = block15533n89 := by decide +kernel
def block15444n178 := block15444n89 + (block15533n89 <<< 1982475)
theorem block15444n178eq : catRows 22275 (row 11 45 45 P) 178 15444 = block15444n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 15444 block15444n89 block15533n89 block15444n89eq block15533n89eq
def block15267n355 := block15267n177 + (block15444n178 <<< 3942675)
theorem block15267n355eq : catRows 22275 (row 11 45 45 P) 355 15267 = block15267n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 15267 block15267n177 block15444n178 block15267n177eq block15444n178eq
def block14912n710 := block14912n355 + (block15267n355 <<< 7907625)
theorem block14912n710eq : catRows 22275 (row 11 45 45 P) 710 14912 = block14912n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 14912 block14912n355 block15267n355 block14912n355eq block15267n355eq
def block14202n1420 := block14202n710 + (block14912n710 <<< 15815250)
theorem block14202n1420eq : catRows 22275 (row 11 45 45 P) 1420 14202 = block14202n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 14202 block14202n710 block14912n710 block14202n710eq block14912n710eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15622n88 := eval% (catRows 22275 (row 11 45 45 P) 88 15622)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15622n88eq : catRows 22275 (row 11 45 45 P) 88 15622 = block15622n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15710n89 := eval% (catRows 22275 (row 11 45 45 P) 89 15710)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15710n89eq : catRows 22275 (row 11 45 45 P) 89 15710 = block15710n89 := by decide +kernel
def block15622n177 := block15622n88 + (block15710n89 <<< 1960200)
theorem block15622n177eq : catRows 22275 (row 11 45 45 P) 177 15622 = block15622n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 15622 block15622n88 block15710n89 block15622n88eq block15710n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15799n89 := eval% (catRows 22275 (row 11 45 45 P) 89 15799)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15799n89eq : catRows 22275 (row 11 45 45 P) 89 15799 = block15799n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15888n89 := eval% (catRows 22275 (row 11 45 45 P) 89 15888)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15888n89eq : catRows 22275 (row 11 45 45 P) 89 15888 = block15888n89 := by decide +kernel
def block15799n178 := block15799n89 + (block15888n89 <<< 1982475)
theorem block15799n178eq : catRows 22275 (row 11 45 45 P) 178 15799 = block15799n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 15799 block15799n89 block15888n89 block15799n89eq block15888n89eq
def block15622n355 := block15622n177 + (block15799n178 <<< 3942675)
theorem block15622n355eq : catRows 22275 (row 11 45 45 P) 355 15622 = block15622n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 15622 block15622n177 block15799n178 block15622n177eq block15799n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15977n88 := eval% (catRows 22275 (row 11 45 45 P) 88 15977)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15977n88eq : catRows 22275 (row 11 45 45 P) 88 15977 = block15977n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16065n89 := eval% (catRows 22275 (row 11 45 45 P) 89 16065)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16065n89eq : catRows 22275 (row 11 45 45 P) 89 16065 = block16065n89 := by decide +kernel
def block15977n177 := block15977n88 + (block16065n89 <<< 1960200)
theorem block15977n177eq : catRows 22275 (row 11 45 45 P) 177 15977 = block15977n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 15977 block15977n88 block16065n89 block15977n88eq block16065n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16154n89 := eval% (catRows 22275 (row 11 45 45 P) 89 16154)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16154n89eq : catRows 22275 (row 11 45 45 P) 89 16154 = block16154n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16243n89 := eval% (catRows 22275 (row 11 45 45 P) 89 16243)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16243n89eq : catRows 22275 (row 11 45 45 P) 89 16243 = block16243n89 := by decide +kernel
def block16154n178 := block16154n89 + (block16243n89 <<< 1982475)
theorem block16154n178eq : catRows 22275 (row 11 45 45 P) 178 16154 = block16154n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 16154 block16154n89 block16243n89 block16154n89eq block16243n89eq
def block15977n355 := block15977n177 + (block16154n178 <<< 3942675)
theorem block15977n355eq : catRows 22275 (row 11 45 45 P) 355 15977 = block15977n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 15977 block15977n177 block16154n178 block15977n177eq block16154n178eq
def block15622n710 := block15622n355 + (block15977n355 <<< 7907625)
theorem block15622n710eq : catRows 22275 (row 11 45 45 P) 710 15622 = block15622n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 15622 block15622n355 block15977n355 block15622n355eq block15977n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16332n88 := eval% (catRows 22275 (row 11 45 45 P) 88 16332)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16332n88eq : catRows 22275 (row 11 45 45 P) 88 16332 = block16332n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16420n89 := eval% (catRows 22275 (row 11 45 45 P) 89 16420)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16420n89eq : catRows 22275 (row 11 45 45 P) 89 16420 = block16420n89 := by decide +kernel
def block16332n177 := block16332n88 + (block16420n89 <<< 1960200)
theorem block16332n177eq : catRows 22275 (row 11 45 45 P) 177 16332 = block16332n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 16332 block16332n88 block16420n89 block16332n88eq block16420n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16509n89 := eval% (catRows 22275 (row 11 45 45 P) 89 16509)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16509n89eq : catRows 22275 (row 11 45 45 P) 89 16509 = block16509n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16598n89 := eval% (catRows 22275 (row 11 45 45 P) 89 16598)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16598n89eq : catRows 22275 (row 11 45 45 P) 89 16598 = block16598n89 := by decide +kernel
def block16509n178 := block16509n89 + (block16598n89 <<< 1982475)
theorem block16509n178eq : catRows 22275 (row 11 45 45 P) 178 16509 = block16509n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 16509 block16509n89 block16598n89 block16509n89eq block16598n89eq
def block16332n355 := block16332n177 + (block16509n178 <<< 3942675)
theorem block16332n355eq : catRows 22275 (row 11 45 45 P) 355 16332 = block16332n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 16332 block16332n177 block16509n178 block16332n177eq block16509n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16687n89 := eval% (catRows 22275 (row 11 45 45 P) 89 16687)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16687n89eq : catRows 22275 (row 11 45 45 P) 89 16687 = block16687n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16776n89 := eval% (catRows 22275 (row 11 45 45 P) 89 16776)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16776n89eq : catRows 22275 (row 11 45 45 P) 89 16776 = block16776n89 := by decide +kernel
def block16687n178 := block16687n89 + (block16776n89 <<< 1982475)
theorem block16687n178eq : catRows 22275 (row 11 45 45 P) 178 16687 = block16687n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 16687 block16687n89 block16776n89 block16687n89eq block16776n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16865n89 := eval% (catRows 22275 (row 11 45 45 P) 89 16865)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16865n89eq : catRows 22275 (row 11 45 45 P) 89 16865 = block16865n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16954n89 := eval% (catRows 22275 (row 11 45 45 P) 89 16954)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16954n89eq : catRows 22275 (row 11 45 45 P) 89 16954 = block16954n89 := by decide +kernel
def block16865n178 := block16865n89 + (block16954n89 <<< 1982475)
theorem block16865n178eq : catRows 22275 (row 11 45 45 P) 178 16865 = block16865n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 16865 block16865n89 block16954n89 block16865n89eq block16954n89eq
def block16687n356 := block16687n178 + (block16865n178 <<< 3964950)
theorem block16687n356eq : catRows 22275 (row 11 45 45 P) 356 16687 = block16687n356 :=
  PivotSteps.join 22275 (row 11 45 45 P) 178 178 16687 block16687n178 block16865n178 block16687n178eq block16865n178eq
def block16332n711 := block16332n355 + (block16687n356 <<< 7907625)
theorem block16332n711eq : catRows 22275 (row 11 45 45 P) 711 16332 = block16332n711 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 356 16332 block16332n355 block16687n356 block16332n355eq block16687n356eq
def block15622n1421 := block15622n710 + (block16332n711 <<< 15815250)
theorem block15622n1421eq : catRows 22275 (row 11 45 45 P) 1421 15622 = block15622n1421 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 711 15622 block15622n710 block16332n711 block15622n710eq block16332n711eq
def block14202n2841 := block14202n1420 + (block15622n1421 <<< 31630500)
theorem block14202n2841eq : catRows 22275 (row 11 45 45 P) 2841 14202 = block14202n2841 :=
  PivotSteps.join 22275 (row 11 45 45 P) 1420 1421 14202 block14202n1420 block15622n1421 block14202n1420eq block15622n1421eq
def block11362n5681 := block11362n2840 + (block14202n2841 <<< 63261000)
theorem block11362n5681eq : catRows 22275 (row 11 45 45 P) 5681 11362 = block11362n5681 :=
  PivotSteps.join 22275 (row 11 45 45 P) 2840 2841 11362 block11362n2840 block14202n2841 block11362n2840eq block14202n2841eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17043n88 := eval% (catRows 22275 (row 11 45 45 P) 88 17043)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17043n88eq : catRows 22275 (row 11 45 45 P) 88 17043 = block17043n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17131n89 := eval% (catRows 22275 (row 11 45 45 P) 89 17131)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17131n89eq : catRows 22275 (row 11 45 45 P) 89 17131 = block17131n89 := by decide +kernel
def block17043n177 := block17043n88 + (block17131n89 <<< 1960200)
theorem block17043n177eq : catRows 22275 (row 11 45 45 P) 177 17043 = block17043n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 17043 block17043n88 block17131n89 block17043n88eq block17131n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17220n89 := eval% (catRows 22275 (row 11 45 45 P) 89 17220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17220n89eq : catRows 22275 (row 11 45 45 P) 89 17220 = block17220n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17309n89 := eval% (catRows 22275 (row 11 45 45 P) 89 17309)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17309n89eq : catRows 22275 (row 11 45 45 P) 89 17309 = block17309n89 := by decide +kernel
def block17220n178 := block17220n89 + (block17309n89 <<< 1982475)
theorem block17220n178eq : catRows 22275 (row 11 45 45 P) 178 17220 = block17220n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 17220 block17220n89 block17309n89 block17220n89eq block17309n89eq
def block17043n355 := block17043n177 + (block17220n178 <<< 3942675)
theorem block17043n355eq : catRows 22275 (row 11 45 45 P) 355 17043 = block17043n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 17043 block17043n177 block17220n178 block17043n177eq block17220n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17398n88 := eval% (catRows 22275 (row 11 45 45 P) 88 17398)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17398n88eq : catRows 22275 (row 11 45 45 P) 88 17398 = block17398n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17486n89 := eval% (catRows 22275 (row 11 45 45 P) 89 17486)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17486n89eq : catRows 22275 (row 11 45 45 P) 89 17486 = block17486n89 := by decide +kernel
def block17398n177 := block17398n88 + (block17486n89 <<< 1960200)
theorem block17398n177eq : catRows 22275 (row 11 45 45 P) 177 17398 = block17398n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 17398 block17398n88 block17486n89 block17398n88eq block17486n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17575n89 := eval% (catRows 22275 (row 11 45 45 P) 89 17575)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17575n89eq : catRows 22275 (row 11 45 45 P) 89 17575 = block17575n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17664n89 := eval% (catRows 22275 (row 11 45 45 P) 89 17664)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17664n89eq : catRows 22275 (row 11 45 45 P) 89 17664 = block17664n89 := by decide +kernel
def block17575n178 := block17575n89 + (block17664n89 <<< 1982475)
theorem block17575n178eq : catRows 22275 (row 11 45 45 P) 178 17575 = block17575n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 17575 block17575n89 block17664n89 block17575n89eq block17664n89eq
def block17398n355 := block17398n177 + (block17575n178 <<< 3942675)
theorem block17398n355eq : catRows 22275 (row 11 45 45 P) 355 17398 = block17398n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 17398 block17398n177 block17575n178 block17398n177eq block17575n178eq
def block17043n710 := block17043n355 + (block17398n355 <<< 7907625)
theorem block17043n710eq : catRows 22275 (row 11 45 45 P) 710 17043 = block17043n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 17043 block17043n355 block17398n355 block17043n355eq block17398n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17753n88 := eval% (catRows 22275 (row 11 45 45 P) 88 17753)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17753n88eq : catRows 22275 (row 11 45 45 P) 88 17753 = block17753n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17841n89 := eval% (catRows 22275 (row 11 45 45 P) 89 17841)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17841n89eq : catRows 22275 (row 11 45 45 P) 89 17841 = block17841n89 := by decide +kernel
def block17753n177 := block17753n88 + (block17841n89 <<< 1960200)
theorem block17753n177eq : catRows 22275 (row 11 45 45 P) 177 17753 = block17753n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 17753 block17753n88 block17841n89 block17753n88eq block17841n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17930n89 := eval% (catRows 22275 (row 11 45 45 P) 89 17930)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17930n89eq : catRows 22275 (row 11 45 45 P) 89 17930 = block17930n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18019n89 := eval% (catRows 22275 (row 11 45 45 P) 89 18019)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18019n89eq : catRows 22275 (row 11 45 45 P) 89 18019 = block18019n89 := by decide +kernel
def block17930n178 := block17930n89 + (block18019n89 <<< 1982475)
theorem block17930n178eq : catRows 22275 (row 11 45 45 P) 178 17930 = block17930n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 17930 block17930n89 block18019n89 block17930n89eq block18019n89eq
def block17753n355 := block17753n177 + (block17930n178 <<< 3942675)
theorem block17753n355eq : catRows 22275 (row 11 45 45 P) 355 17753 = block17753n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 17753 block17753n177 block17930n178 block17753n177eq block17930n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18108n88 := eval% (catRows 22275 (row 11 45 45 P) 88 18108)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18108n88eq : catRows 22275 (row 11 45 45 P) 88 18108 = block18108n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18196n89 := eval% (catRows 22275 (row 11 45 45 P) 89 18196)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18196n89eq : catRows 22275 (row 11 45 45 P) 89 18196 = block18196n89 := by decide +kernel
def block18108n177 := block18108n88 + (block18196n89 <<< 1960200)
theorem block18108n177eq : catRows 22275 (row 11 45 45 P) 177 18108 = block18108n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 18108 block18108n88 block18196n89 block18108n88eq block18196n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18285n89 := eval% (catRows 22275 (row 11 45 45 P) 89 18285)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18285n89eq : catRows 22275 (row 11 45 45 P) 89 18285 = block18285n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18374n89 := eval% (catRows 22275 (row 11 45 45 P) 89 18374)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18374n89eq : catRows 22275 (row 11 45 45 P) 89 18374 = block18374n89 := by decide +kernel
def block18285n178 := block18285n89 + (block18374n89 <<< 1982475)
theorem block18285n178eq : catRows 22275 (row 11 45 45 P) 178 18285 = block18285n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 18285 block18285n89 block18374n89 block18285n89eq block18374n89eq
def block18108n355 := block18108n177 + (block18285n178 <<< 3942675)
theorem block18108n355eq : catRows 22275 (row 11 45 45 P) 355 18108 = block18108n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 18108 block18108n177 block18285n178 block18108n177eq block18285n178eq
def block17753n710 := block17753n355 + (block18108n355 <<< 7907625)
theorem block17753n710eq : catRows 22275 (row 11 45 45 P) 710 17753 = block17753n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 17753 block17753n355 block18108n355 block17753n355eq block18108n355eq
def block17043n1420 := block17043n710 + (block17753n710 <<< 15815250)
theorem block17043n1420eq : catRows 22275 (row 11 45 45 P) 1420 17043 = block17043n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 17043 block17043n710 block17753n710 block17043n710eq block17753n710eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18463n88 := eval% (catRows 22275 (row 11 45 45 P) 88 18463)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18463n88eq : catRows 22275 (row 11 45 45 P) 88 18463 = block18463n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18551n89 := eval% (catRows 22275 (row 11 45 45 P) 89 18551)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18551n89eq : catRows 22275 (row 11 45 45 P) 89 18551 = block18551n89 := by decide +kernel
def block18463n177 := block18463n88 + (block18551n89 <<< 1960200)
theorem block18463n177eq : catRows 22275 (row 11 45 45 P) 177 18463 = block18463n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 18463 block18463n88 block18551n89 block18463n88eq block18551n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18640n89 := eval% (catRows 22275 (row 11 45 45 P) 89 18640)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18640n89eq : catRows 22275 (row 11 45 45 P) 89 18640 = block18640n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18729n89 := eval% (catRows 22275 (row 11 45 45 P) 89 18729)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18729n89eq : catRows 22275 (row 11 45 45 P) 89 18729 = block18729n89 := by decide +kernel
def block18640n178 := block18640n89 + (block18729n89 <<< 1982475)
theorem block18640n178eq : catRows 22275 (row 11 45 45 P) 178 18640 = block18640n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 18640 block18640n89 block18729n89 block18640n89eq block18729n89eq
def block18463n355 := block18463n177 + (block18640n178 <<< 3942675)
theorem block18463n355eq : catRows 22275 (row 11 45 45 P) 355 18463 = block18463n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 18463 block18463n177 block18640n178 block18463n177eq block18640n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18818n88 := eval% (catRows 22275 (row 11 45 45 P) 88 18818)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18818n88eq : catRows 22275 (row 11 45 45 P) 88 18818 = block18818n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18906n89 := eval% (catRows 22275 (row 11 45 45 P) 89 18906)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18906n89eq : catRows 22275 (row 11 45 45 P) 89 18906 = block18906n89 := by decide +kernel
def block18818n177 := block18818n88 + (block18906n89 <<< 1960200)
theorem block18818n177eq : catRows 22275 (row 11 45 45 P) 177 18818 = block18818n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 18818 block18818n88 block18906n89 block18818n88eq block18906n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18995n89 := eval% (catRows 22275 (row 11 45 45 P) 89 18995)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18995n89eq : catRows 22275 (row 11 45 45 P) 89 18995 = block18995n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19084n89 := eval% (catRows 22275 (row 11 45 45 P) 89 19084)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19084n89eq : catRows 22275 (row 11 45 45 P) 89 19084 = block19084n89 := by decide +kernel
def block18995n178 := block18995n89 + (block19084n89 <<< 1982475)
theorem block18995n178eq : catRows 22275 (row 11 45 45 P) 178 18995 = block18995n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 18995 block18995n89 block19084n89 block18995n89eq block19084n89eq
def block18818n355 := block18818n177 + (block18995n178 <<< 3942675)
theorem block18818n355eq : catRows 22275 (row 11 45 45 P) 355 18818 = block18818n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 18818 block18818n177 block18995n178 block18818n177eq block18995n178eq
def block18463n710 := block18463n355 + (block18818n355 <<< 7907625)
theorem block18463n710eq : catRows 22275 (row 11 45 45 P) 710 18463 = block18463n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 18463 block18463n355 block18818n355 block18463n355eq block18818n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19173n88 := eval% (catRows 22275 (row 11 45 45 P) 88 19173)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19173n88eq : catRows 22275 (row 11 45 45 P) 88 19173 = block19173n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19261n89 := eval% (catRows 22275 (row 11 45 45 P) 89 19261)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19261n89eq : catRows 22275 (row 11 45 45 P) 89 19261 = block19261n89 := by decide +kernel
def block19173n177 := block19173n88 + (block19261n89 <<< 1960200)
theorem block19173n177eq : catRows 22275 (row 11 45 45 P) 177 19173 = block19173n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 19173 block19173n88 block19261n89 block19173n88eq block19261n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19350n89 := eval% (catRows 22275 (row 11 45 45 P) 89 19350)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19350n89eq : catRows 22275 (row 11 45 45 P) 89 19350 = block19350n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19439n89 := eval% (catRows 22275 (row 11 45 45 P) 89 19439)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19439n89eq : catRows 22275 (row 11 45 45 P) 89 19439 = block19439n89 := by decide +kernel
def block19350n178 := block19350n89 + (block19439n89 <<< 1982475)
theorem block19350n178eq : catRows 22275 (row 11 45 45 P) 178 19350 = block19350n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 19350 block19350n89 block19439n89 block19350n89eq block19439n89eq
def block19173n355 := block19173n177 + (block19350n178 <<< 3942675)
theorem block19173n355eq : catRows 22275 (row 11 45 45 P) 355 19173 = block19173n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 19173 block19173n177 block19350n178 block19173n177eq block19350n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19528n89 := eval% (catRows 22275 (row 11 45 45 P) 89 19528)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19528n89eq : catRows 22275 (row 11 45 45 P) 89 19528 = block19528n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19617n89 := eval% (catRows 22275 (row 11 45 45 P) 89 19617)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19617n89eq : catRows 22275 (row 11 45 45 P) 89 19617 = block19617n89 := by decide +kernel
def block19528n178 := block19528n89 + (block19617n89 <<< 1982475)
theorem block19528n178eq : catRows 22275 (row 11 45 45 P) 178 19528 = block19528n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 19528 block19528n89 block19617n89 block19528n89eq block19617n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19706n89 := eval% (catRows 22275 (row 11 45 45 P) 89 19706)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19706n89eq : catRows 22275 (row 11 45 45 P) 89 19706 = block19706n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19795n89 := eval% (catRows 22275 (row 11 45 45 P) 89 19795)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19795n89eq : catRows 22275 (row 11 45 45 P) 89 19795 = block19795n89 := by decide +kernel
def block19706n178 := block19706n89 + (block19795n89 <<< 1982475)
theorem block19706n178eq : catRows 22275 (row 11 45 45 P) 178 19706 = block19706n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 19706 block19706n89 block19795n89 block19706n89eq block19795n89eq
def block19528n356 := block19528n178 + (block19706n178 <<< 3964950)
theorem block19528n356eq : catRows 22275 (row 11 45 45 P) 356 19528 = block19528n356 :=
  PivotSteps.join 22275 (row 11 45 45 P) 178 178 19528 block19528n178 block19706n178 block19528n178eq block19706n178eq
def block19173n711 := block19173n355 + (block19528n356 <<< 7907625)
theorem block19173n711eq : catRows 22275 (row 11 45 45 P) 711 19173 = block19173n711 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 356 19173 block19173n355 block19528n356 block19173n355eq block19528n356eq
def block18463n1421 := block18463n710 + (block19173n711 <<< 15815250)
theorem block18463n1421eq : catRows 22275 (row 11 45 45 P) 1421 18463 = block18463n1421 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 711 18463 block18463n710 block19173n711 block18463n710eq block19173n711eq
def block17043n2841 := block17043n1420 + (block18463n1421 <<< 31630500)
theorem block17043n2841eq : catRows 22275 (row 11 45 45 P) 2841 17043 = block17043n2841 :=
  PivotSteps.join 22275 (row 11 45 45 P) 1420 1421 17043 block17043n1420 block18463n1421 block17043n1420eq block18463n1421eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19884n88 := eval% (catRows 22275 (row 11 45 45 P) 88 19884)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19884n88eq : catRows 22275 (row 11 45 45 P) 88 19884 = block19884n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19972n89 := eval% (catRows 22275 (row 11 45 45 P) 89 19972)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19972n89eq : catRows 22275 (row 11 45 45 P) 89 19972 = block19972n89 := by decide +kernel
def block19884n177 := block19884n88 + (block19972n89 <<< 1960200)
theorem block19884n177eq : catRows 22275 (row 11 45 45 P) 177 19884 = block19884n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 19884 block19884n88 block19972n89 block19884n88eq block19972n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20061n89 := eval% (catRows 22275 (row 11 45 45 P) 89 20061)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20061n89eq : catRows 22275 (row 11 45 45 P) 89 20061 = block20061n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20150n89 := eval% (catRows 22275 (row 11 45 45 P) 89 20150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20150n89eq : catRows 22275 (row 11 45 45 P) 89 20150 = block20150n89 := by decide +kernel
def block20061n178 := block20061n89 + (block20150n89 <<< 1982475)
theorem block20061n178eq : catRows 22275 (row 11 45 45 P) 178 20061 = block20061n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 20061 block20061n89 block20150n89 block20061n89eq block20150n89eq
def block19884n355 := block19884n177 + (block20061n178 <<< 3942675)
theorem block19884n355eq : catRows 22275 (row 11 45 45 P) 355 19884 = block19884n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 19884 block19884n177 block20061n178 block19884n177eq block20061n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20239n88 := eval% (catRows 22275 (row 11 45 45 P) 88 20239)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20239n88eq : catRows 22275 (row 11 45 45 P) 88 20239 = block20239n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20327n89 := eval% (catRows 22275 (row 11 45 45 P) 89 20327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20327n89eq : catRows 22275 (row 11 45 45 P) 89 20327 = block20327n89 := by decide +kernel
def block20239n177 := block20239n88 + (block20327n89 <<< 1960200)
theorem block20239n177eq : catRows 22275 (row 11 45 45 P) 177 20239 = block20239n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 20239 block20239n88 block20327n89 block20239n88eq block20327n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20416n89 := eval% (catRows 22275 (row 11 45 45 P) 89 20416)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20416n89eq : catRows 22275 (row 11 45 45 P) 89 20416 = block20416n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20505n89 := eval% (catRows 22275 (row 11 45 45 P) 89 20505)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20505n89eq : catRows 22275 (row 11 45 45 P) 89 20505 = block20505n89 := by decide +kernel
def block20416n178 := block20416n89 + (block20505n89 <<< 1982475)
theorem block20416n178eq : catRows 22275 (row 11 45 45 P) 178 20416 = block20416n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 20416 block20416n89 block20505n89 block20416n89eq block20505n89eq
def block20239n355 := block20239n177 + (block20416n178 <<< 3942675)
theorem block20239n355eq : catRows 22275 (row 11 45 45 P) 355 20239 = block20239n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 20239 block20239n177 block20416n178 block20239n177eq block20416n178eq
def block19884n710 := block19884n355 + (block20239n355 <<< 7907625)
theorem block19884n710eq : catRows 22275 (row 11 45 45 P) 710 19884 = block19884n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 19884 block19884n355 block20239n355 block19884n355eq block20239n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20594n88 := eval% (catRows 22275 (row 11 45 45 P) 88 20594)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20594n88eq : catRows 22275 (row 11 45 45 P) 88 20594 = block20594n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20682n89 := eval% (catRows 22275 (row 11 45 45 P) 89 20682)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20682n89eq : catRows 22275 (row 11 45 45 P) 89 20682 = block20682n89 := by decide +kernel
def block20594n177 := block20594n88 + (block20682n89 <<< 1960200)
theorem block20594n177eq : catRows 22275 (row 11 45 45 P) 177 20594 = block20594n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 20594 block20594n88 block20682n89 block20594n88eq block20682n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20771n89 := eval% (catRows 22275 (row 11 45 45 P) 89 20771)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20771n89eq : catRows 22275 (row 11 45 45 P) 89 20771 = block20771n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20860n89 := eval% (catRows 22275 (row 11 45 45 P) 89 20860)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20860n89eq : catRows 22275 (row 11 45 45 P) 89 20860 = block20860n89 := by decide +kernel
def block20771n178 := block20771n89 + (block20860n89 <<< 1982475)
theorem block20771n178eq : catRows 22275 (row 11 45 45 P) 178 20771 = block20771n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 20771 block20771n89 block20860n89 block20771n89eq block20860n89eq
def block20594n355 := block20594n177 + (block20771n178 <<< 3942675)
theorem block20594n355eq : catRows 22275 (row 11 45 45 P) 355 20594 = block20594n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 20594 block20594n177 block20771n178 block20594n177eq block20771n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20949n88 := eval% (catRows 22275 (row 11 45 45 P) 88 20949)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20949n88eq : catRows 22275 (row 11 45 45 P) 88 20949 = block20949n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21037n89 := eval% (catRows 22275 (row 11 45 45 P) 89 21037)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21037n89eq : catRows 22275 (row 11 45 45 P) 89 21037 = block21037n89 := by decide +kernel
def block20949n177 := block20949n88 + (block21037n89 <<< 1960200)
theorem block20949n177eq : catRows 22275 (row 11 45 45 P) 177 20949 = block20949n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 20949 block20949n88 block21037n89 block20949n88eq block21037n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21126n89 := eval% (catRows 22275 (row 11 45 45 P) 89 21126)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21126n89eq : catRows 22275 (row 11 45 45 P) 89 21126 = block21126n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21215n89 := eval% (catRows 22275 (row 11 45 45 P) 89 21215)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21215n89eq : catRows 22275 (row 11 45 45 P) 89 21215 = block21215n89 := by decide +kernel
def block21126n178 := block21126n89 + (block21215n89 <<< 1982475)
theorem block21126n178eq : catRows 22275 (row 11 45 45 P) 178 21126 = block21126n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 21126 block21126n89 block21215n89 block21126n89eq block21215n89eq
def block20949n355 := block20949n177 + (block21126n178 <<< 3942675)
theorem block20949n355eq : catRows 22275 (row 11 45 45 P) 355 20949 = block20949n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 20949 block20949n177 block21126n178 block20949n177eq block21126n178eq
def block20594n710 := block20594n355 + (block20949n355 <<< 7907625)
theorem block20594n710eq : catRows 22275 (row 11 45 45 P) 710 20594 = block20594n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 20594 block20594n355 block20949n355 block20594n355eq block20949n355eq
def block19884n1420 := block19884n710 + (block20594n710 <<< 15815250)
theorem block19884n1420eq : catRows 22275 (row 11 45 45 P) 1420 19884 = block19884n1420 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 710 19884 block19884n710 block20594n710 block19884n710eq block20594n710eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21304n88 := eval% (catRows 22275 (row 11 45 45 P) 88 21304)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21304n88eq : catRows 22275 (row 11 45 45 P) 88 21304 = block21304n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21392n89 := eval% (catRows 22275 (row 11 45 45 P) 89 21392)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21392n89eq : catRows 22275 (row 11 45 45 P) 89 21392 = block21392n89 := by decide +kernel
def block21304n177 := block21304n88 + (block21392n89 <<< 1960200)
theorem block21304n177eq : catRows 22275 (row 11 45 45 P) 177 21304 = block21304n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 21304 block21304n88 block21392n89 block21304n88eq block21392n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21481n89 := eval% (catRows 22275 (row 11 45 45 P) 89 21481)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21481n89eq : catRows 22275 (row 11 45 45 P) 89 21481 = block21481n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21570n89 := eval% (catRows 22275 (row 11 45 45 P) 89 21570)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21570n89eq : catRows 22275 (row 11 45 45 P) 89 21570 = block21570n89 := by decide +kernel
def block21481n178 := block21481n89 + (block21570n89 <<< 1982475)
theorem block21481n178eq : catRows 22275 (row 11 45 45 P) 178 21481 = block21481n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 21481 block21481n89 block21570n89 block21481n89eq block21570n89eq
def block21304n355 := block21304n177 + (block21481n178 <<< 3942675)
theorem block21304n355eq : catRows 22275 (row 11 45 45 P) 355 21304 = block21304n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 21304 block21304n177 block21481n178 block21304n177eq block21481n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21659n88 := eval% (catRows 22275 (row 11 45 45 P) 88 21659)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21659n88eq : catRows 22275 (row 11 45 45 P) 88 21659 = block21659n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21747n89 := eval% (catRows 22275 (row 11 45 45 P) 89 21747)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21747n89eq : catRows 22275 (row 11 45 45 P) 89 21747 = block21747n89 := by decide +kernel
def block21659n177 := block21659n88 + (block21747n89 <<< 1960200)
theorem block21659n177eq : catRows 22275 (row 11 45 45 P) 177 21659 = block21659n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 21659 block21659n88 block21747n89 block21659n88eq block21747n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21836n89 := eval% (catRows 22275 (row 11 45 45 P) 89 21836)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21836n89eq : catRows 22275 (row 11 45 45 P) 89 21836 = block21836n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21925n89 := eval% (catRows 22275 (row 11 45 45 P) 89 21925)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21925n89eq : catRows 22275 (row 11 45 45 P) 89 21925 = block21925n89 := by decide +kernel
def block21836n178 := block21836n89 + (block21925n89 <<< 1982475)
theorem block21836n178eq : catRows 22275 (row 11 45 45 P) 178 21836 = block21836n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 21836 block21836n89 block21925n89 block21836n89eq block21925n89eq
def block21659n355 := block21659n177 + (block21836n178 <<< 3942675)
theorem block21659n355eq : catRows 22275 (row 11 45 45 P) 355 21659 = block21659n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 21659 block21659n177 block21836n178 block21659n177eq block21836n178eq
def block21304n710 := block21304n355 + (block21659n355 <<< 7907625)
theorem block21304n710eq : catRows 22275 (row 11 45 45 P) 710 21304 = block21304n710 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 355 21304 block21304n355 block21659n355 block21304n355eq block21659n355eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22014n88 := eval% (catRows 22275 (row 11 45 45 P) 88 22014)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22014n88eq : catRows 22275 (row 11 45 45 P) 88 22014 = block22014n88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22102n89 := eval% (catRows 22275 (row 11 45 45 P) 89 22102)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22102n89eq : catRows 22275 (row 11 45 45 P) 89 22102 = block22102n89 := by decide +kernel
def block22014n177 := block22014n88 + (block22102n89 <<< 1960200)
theorem block22014n177eq : catRows 22275 (row 11 45 45 P) 177 22014 = block22014n177 :=
  PivotSteps.join 22275 (row 11 45 45 P) 88 89 22014 block22014n88 block22102n89 block22014n88eq block22102n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22191n89 := eval% (catRows 22275 (row 11 45 45 P) 89 22191)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22191n89eq : catRows 22275 (row 11 45 45 P) 89 22191 = block22191n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22280n89 := eval% (catRows 22275 (row 11 45 45 P) 89 22280)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22280n89eq : catRows 22275 (row 11 45 45 P) 89 22280 = block22280n89 := by decide +kernel
def block22191n178 := block22191n89 + (block22280n89 <<< 1982475)
theorem block22191n178eq : catRows 22275 (row 11 45 45 P) 178 22191 = block22191n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 22191 block22191n89 block22280n89 block22191n89eq block22280n89eq
def block22014n355 := block22014n177 + (block22191n178 <<< 3942675)
theorem block22014n355eq : catRows 22275 (row 11 45 45 P) 355 22014 = block22014n355 :=
  PivotSteps.join 22275 (row 11 45 45 P) 177 178 22014 block22014n177 block22191n178 block22014n177eq block22191n178eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22369n89 := eval% (catRows 22275 (row 11 45 45 P) 89 22369)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22369n89eq : catRows 22275 (row 11 45 45 P) 89 22369 = block22369n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22458n89 := eval% (catRows 22275 (row 11 45 45 P) 89 22458)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22458n89eq : catRows 22275 (row 11 45 45 P) 89 22458 = block22458n89 := by decide +kernel
def block22369n178 := block22369n89 + (block22458n89 <<< 1982475)
theorem block22369n178eq : catRows 22275 (row 11 45 45 P) 178 22369 = block22369n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 22369 block22369n89 block22458n89 block22369n89eq block22458n89eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22547n89 := eval% (catRows 22275 (row 11 45 45 P) 89 22547)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22547n89eq : catRows 22275 (row 11 45 45 P) 89 22547 = block22547n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22636n89 := eval% (catRows 22275 (row 11 45 45 P) 89 22636)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22636n89eq : catRows 22275 (row 11 45 45 P) 89 22636 = block22636n89 := by decide +kernel
def block22547n178 := block22547n89 + (block22636n89 <<< 1982475)
theorem block22547n178eq : catRows 22275 (row 11 45 45 P) 178 22547 = block22547n178 :=
  PivotSteps.join 22275 (row 11 45 45 P) 89 89 22547 block22547n89 block22636n89 block22547n89eq block22636n89eq
def block22369n356 := block22369n178 + (block22547n178 <<< 3964950)
theorem block22369n356eq : catRows 22275 (row 11 45 45 P) 356 22369 = block22369n356 :=
  PivotSteps.join 22275 (row 11 45 45 P) 178 178 22369 block22369n178 block22547n178 block22369n178eq block22547n178eq
def block22014n711 := block22014n355 + (block22369n356 <<< 7907625)
theorem block22014n711eq : catRows 22275 (row 11 45 45 P) 711 22014 = block22014n711 :=
  PivotSteps.join 22275 (row 11 45 45 P) 355 356 22014 block22014n355 block22369n356 block22014n355eq block22369n356eq
def block21304n1421 := block21304n710 + (block22014n711 <<< 15815250)
theorem block21304n1421eq : catRows 22275 (row 11 45 45 P) 1421 21304 = block21304n1421 :=
  PivotSteps.join 22275 (row 11 45 45 P) 710 711 21304 block21304n710 block22014n711 block21304n710eq block22014n711eq
def block19884n2841 := block19884n1420 + (block21304n1421 <<< 31630500)
theorem block19884n2841eq : catRows 22275 (row 11 45 45 P) 2841 19884 = block19884n2841 :=
  PivotSteps.join 22275 (row 11 45 45 P) 1420 1421 19884 block19884n1420 block21304n1421 block19884n1420eq block21304n1421eq
def block17043n5682 := block17043n2841 + (block19884n2841 <<< 63283275)
theorem block17043n5682eq : catRows 22275 (row 11 45 45 P) 5682 17043 = block17043n5682 :=
  PivotSteps.join 22275 (row 11 45 45 P) 2841 2841 17043 block17043n2841 block19884n2841 block17043n2841eq block19884n2841eq
def block11362n11363 := block11362n5681 + (block17043n5682 <<< 126544275)
theorem block11362n11363eq : catRows 22275 (row 11 45 45 P) 11363 11362 = block11362n11363 :=
  PivotSteps.join 22275 (row 11 45 45 P) 5681 5682 11362 block11362n5681 block17043n5682 block11362n5681eq block17043n5682eq
def block0n22725 := block0n11362 + (block11362n11363 <<< 253088550)
theorem block0n22725eq : catRows 22275 (row 11 45 45 P) 22725 0 = block0n22725 :=
  PivotSteps.join 22275 (row 11 45 45 P) 11362 11363 0 block0n11362 block11362n11363 block0n11362eq block11362n11363eq
def initialWord := block0n22725
theorem initialEq : catRows 22275 (row 11 45 45 P) 22725 0 = initialWord := block0n22725eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 22275 mask 47 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 22275 mask 47 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 22275 mask 47 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 22275 mask 47 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 22275 mask 47 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 22275 mask 47 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 22275 mask 47 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 22275 mask 47 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 22275 mask 47 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 22275 mask 47 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 22275 mask 47 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 22275 mask 47 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 22275 mask 47 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 22275 mask 47 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 22275 mask 47 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 22275 mask 47 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 22275 mask 47 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 22275 mask 47 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 22275 mask 47 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 22275 mask 47 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 22275 mask 48 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 22275 mask 48 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 22275 mask 48 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 22275 mask 48 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 22275 mask 48 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 22275 mask 48 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 22275 mask 48 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 22275 mask 48 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 22275 mask 48 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 22275 mask 48 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 22275 mask 48 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 22275 mask 48 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 22275 mask 48 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 22275 mask 48 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 22275 mask 48 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 22275 mask 48 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 22275 mask 48 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 22275 mask 48 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 22275 mask 48 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 22275 mask 48 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 22275 mask 49 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 22275 mask 49 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 22275 mask 49 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 22275 mask 49 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 22275 mask 49 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 22275 mask 49 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 22275 mask 49 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 22275 mask 49 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 22275 mask 49 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 22275 mask 49 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 22275 mask 49 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 22275 mask 49 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 22275 mask 49 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 22275 mask 49 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 22275 mask 49 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 22275 mask 49 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 22275 mask 50 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 22275 mask 50 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 22275 mask 50 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 22275 mask 50 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 22275 mask 50 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 22275 mask 50 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 22275 mask 50 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 22275 mask 50 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 22275 mask 50 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 22275 mask 50 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 22275 mask 50 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 22275 mask 50 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 22275 mask 50 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 22275 mask 50 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 22275 mask 50 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 22275 mask 50 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 22275 mask 50 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 22275 mask 50 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 22275 mask 51 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 22275 mask 51 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 22275 mask 51 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 22275 mask 51 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 22275 mask 51 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 22275 mask 51 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 22275 mask 51 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 22275 mask 51 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 22275 mask 51 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 22275 mask 51 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 22275 mask 51 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 22275 mask 51 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 22275 mask 51 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 22275 mask 51 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 22275 mask 51 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 22275 mask 51 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 22275 mask 52 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 22275 mask 52 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 22275 mask 52 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 22275 mask 52 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 22275 mask 52 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 22275 mask 52 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 22275 mask 52 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 22275 mask 52 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 22275 mask 52 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 22275 mask 52 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 22275 mask 52 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 22275 mask 52 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 22275 mask 52 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 22275 mask 52 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 22275 mask 53 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 22275 mask 53 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 22275 mask 53 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 22275 mask 53 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 22275 mask 53 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 22275 mask 53 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 22275 mask 53 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 22275 mask 53 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 22275 mask 53 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 22275 mask 53 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 22275 mask 53 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 22275 mask 53 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 22275 mask 53 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 22275 mask 53 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 22275 mask 54 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 22275 mask 54 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 22275 mask 54 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 22275 mask 54 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 22275 mask 54 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 22275 mask 54 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 22275 mask 54 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 22275 mask 54 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 22275 mask 54 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 22275 mask 54 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 22275 mask 54 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 22275 mask 54 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 22275 mask 54 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 22275 mask 54 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 22275 mask 55 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 22275 mask 55 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 22275 mask 55 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 22275 mask 55 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 22275 mask 55 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 22275 mask 55 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 22275 mask 55 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 22275 mask 55 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 22275 mask 55 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 22275 mask 55 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 22275 mask 55 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 22275 mask 55 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 22275 mask 56 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 22275 mask 56 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 22275 mask 56 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 22275 mask 56 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 22275 mask 56 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 22275 mask 56 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 22275 mask 56 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 22275 mask 56 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 22275 mask 56 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 22275 mask 56 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 22275 mask 56 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 22275 mask 56 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 22275 mask 57 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 22275 mask 57 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 22275 mask 57 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 22275 mask 57 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 22275 mask 57 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 22275 mask 57 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 22275 mask 57 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 22275 mask 57 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 22275 mask 57 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 22275 mask 57 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 22275 mask 57 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 22275 mask 57 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 22275 mask 58 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 22275 mask 58 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 22275 mask 58 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 22275 mask 58 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 22275 mask 58 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 22275 mask 58 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 22275 mask 58 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 22275 mask 58 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 22275 mask 58 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 22275 mask 58 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 22275 mask 59 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 22275 mask 59 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 22275 mask 59 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 22275 mask 59 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 22275 mask 59 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 22275 mask 59 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 22275 mask 59 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 22275 mask 59 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 22275 mask 59 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 22275 mask 59 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 22275 mask 60 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 22275 mask 60 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 22275 mask 60 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 22275 mask 60 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 22275 mask 60 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 22275 mask 60 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 22275 mask 60 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 22275 mask 60 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 22275 mask 60 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 22275 mask 60 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 22275 mask 61 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 22275 mask 61 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 22275 mask 61 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 22275 mask 61 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 22275 mask 61 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 22275 mask 61 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 22275 mask 61 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 22275 mask 61 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 22275 mask 61 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 22275 mask 61 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 22275 mask 62 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 22275 mask 62 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 22275 mask 62 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 22275 mask 62 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 22275 mask 62 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 22275 mask 62 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 22275 mask 62 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 22275 mask 62 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 22275 mask 63 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 22275 mask 63 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 22275 mask 63 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 22275 mask 63 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 22275 mask 63 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 22275 mask 63 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 22275 mask 63 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 22275 mask 63 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 22275 mask 63 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 22275 mask 63 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 22275 mask 64 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 22275 mask 64 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 22275 mask 64 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 22275 mask 64 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 22275 mask 64 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 22275 mask 64 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 22275 mask 64 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 22275 mask 64 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 22275 mask 65 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 22275 mask 65 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 22275 mask 65 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 22275 mask 65 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 22275 mask 65 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 22275 mask 65 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 22275 mask 66 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 22275 mask 66 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 22275 mask 66 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 22275 mask 66 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 22275 mask 66 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 22275 mask 66 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 22275 mask 66 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 22275 mask 66 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 22275 mask 67 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 22275 mask 67 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 22275 mask 67 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 22275 mask 67 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 22275 mask 67 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 22275 mask 67 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 22275 mask 67 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 22275 mask 67 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 22275 mask 68 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 22275 mask 68 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 22275 mask 68 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 22275 mask 68 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 22275 mask 68 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 22275 mask 68 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 22275 mask 69 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 22275 mask 69 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 22275 mask 69 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 22275 mask 69 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 22275 mask 69 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 22275 mask 69 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 22275 mask 70 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 22275 mask 70 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 22275 mask 70 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 22275 mask 70 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 22275 mask 70 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 22275 mask 70 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 22275 mask 71 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 22275 mask 71 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 22275 mask 71 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 22275 mask 71 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 22275 mask 71 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 22275 mask 71 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 22275 mask 72 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 22275 mask 72 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 22275 mask 72 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 22275 mask 72 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 22275 mask 72 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 22275 mask 72 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 22275 mask 73 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 22275 mask 73 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 22275 mask 73 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 22275 mask 73 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 22275 mask 73 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 22275 mask 73 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 22275 mask 74 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 22275 mask 74 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 22275 mask 74 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 22275 mask 74 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 22275 mask 75 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 22275 mask 75 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 22275 mask 75 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 22275 mask 75 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 22275 mask 75 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 22275 mask 75 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 22275 mask 76 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 22275 mask 76 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 22275 mask 76 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 22275 mask 76 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 22275 mask 77 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 22275 mask 77 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 22275 mask 77 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 22275 mask 77 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 22275 mask 77 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 22275 mask 77 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 22275 mask 78 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 22275 mask 78 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 22275 mask 78 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 22275 mask 78 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 22275 mask 79 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 22275 mask 79 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 22275 mask 79 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 22275 mask 79 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 22275 mask 80 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 22275 mask 80 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 22275 mask 80 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 22275 mask 80 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 22275 mask 81 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 22275 mask 81 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 22275 mask 81 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 22275 mask 81 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 22275 mask 82 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 22275 mask 82 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 22275 mask 82 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 22275 mask 82 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 22275 mask 83 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 22275 mask 83 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 22275 mask 83 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 22275 mask 83 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 22275 mask 84 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 22275 mask 84 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 22275 mask 84 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 22275 mask 84 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 22275 mask 85 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 22275 mask 85 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 22275 mask 86 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 22275 mask 86 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 22275 mask 86 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 22275 mask 86 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 22275 mask 87 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 22275 mask 87 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 22275 mask 87 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 22275 mask 87 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 22275 mask 88 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 22275 mask 88 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 22275 mask 89 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 22275 mask 89 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 22275 mask 89 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 22275 mask 89 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 22275 mask 90 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 22275 mask 90 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 22275 mask 91 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 22275 mask 91 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 22275 mask 91 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 22275 mask 91 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 22275 mask 92 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 22275 mask 92 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 22275 mask 93 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 22275 mask 93 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 22275 mask 94 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 22275 mask 94 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 22275 mask 94 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 22275 mask 94 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 22275 mask 95 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 22275 mask 95 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 22275 mask 96 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 22275 mask 96 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 22275 mask 97 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 22275 mask 97 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 22275 mask 98 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 22275 mask 98 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 22275 mask 99 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 22275 mask 99 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 22275 mask 100 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 22275 mask 100 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 22275 mask 101 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 22275 mask 101 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 22275 mask 102 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 22275 mask 102 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 22275 mask 103 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 22275 mask 103 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 22275 mask 104 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 22275 mask 104 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 22275 mask 105 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 22275 mask 105 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 22275 mask 106 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 22275 mask 106 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 22275 mask 107 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 22275 mask 107 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 22275 mask 108 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 22275 mask 108 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 22275 mask 109 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 22275 mask 109 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 22275 mask 110 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 22275 mask 110 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 22275 mask 112 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 22275 mask 112 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 22275 mask 113 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 22275 mask 113 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 22275 mask 114 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 22275 mask 114 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 22275 mask 116 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 22275 mask 116 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 22275 mask 117 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 22275 mask 117 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 22275 mask 119 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 22275 mask 119 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 22275 mask 121 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 22275 mask 121 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 22275 mask 122 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 22275 mask 122 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 22275 mask 124 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 22275 mask 124 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 22275 mask 126 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 22275 mask 126 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 22275 mask 128 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 22275 mask 128 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 22275 mask 130 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 22275 mask 130 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 22275 mask 132 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 22275 mask 132 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 22275 mask 134 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 22275 mask 134 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 22275 mask 136 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 22275 mask 136 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 22275 mask 139 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 22275 mask 139 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 22275 mask 141 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 22275 mask 141 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 22275 mask 144 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 22275 mask 144 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 22275 mask 147 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 22275 mask 147 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 22275 mask 150 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 22275 mask 150 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 22275 mask 153 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 22275 mask 153 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 22275 mask 157 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 22275 mask 157 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 22275 mask 160 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 22275 mask 160 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 22275 mask 164 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 22275 mask 164 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 22275 mask 168 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 22275 mask 168 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 22275 mask 173 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 22275 mask 173 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 22275 mask 178 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 22275 mask 178 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 22275 mask 184 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 22275 mask 184 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 22275 mask 190 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 22275 mask 190 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 22275 mask 196 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 22275 mask 196 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 22275 mask 204 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 22275 mask 204 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 22275 mask 212 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 22275 mask 212 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 22275 mask 221 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 22275 mask 221 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 22275 mask 232 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 22275 mask 232 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 22275 mask 244 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 22275 mask 244 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 22275 mask 259 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 22275 mask 259 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 22275 mask 276 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 22275 mask 276 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 22275 mask 297 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 22275 mask 297 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 22275 mask 324 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 22275 mask 324 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 22275 mask 360 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 22275 mask 360 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 22275 mask 409 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 22275 mask 409 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 22275 mask 486 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 22275 mask 486 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 22275 mask 623 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 22275 mask 623 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 22275 mask 980 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 22275 mask 980 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 22275 mask 110 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 22275 mask 110 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 22275 mask 1 z246 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 45 45 225 P 22724 ops=true :=
  PivotSteps.verify_of_pass 11 45 45 225 P 22724 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 22275 mask 47 22677 z0 z1 step0 (PivotSteps.append 22275 mask 47 22630 z1 z2 step1 (PivotSteps.append 22275 mask 47 22583 z2 z3 step2 (PivotSteps.append 22275 mask 47 22536 z3 z4 step3 (PivotSteps.append 22275 mask 47 22489 z4 z5 step4 (PivotSteps.append 22275 mask 47 22442 z5 z6 step5 (PivotSteps.append 22275 mask 47 22395 z6 z7 step6 (PivotSteps.append 22275 mask 47 22348 z7 z8 step7 (PivotSteps.append 22275 mask 47 22301 z8 z9 step8 (PivotSteps.append 22275 mask 47 22254 z9 z10 step9 (PivotSteps.append 22275 mask 48 22206 z10 z11 step10 (PivotSteps.append 22275 mask 48 22158 z11 z12 step11 (PivotSteps.append 22275 mask 48 22110 z12 z13 step12 (PivotSteps.append 22275 mask 48 22062 z13 z14 step13 (PivotSteps.append 22275 mask 48 22014 z14 z15 step14 (PivotSteps.append 22275 mask 48 21966 z15 z16 step15 (PivotSteps.append 22275 mask 48 21918 z16 z17 step16 (PivotSteps.append 22275 mask 48 21870 z17 z18 step17 (PivotSteps.append 22275 mask 48 21822 z18 z19 step18 (PivotSteps.append 22275 mask 48 21774 z19 z20 step19 (PivotSteps.append 22275 mask 49 21725 z20 z21 step20 (PivotSteps.append 22275 mask 49 21676 z21 z22 step21 (PivotSteps.append 22275 mask 49 21627 z22 z23 step22 (PivotSteps.append 22275 mask 49 21578 z23 z24 step23 (PivotSteps.append 22275 mask 49 21529 z24 z25 step24 (PivotSteps.append 22275 mask 49 21480 z25 z26 step25 (PivotSteps.append 22275 mask 49 21431 z26 z27 step26 (PivotSteps.append 22275 mask 49 21382 z27 z28 step27 (PivotSteps.append 22275 mask 50 21332 z28 z29 step28 (PivotSteps.append 22275 mask 50 21282 z29 z30 step29 (PivotSteps.append 22275 mask 50 21232 z30 z31 step30 (PivotSteps.append 22275 mask 50 21182 z31 z32 step31 (PivotSteps.append 22275 mask 50 21132 z32 z33 step32 (PivotSteps.append 22275 mask 50 21082 z33 z34 step33 (PivotSteps.append 22275 mask 50 21032 z34 z35 step34 (PivotSteps.append 22275 mask 50 20982 z35 z36 step35 (PivotSteps.append 22275 mask 50 20932 z36 z37 step36 (PivotSteps.append 22275 mask 51 20881 z37 z38 step37 (PivotSteps.append 22275 mask 51 20830 z38 z39 step38 (PivotSteps.append 22275 mask 51 20779 z39 z40 step39 (PivotSteps.append 22275 mask 51 20728 z40 z41 step40 (PivotSteps.append 22275 mask 51 20677 z41 z42 step41 (PivotSteps.append 22275 mask 51 20626 z42 z43 step42 (PivotSteps.append 22275 mask 51 20575 z43 z44 step43 (PivotSteps.append 22275 mask 51 20524 z44 z45 step44 (PivotSteps.append 22275 mask 52 20472 z45 z46 step45 (PivotSteps.append 22275 mask 52 20420 z46 z47 step46 (PivotSteps.append 22275 mask 52 20368 z47 z48 step47 (PivotSteps.append 22275 mask 52 20316 z48 z49 step48 (PivotSteps.append 22275 mask 52 20264 z49 z50 step49 (PivotSteps.append 22275 mask 52 20212 z50 z51 step50 (PivotSteps.append 22275 mask 52 20160 z51 z52 step51 (PivotSteps.append 22275 mask 53 20107 z52 z53 step52 (PivotSteps.append 22275 mask 53 20054 z53 z54 step53 (PivotSteps.append 22275 mask 53 20001 z54 z55 step54 (PivotSteps.append 22275 mask 53 19948 z55 z56 step55 (PivotSteps.append 22275 mask 53 19895 z56 z57 step56 (PivotSteps.append 22275 mask 53 19842 z57 z58 step57 (PivotSteps.append 22275 mask 53 19789 z58 z59 step58 (PivotSteps.append 22275 mask 54 19735 z59 z60 step59 (PivotSteps.append 22275 mask 54 19681 z60 z61 step60 (PivotSteps.append 22275 mask 54 19627 z61 z62 step61 (PivotSteps.append 22275 mask 54 19573 z62 z63 step62 (PivotSteps.append 22275 mask 54 19519 z63 z64 step63 (PivotSteps.append 22275 mask 54 19465 z64 z65 step64 (PivotSteps.append 22275 mask 54 19411 z65 z66 step65 (PivotSteps.append 22275 mask 55 19356 z66 z67 step66 (PivotSteps.append 22275 mask 55 19301 z67 z68 step67 (PivotSteps.append 22275 mask 55 19246 z68 z69 step68 (PivotSteps.append 22275 mask 55 19191 z69 z70 step69 (PivotSteps.append 22275 mask 55 19136 z70 z71 step70 (PivotSteps.append 22275 mask 55 19081 z71 z72 step71 (PivotSteps.append 22275 mask 56 19025 z72 z73 step72 (PivotSteps.append 22275 mask 56 18969 z73 z74 step73 (PivotSteps.append 22275 mask 56 18913 z74 z75 step74 (PivotSteps.append 22275 mask 56 18857 z75 z76 step75 (PivotSteps.append 22275 mask 56 18801 z76 z77 step76 (PivotSteps.append 22275 mask 56 18745 z77 z78 step77 (PivotSteps.append 22275 mask 57 18688 z78 z79 step78 (PivotSteps.append 22275 mask 57 18631 z79 z80 step79 (PivotSteps.append 22275 mask 57 18574 z80 z81 step80 (PivotSteps.append 22275 mask 57 18517 z81 z82 step81 (PivotSteps.append 22275 mask 57 18460 z82 z83 step82 (PivotSteps.append 22275 mask 57 18403 z83 z84 step83 (PivotSteps.append 22275 mask 58 18345 z84 z85 step84 (PivotSteps.append 22275 mask 58 18287 z85 z86 step85 (PivotSteps.append 22275 mask 58 18229 z86 z87 step86 (PivotSteps.append 22275 mask 58 18171 z87 z88 step87 (PivotSteps.append 22275 mask 58 18113 z88 z89 step88 (PivotSteps.append 22275 mask 59 18054 z89 z90 step89 (PivotSteps.append 22275 mask 59 17995 z90 z91 step90 (PivotSteps.append 22275 mask 59 17936 z91 z92 step91 (PivotSteps.append 22275 mask 59 17877 z92 z93 step92 (PivotSteps.append 22275 mask 59 17818 z93 z94 step93 (PivotSteps.append 22275 mask 60 17758 z94 z95 step94 (PivotSteps.append 22275 mask 60 17698 z95 z96 step95 (PivotSteps.append 22275 mask 60 17638 z96 z97 step96 (PivotSteps.append 22275 mask 60 17578 z97 z98 step97 (PivotSteps.append 22275 mask 60 17518 z98 z99 step98 (PivotSteps.append 22275 mask 61 17457 z99 z100 step99 (PivotSteps.append 22275 mask 61 17396 z100 z101 step100 (PivotSteps.append 22275 mask 61 17335 z101 z102 step101 (PivotSteps.append 22275 mask 61 17274 z102 z103 step102 (PivotSteps.append 22275 mask 61 17213 z103 z104 step103 (PivotSteps.append 22275 mask 62 17151 z104 z105 step104 (PivotSteps.append 22275 mask 62 17089 z105 z106 step105 (PivotSteps.append 22275 mask 62 17027 z106 z107 step106 (PivotSteps.append 22275 mask 62 16965 z107 z108 step107 (PivotSteps.append 22275 mask 63 16902 z108 z109 step108 (PivotSteps.append 22275 mask 63 16839 z109 z110 step109 (PivotSteps.append 22275 mask 63 16776 z110 z111 step110 (PivotSteps.append 22275 mask 63 16713 z111 z112 step111 (PivotSteps.append 22275 mask 63 16650 z112 z113 step112 (PivotSteps.append 22275 mask 64 16586 z113 z114 step113 (PivotSteps.append 22275 mask 64 16522 z114 z115 step114 (PivotSteps.append 22275 mask 64 16458 z115 z116 step115 (PivotSteps.append 22275 mask 64 16394 z116 z117 step116 (PivotSteps.append 22275 mask 65 16329 z117 z118 step117 (PivotSteps.append 22275 mask 65 16264 z118 z119 step118 (PivotSteps.append 22275 mask 65 16199 z119 z120 step119 (PivotSteps.append 22275 mask 66 16133 z120 z121 step120 (PivotSteps.append 22275 mask 66 16067 z121 z122 step121 (PivotSteps.append 22275 mask 66 16001 z122 z123 step122 (PivotSteps.append 22275 mask 66 15935 z123 z124 step123 (PivotSteps.append 22275 mask 67 15868 z124 z125 step124 (PivotSteps.append 22275 mask 67 15801 z125 z126 step125 (PivotSteps.append 22275 mask 67 15734 z126 z127 step126 (PivotSteps.append 22275 mask 67 15667 z127 z128 step127 (PivotSteps.append 22275 mask 68 15599 z128 z129 step128 (PivotSteps.append 22275 mask 68 15531 z129 z130 step129 (PivotSteps.append 22275 mask 68 15463 z130 z131 step130 (PivotSteps.append 22275 mask 69 15394 z131 z132 step131 (PivotSteps.append 22275 mask 69 15325 z132 z133 step132 (PivotSteps.append 22275 mask 69 15256 z133 z134 step133 (PivotSteps.append 22275 mask 70 15186 z134 z135 step134 (PivotSteps.append 22275 mask 70 15116 z135 z136 step135 (PivotSteps.append 22275 mask 70 15046 z136 z137 step136 (PivotSteps.append 22275 mask 71 14975 z137 z138 step137 (PivotSteps.append 22275 mask 71 14904 z138 z139 step138 (PivotSteps.append 22275 mask 71 14833 z139 z140 step139 (PivotSteps.append 22275 mask 72 14761 z140 z141 step140 (PivotSteps.append 22275 mask 72 14689 z141 z142 step141 (PivotSteps.append 22275 mask 72 14617 z142 z143 step142 (PivotSteps.append 22275 mask 73 14544 z143 z144 step143 (PivotSteps.append 22275 mask 73 14471 z144 z145 step144 (PivotSteps.append 22275 mask 73 14398 z145 z146 step145 (PivotSteps.append 22275 mask 74 14324 z146 z147 step146 (PivotSteps.append 22275 mask 74 14250 z147 z148 step147 (PivotSteps.append 22275 mask 75 14175 z148 z149 step148 (PivotSteps.append 22275 mask 75 14100 z149 z150 step149 (PivotSteps.append 22275 mask 75 14025 z150 z151 step150 (PivotSteps.append 22275 mask 76 13949 z151 z152 step151 (PivotSteps.append 22275 mask 76 13873 z152 z153 step152 (PivotSteps.append 22275 mask 77 13796 z153 z154 step153 (PivotSteps.append 22275 mask 77 13719 z154 z155 step154 (PivotSteps.append 22275 mask 77 13642 z155 z156 step155 (PivotSteps.append 22275 mask 78 13564 z156 z157 step156 (PivotSteps.append 22275 mask 78 13486 z157 z158 step157 (PivotSteps.append 22275 mask 79 13407 z158 z159 step158 (PivotSteps.append 22275 mask 79 13328 z159 z160 step159 (PivotSteps.append 22275 mask 80 13248 z160 z161 step160 (PivotSteps.append 22275 mask 80 13168 z161 z162 step161 (PivotSteps.append 22275 mask 81 13087 z162 z163 step162 (PivotSteps.append 22275 mask 81 13006 z163 z164 step163 (PivotSteps.append 22275 mask 82 12924 z164 z165 step164 (PivotSteps.append 22275 mask 82 12842 z165 z166 step165 (PivotSteps.append 22275 mask 83 12759 z166 z167 step166 (PivotSteps.append 22275 mask 83 12676 z167 z168 step167 (PivotSteps.append 22275 mask 84 12592 z168 z169 step168 (PivotSteps.append 22275 mask 84 12508 z169 z170 step169 (PivotSteps.append 22275 mask 85 12423 z170 z171 step170 (PivotSteps.append 22275 mask 86 12337 z171 z172 step171 (PivotSteps.append 22275 mask 86 12251 z172 z173 step172 (PivotSteps.append 22275 mask 87 12164 z173 z174 step173 (PivotSteps.append 22275 mask 87 12077 z174 z175 step174 (PivotSteps.append 22275 mask 88 11989 z175 z176 step175 (PivotSteps.append 22275 mask 89 11900 z176 z177 step176 (PivotSteps.append 22275 mask 89 11811 z177 z178 step177 (PivotSteps.append 22275 mask 90 11721 z178 z179 step178 (PivotSteps.append 22275 mask 91 11630 z179 z180 step179 (PivotSteps.append 22275 mask 91 11539 z180 z181 step180 (PivotSteps.append 22275 mask 92 11447 z181 z182 step181 (PivotSteps.append 22275 mask 93 11354 z182 z183 step182 (PivotSteps.append 22275 mask 94 11260 z183 z184 step183 (PivotSteps.append 22275 mask 94 11166 z184 z185 step184 (PivotSteps.append 22275 mask 95 11071 z185 z186 step185 (PivotSteps.append 22275 mask 96 10975 z186 z187 step186 (PivotSteps.append 22275 mask 97 10878 z187 z188 step187 (PivotSteps.append 22275 mask 98 10780 z188 z189 step188 (PivotSteps.append 22275 mask 99 10681 z189 z190 step189 (PivotSteps.append 22275 mask 100 10581 z190 z191 step190 (PivotSteps.append 22275 mask 101 10480 z191 z192 step191 (PivotSteps.append 22275 mask 102 10378 z192 z193 step192 (PivotSteps.append 22275 mask 103 10275 z193 z194 step193 (PivotSteps.append 22275 mask 104 10171 z194 z195 step194 (PivotSteps.append 22275 mask 105 10066 z195 z196 step195 (PivotSteps.append 22275 mask 106 9960 z196 z197 step196 (PivotSteps.append 22275 mask 107 9853 z197 z198 step197 (PivotSteps.append 22275 mask 108 9745 z198 z199 step198 (PivotSteps.append 22275 mask 109 9636 z199 z200 step199 (PivotSteps.append 22275 mask 110 9526 z200 z201 step200 (PivotSteps.append 22275 mask 112 9414 z201 z202 step201 (PivotSteps.append 22275 mask 113 9301 z202 z203 step202 (PivotSteps.append 22275 mask 114 9187 z203 z204 step203 (PivotSteps.append 22275 mask 116 9071 z204 z205 step204 (PivotSteps.append 22275 mask 117 8954 z205 z206 step205 (PivotSteps.append 22275 mask 119 8835 z206 z207 step206 (PivotSteps.append 22275 mask 121 8714 z207 z208 step207 (PivotSteps.append 22275 mask 122 8592 z208 z209 step208 (PivotSteps.append 22275 mask 124 8468 z209 z210 step209 (PivotSteps.append 22275 mask 126 8342 z210 z211 step210 (PivotSteps.append 22275 mask 128 8214 z211 z212 step211 (PivotSteps.append 22275 mask 130 8084 z212 z213 step212 (PivotSteps.append 22275 mask 132 7952 z213 z214 step213 (PivotSteps.append 22275 mask 134 7818 z214 z215 step214 (PivotSteps.append 22275 mask 136 7682 z215 z216 step215 (PivotSteps.append 22275 mask 139 7543 z216 z217 step216 (PivotSteps.append 22275 mask 141 7402 z217 z218 step217 (PivotSteps.append 22275 mask 144 7258 z218 z219 step218 (PivotSteps.append 22275 mask 147 7111 z219 z220 step219 (PivotSteps.append 22275 mask 150 6961 z220 z221 step220 (PivotSteps.append 22275 mask 153 6808 z221 z222 step221 (PivotSteps.append 22275 mask 157 6651 z222 z223 step222 (PivotSteps.append 22275 mask 160 6491 z223 z224 step223 (PivotSteps.append 22275 mask 164 6327 z224 z225 step224 (PivotSteps.append 22275 mask 168 6159 z225 z226 step225 (PivotSteps.append 22275 mask 173 5986 z226 z227 step226 (PivotSteps.append 22275 mask 178 5808 z227 z228 step227 (PivotSteps.append 22275 mask 184 5624 z228 z229 step228 (PivotSteps.append 22275 mask 190 5434 z229 z230 step229 (PivotSteps.append 22275 mask 196 5238 z230 z231 step230 (PivotSteps.append 22275 mask 204 5034 z231 z232 step231 (PivotSteps.append 22275 mask 212 4822 z232 z233 step232 (PivotSteps.append 22275 mask 221 4601 z233 z234 step233 (PivotSteps.append 22275 mask 232 4369 z234 z235 step234 (PivotSteps.append 22275 mask 244 4125 z235 z236 step235 (PivotSteps.append 22275 mask 259 3866 z236 z237 step236 (PivotSteps.append 22275 mask 276 3590 z237 z238 step237 (PivotSteps.append 22275 mask 297 3293 z238 z239 step238 (PivotSteps.append 22275 mask 324 2969 z239 z240 step239 (PivotSteps.append 22275 mask 360 2609 z240 z241 step240 (PivotSteps.append 22275 mask 409 2200 z241 z242 step241 (PivotSteps.append 22275 mask 486 1714 z242 z243 step242 (PivotSteps.append 22275 mask 623 1091 z243 z244 step243 (PivotSteps.append 22275 mask 980 111 z244 z245 step244 (PivotSteps.append 22275 mask 110 1 z245 z246 step245 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex22275

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness22275 : BoundedSquare 11 45 :=
  LiftTwo.bounded 11 45 Ex22275.P 22724 Ex22275.ops (by decide) (by decide) Ex22275.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness22275
