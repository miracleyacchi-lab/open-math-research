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
namespace Friedland.Binary.Ex24300
def P : Array Point := #[(975,17225988690088,23619295885332),(2428,20736197378066,30093570259195),(2230,33595494364685,20944035218709),(535,750227794651,20567969766851),(1516,12992118469071,34611357516522),(3752,22094390332596,31294279220170),(2474,10507449851702,10807072322569),(1942,21163849373712,9431847502107),(2563,6241961979670,28293008970966),(2380,6517028563257,7058275166512),(269,26673089818410,20049647136129),(2481,29688399454208,8402504239367),(54,9292572436158,16979388881617),(3723,27699534317141,30394513769700),(3431,3690996798618,14719469724214),(1922,28607799080404,24545700377931),(1063,34175170399968,24680941905600),(2257,24058556769387,7239592581935),(960,4624542355276,20424579764636),(786,17593517555981,31730508045645),(4079,23000505662837,22955834039903),(2938,9478150182652,977350393758),(1927,11533012377734,34928741215893),(2216,23855053214542,2545716060914),(3427,22855390299170,33341215430732),(2252,3413202205416,27553934317347),(1952,21135971470358,31029994484644),(1627,33394753559750,1614737016449),(2618,23748307640580,32051053409883),(3527,7897729912325,31345657457156),(617,28490401120012,22807284708680),(950,33800772147887,27349139221654),(2601,2809635681853,2438147066500),(622,26110552351815,7649159435156),(3556,7673604317450,8945789303425),(3793,20001168339301,31319941298810),(2143,9519584997080,27295331591372),(1598,27690620644526,4837243952751),(3037,1190225285543,21879367362480),(63,33691998203152,23754195957713),(2751,11086130087086,1296472795972),(3184,29423991059432,32856069286850),(263,20228602225492,5971099792184),(653,30387682116400,1584263536591),(3106,11966975430803,6448092026032),(3922,29131935212527,3201568674949),(2422,3009234206723,28109396880605),(176,21791831943663,4149307454812),(1234,20741880050732,9294707124345),(3196,14822489149105,32151411908929),(128,18237685023973,1268268466541),(3374,29904971925751,15914385679390),(3546,16347810214172,25828130720566),(1104,22313842683010,11844126117116),(1937,10215222826224,1030821716298),(2437,19994875666374,11662274172010),(2945,1251594367247,13359221846953),(3769,14542418297041,2742276061738),(3600,7018646567372,22669739744865),(1588,16793342149604,26120209135500),(2926,29295728263212,17239806901316),(3229,21908112687413,4412610401609),(3773,17952907091855,11216497603362),(1749,19664225810067,31078895213885),(1618,34685941826315,2681239683276),(2983,25236915918809,15219927142921),(3281,1134825238610,15423710868338),(2364,16070674651285,18562364133803),(1822,26507836777072,8830060896360),(3949,26318112130926,18563264859921),(3833,33893816085072,24657155078270),(550,19135320728908,23868740541178),(1498,31303186532193,12965528814727),(400,30310561168325,15847387033864),(147,30185322504490,23322941726258),(557,34164698223918,23573683433854),(2028,4223185555589,33224381279766),(889,8606299241513,28758268026583),(1057,1232849217388,3767827026435),(3955,28251880878094,33229106221890),(2753,18024662216904,11914073177103),(1787,6983289782161,19918653113147),(3191,31090824015099,18496431997612),(2567,15126443923230,23463892940872),(3504,1737644783612,17899249923998),(1726,16922227601432,2093161579273),(2078,4250923687426,10358250337936),(3414,17704593162238,25609509342342),(1581,8410833975027,26115833792303),(2352,698631819041,22721158593083),(1438,18895815838897,25690972519467),(2188,1874382785717,5264044565662),(2397,32126093563426,13044584925582),(1670,3996948809278,32370695716728),(2394,4412397511512,15984388106766),(952,34197613981927,3805869867135),(3704,19034700910355,19696427292005),(1380,28554992131445,32397545554455),(2794,2159433643371,22691736134893),(3751,7766812019486,22856615408759),(3805,4300109804968,14781548419856),(118,31231003457817,10576592862458),(3508,4195396256773,6578375864837),(1146,8423166605075,16971381609569),(4060,9632716882633,27519197396737),(2482,31301385642970,24821373555175),(2750,4521767558259,3775570871946),(2850,32396180246680,6376805957068),(669,17149836645461,19485212123478),(2862,20085966923508,20261693482819),(3526,14086902407249,13790021744240),(1337,26616126788981,3514826096370),(3952,8732834154152,9527379262712),(2220,21746572988201,1882842278879),(3706,18285940370072,4805520968490),(2343,1792818064922,16840747632230),(2332,11366514555315,9545585052369),(427,28835450490111,24469490385299),(2924,30150678186008,18110884526223),(2685,27273277838052,30796436400458),(865,1624042511583,33248771472449),(2593,1752881922389,15768557270830),(3407,16986889503111,28469368954595),(4048,1163827442475,2438560927692),(2350,25077688904269,17520687228050),(1094,18133721840698,35033390603854),(1168,17242155315152,5330536012807),(510,5524684706713,20763033643887),(260,2522496912709,23974935434206),(1975,13573605432527,19856117786824),(3498,13708019114362,32018031931137),(2617,10701283018503,3945903661622),(4055,9321628805075,24563711873038),(1981,34759991017454,19950935566820),(363,15081042259722,23576865008777),(1410,4488772348112,13764267740519),(3280,122645050056,34603760148290),(273,25442166674693,4521521239214),(1682,27983345043460,21387184427922),(3675,19937581361211,30241493819943),(618,1508300413702,28082207379617),(83,16215104744493,19164975745550),(1204,22881886813788,5993745407901),(1750,19047246325646,6294568211516),(3149,22399887673000,30559560223993),(1701,1528154349994,13001940393631),(3575,31192727952537,10311278727186),(488,1865869486865,29635403567025),(182,22077731433778,15654310357359),(2479,26742597339807,14331838574811),(2518,11084034473134,28660099109267),(3120,33433831525486,11117020962897),(185,14717539192578,31883915664638),(1548,629044517573,10894541272067),(2943,7693339051899,17517598104336),(2402,9502769062800,18618584343718),(1356,20756267703028,24875104665117),(3609,28256897278429,31513460979081),(3777,7895974772475,23492869860055),(4017,4584559138397,1062935996268),(1144,991620628919,6702731820364),(2071,11458699946886,22311181865339),(967,34086467791115,3779581412000),(4090,19670511502791,26597746582220),(148,30622218815362,8227705372038),(1269,4270323545577,6092376202226),(30,24298623473381,21992481570866),(316,33037417349073,6998479701299),(443,25738936798265,27518686268555),(2457,29900111859642,7454042649542),(2194,18656854077832,28591756470662),(129,13244787803674,32583771311130),(3887,3821093081302,33310245750442),(809,11204426076549,3927508028568),(3979,18715594200007,9966755097742),(1671,28553385537728,23136812823851),(1195,25213982432193,5372540447146),(2501,16660199192026,16437422186901),(1079,8302788189844,3121549484469),(640,13678501480907,32494104552400),(2826,18545859106419,897865520255),(174,19851733115266,21755555117334),(4014,23193249886901,17799346979218),(3555,13223690917990,17540980741311),(1392,28828589949623,663739435712),(1286,12013124404416,11952592575038),(1476,29991076028439,11550554838125),(3927,893874106120,12098366720784),(567,4049483901518,24398397782031),(3673,16955128727119,2830960505573),(3530,24502084830518,29522996558100),(1544,10011364375164,27279919113078),(1886,10533746924067,1197982238865),(3564,3125871817520,2816278569855),(2131,35051383877964,34977095763040),(1582,19833160043150,35108538397602),(2638,18612289420914,7219009722831),(3551,8386847741703,2228794852025),(2440,19508199919124,7038856373350),(2790,3516500027993,24594859743764),(2291,19468805700161,7772846481990),(421,19353385227924,11113163461446),(2541,30590149711785,27685827866020),(3985,6350383927760,14371143974232),(3853,2722270786122,29738688317183),(3324,35125282470178,24834361199296),(2077,22725444079883,13774650844610),(1112,15978351937260,16653723406788),(1767,24634283060718,2391005192627),(2599,33164678936261,29968295092909),(2951,8896568327277,7333322127943),(2932,21089867700792,17208427462100),(974,33030002060597,821647214973),(3836,19582260362857,16099532031020),(1792,34000757346246,24325651511637),(4006,13203087068989,15424951808193),(1058,8278550792802,16021003638185),(2135,32706060237384,1313827967336),(1242,29679997112600,9031112309870),(2247,34027941016099,29864483573314),(1389,14607873633441,15751238392156),(47,20000334857275,12719671623441),(3230,20400047182304,14137299208245),(4045,32507206684790,34120181614907),(2376,24122757227888,28290961177536),(1290,5495340737002,9101933327191),(1543,14111729029492,13008524705905),(2523,31228266551133,30095452072816),(2414,5717242827293,18783867617751),(2590,17519583319101,5597181191833),(546,17011283792581,782582930526),(247,24584034663802,20565036838677),(2595,33451426889742,17718474177262),(2570,20634925790372,22398977187746),(1362,30192412821249,4896380754493),(1910,4793982843151,21415179682120),(1446,26458146834496,15574273970187),(2783,5154816226086,6500391234565),(3758,18140162098217,29609761024355),(1445,32887916845301,14182078341786),(2494,29958394632729,11181724115702),(2896,18930889264555,1157097445367),(1143,27427461116521,25124284980109)]
def ops : ℕ := 0x400060000000800500040018003800800120028006000b001a0040007000f0022004c00a0012002a005c00c00160036006800c801d00380090010801f003c00880118025004000980138029005400a0015ffff005800bc016802e006000c40190035006600d001b8038006c00e801d803c007200f801e8040007e01040210043008c0114022004700900124025004b00980134029004f009c0140029805100a8015c02b005900aa016002e005a00ba018002d806100bc018c02f806200c801a80338068fffe0194034806600d601bc036006d00e201cc037007000e401d403b007400f001dc03c807a00f801f403d807e010201fc0400083010802140410086010e0220045008c0116022404700900123fffc049008f011a025004a8093012c026404d80970130027004d009e013e0284051009d0140028c05300a4014e02a005280ab015202a805700ac016802bc05880ad016602c005900b6016e02f005c00b5017202e805f00bb018002f405f80c20182031006180c7018a03180647fff0192033006780cd0194033806880d401a0034806980cb01ac035406b80d901b6038006d00d801b8037407100df01d4039007080de01c603ac07280e601d0039c07480ed01d803b807880f001e403ec07affff01de03cc07b00f701f803f407c00f901fc03fc08180f401f404080808105020004100838108020c0428085810902180438087810d0228044408801130232044808a8116022e046008d011c0236047408f012102440494090011f0248048c09301290254049c094012c0257fffc0968132025e04c00998134025c04d409b0139026204e009d0137027804ec09e813e028804fc0a38140028205080a18145028c05200a4814b029805340a7014f029405440a8015202a605600aa815402adfffc0ac815b02ae05700ae815a02c005780af816202c2058c0b3016402d005940b3816902da05ac0b6016e02d405c80b7817002e205d80b9817402ea05e40bb817802f405ec0be017d030605fc0bf0180030206080c20185031406240c30187031606300c40192031a063bfff818f032606400c88199032a06580ca0198033406740cb819b033806780d101a00342068c0d2019f035206940d301a7035006ac0d781aa035a06c80d801b1036a06b80d601b4036606f00db81bb037206e00dd7fff037a06f80e081bf036c07080e181c7038007100e481c5039007180e501cb039807340e701d003a607440e901cf03a807680ea81d803ac075c0ec81de03b8076c0f101df03c007740f081e403ca078c0f301e703d007ac0f501e903d807b40f801ee03de07c80fc01f303e207f3fff81f403ea07d80fb81f903f407f80fe81fb04000804101820203fe08101028207040c0834104020904140844108020c041c084c10582120428083c10a8217042c086410d82180434087010e821f043c0880110ffff044808881118225044c089c1168229045608a81170228046608b01188232045e08d011c0235046008d811b823b047a08e811c8242047808f8120023f048a091812182410488092412402470494092c126024d049c093c128025904a20950129025a04a6095412b7fff04ae096012f025b04b80988130025f04c6099412e826104cc099c132026a04d009b8134826f04d609c0136026d04e409d4138827304e809d813b827804f409e413e027b04fa09f8140027f05040a04142ffff05060a101430287051a0a24145828c051c0a40149028a05100a3c14a0291052c0a4c14a829705320a7014d029805360a74150829e053e0a8015302a205460a9015282a8054e0aa815882ad05520aac15602b4055e0ab815802b2056a0adc15982b905700ad815d02c6fffe0aec15e82be057e0af016002c305820b0816202c705940b1416602c805920b3416802cb05a20b3c16702d205a80b5816b82d905a60b6016d02d505b80b7416d82df05c40b7817082e305c00b9017402e505ce0ba81737fff05d20bb417602eb05e40bbc17702f005ec0bdc17a02fa05e60bc417a82fc05f20be018282fb05fc0c0c18082ff06080bf41800302060c0c1c184030d06120c2c185030c06220c3c189031006260c3818a0315062e0c6818c031606320c6c18e0324063a0c7c18f0325fffe0c80191832706420c88193032a06500cc4196832c06560cbc1998329065c0cc019b033506640cd019b833a06700cec19e033e06720cf419f834106880d0c1a10340068c0d141a3834806940d3c1a4ffff06960d301a6834e06a00d601a9035106ac0d4c1ab835906a80d681aa835d06b60d7c1b0035e06c20d981b1035c06c60d901b4836506ce0da81b5836806de0db41b8037106d80dd01b7037206e60dd41bb037806ee0de41bd837c06fa0e081bf037a070c0dfc1c08380fffe0e0c1c20385070e0e201c4838a07180e341c5838e07220e3c1c9039007260e581cb839507280e641cc039b073a0e701cd039f073c0e801d203a207420e8c1d303a5074e0eb41d603b207500ebc1d583a90761fffc1d883b507540ed01d703b607660ee41db83ba07700ef01dd83c1077c0ef41df83c0078a0f081e403c4078c0f0c1e383c907940f2c1e683cc079e0f441e803ce07a40f4c1ea03d507ac0f5c1ec03dc07b60f641ee83de07be0f681f283e107c40fac1f303e007c60f93fff83e707da0fa01f503e907d80fc41f703ef07e40fcc1fa03f507ec0fc01fb83f808000fe41fd03fd07fc0ff01ff83fb08061008200840508081028203040708101024207040c081a1044205840f08241054209ffff082c104020a0419082e106020d041f0836109420e041e0840108420e8427084410902118426085010a8214842b085c10b42160430085e10c421a8432086810d821b8433087010e821d8439088810f021f0441087e1100223043d08861108223844508901128224844cfffe112c227044d089e1144228045208aa114c22b845808b2115022d045608b6117422f045c08be1184231046008c61190234846508d011b4233846a08d61198236046e08de11d0238047308e411dc238847608ebfffc23c847a08f611f823e047d09001204241047f090811e02438483090a1218244848d0914122c24704880918124024784910926125824b84920940125024c04990936125424d049c093a127825204a1093e128825404a50954129825384a3095212ac25684ac095c12bc25804b1096412d0259ffff096a12d825b84b8097412f425c84bb097812f825f84c00982130826184c50988131826384c80994133426584c909a0133826784cc09a2134826984d409aa135826c84d709b4136c26e84defffe137026c04df09c0138427284e209c6139827204e709d013a427504ed09de13c027704eb09e213b027984f409e413e427a84f609ee13e027d84fa09fa13f028004fe0a0413fc28085040a0c140c28505080a121430282850b0a22141c286850e0a1e144028905130a2c1457fff85140a32145c28d05180a3a147c28d85210a3c147029105250a461490293052a0a4014a4294052c0a4e14ac297052d0a5e14c829b85310a6014cc29a05350a7614d829c05390a78150029d053e0a7a150bfff853f0a82150c2a385440a8a15182a605490a9015282a685510aa0152c2a705530aa4153c2aa05550ab215602ab055b0aae15682ae055f0abc15842b005620ac8158c2ae85660ad415942b385680ad215ac2b6056f0ada15c82b805730adc15c42ba05750af215dbfff85770afa15e82bf057b0af015f02c0057f0b04160c2c205810b0a163c2c305870b12162c2c4058c0b1416402c8858d0b2416382ca85960b26165c2ca05990b3016782cd859c0b3e16682ce85a10b4016882d185a40b4bfffc2d305a70b5016ac2d485ae0b5a16c42d505ac0b6016bc2d985b40b6416d82db85b50b7816e02dc85bb0b7416f42df05c00b8a16fc2e085c30b8417102e305c80b92171c2e785ca0b9617342eb05d00b9c17302e905d10ba617542eb85d40bb417642f005dbfffe17742ee05d80bbe17882ef05e10bc8178c2f285e80bcc17a42f385ec0bd417ac2f805ed0bdc17bc2f985f10be417d42fa05f80bee17e82fb05fb0bf217f82fe05ff0c00180830086030bfa181030286060c0ffffc304060b0c18183430486110c201828309860e0c24185030a860f0c30186430b06170c34186c30e86210c3e188030e061e0c46189031386250c4c1888314862a0c6218a0315862c0c5e18b4318062e0c6418d031986370c7218e031b063b0c7a18e831e063e0c6a190431fffff0c84190032186450c88192032306470c9c1924326064a0c9a1940325864f0ca4195032886530cac196032b865b0caa196432d065c0cba197832f86620cc8198433006630cce199433486660cd419a0336866bfffe19b833786710cd819d833806730cf419c833a86780ce819dc33c867b0cf819f4340867e0d041a1434306830d081a1c344868a0d101a34345868f0d201a3034706940d221a4834986950d2c1a7834b86980d341a7034c869b0d3e1a8834e86a00d461a8435206a50d51fffc35306a90d541aac35386ac0d681ab435786b70d601ab835886b20d741ad835a86bb0d721acc35c06bd0d781afc36006be0d841b1436086c30d8c1b2436386ca0d901b1036586cc0d9a1b3836786d10da41b4036c7fff0daa1b5c36986db0db41b5036e86d90db81b5837006de0dbe1b8437206e20dc61b9437386e80dd21ba837306ec0dde1bac37686ee0de01bc437906f30de81bd437c06f60dee1be437d87e90fd41bf03f607eb0e001fbc3f707ed0fe21fd03f907f00fea1bfbfff87f70fe61fe03fb07fc0ff41fe43fd88010ffa1ff840107ff100820004030808100a201c404880a10062034405880e10182044408080f1026205040a8812102c207440e08181034205c40c881b103e208040f7fff104a208c410882210482098414082b104e20a8414882e105a20b04178831106820c04190833107020d441b083a106e20ec41e0839107a20f841f8840108421104208843108e21284228846109821204258849109a2138427885010a2214842a085610a6216042d06fffffe215442b885b10b8216442f085d10be2180430886210c62190432886610d2219c435086b10d021b8436086d10de21c443b087010e821cc439087510ee21e043e087a10fc220843c887f10fa21ec44008811109fffc4418885111a2218443888a11102224445888e11182240449888f112422504488895112c226044d889711322268450889c1140227444f08a4113e229845108a5114622a045508a7115622a445608b0115e22b845688b2116822c445988b7117622d845c88b8117a1c0c45affff117822e845f08bf1182230c46008c21190231046388c9118a233846308cc11a0232c46508cd119e234446908d311a8235446b08d711b2236046e08df11b4237446d88de11c2238c47408e011ca23984727fff11c423a847488e711d623b447608ef11e423b847808f111e623d047b08f911ea23e047d08fb11ee23f448008fc11fc23fc4808903120c24104838902120a2420484890b12142430486890e121e244048a09111224245c48a8913122c246048c891a1236247048e8702123dfffc48f8920124424844920923124c24944940929124e24a8496092b125a24cc497092f126024c44990934126a24d849e893b127224dc49d093c127c24e04a00941128a250c4a1093f128825184a489471297fffc4a4094c129e25344a70951129425544a9095012a625504ac095612b4256c4ab895912b825784b1895d12c2257c4b0096212c825944b3096c12ce25b44b5896812d225a84b7097612de25c04b8897212e625d04ba897812f425fc4bc897712f825ec4c0897e12fa1be84c1ffff130426104c00985131226184c40987131626304c5098d131c263c4c98991132026484ca0996132a265c4cd8998134826704ce899e133226684d289a3134426804cf89a1134c269c4d409ac135426ac4d489aefffe26bc4d809ad137426c44d989b2136826e04dc89b6136a26dc4de89bc137626f84e189c0138227084df89c4138a27184e389cd139427204e589c9139e27384e609d013a427444ec09d313a827584ec89df13b427544eb89de13b627704f189dd13c027844f10709fffe27944f209e713d027984f509e913d627b04f789ee13e027c84f989ed13e227d04fa89f813ee27d84fd89f913fa28104fd09fc13fe27f85010a03140028045048a06140a281c5050a08141c28305058a0f141bfffc5090a14142028445098a15142c285c50c0a1c1432286850d8a20143c287450f8a22144828845148a25145028985118a2c144e28bc5170a2a145628c05168a31146428cc51a0a36146e28e851c8a38147628d451f0a3c147e28f45208a401484290c5228a44148c1c20524ffff1490291c5260a4a149a292c5278a4e14a2294052b0a5514b4294852a0a5814ae296c5308a5314b2297c52f0a5d14c029705310a6414ca29985318a6814ce29a45350a7014d629c45370a6c14ea29bc536ffff14e429cc53a0a7614f629dc53c0a7914f429fc53e8a7e15002a0453e0a8215062a105428a8615102a245468a8a15162a1c5460a8f151c2a4054c0a9615242a4c54a0a91152a2a6854b8a9915382a7454d8a9f153c2a805518aa1154a2a905548aa615502a88556870a154e2ab05550ab0fffe2aac5570aaf15662ac45590ab615682ad455b8ab815782ae455d8aba15802af455f0ac3157e2b085620ac1158a2b185638ac915942b345658ace15982b3c5640ad115a02b485698ad515a9fffc56b0ad715b22b6056d8ada15bc2b7c56e0ae215ba2b905730ae015d62b845740ae315ca2ba45738aea15d82bbc5780aee15da2bc85798af515e82bd85788af915f42be057b8afd15fc2bec57e0aff16022c005820b03160a2c085838b0616102c245850b0b16181c38586ffff161c2c3c5890b1116282c405898b16162a2c5c58d8b1816382c7458d0b1f163c2c805908b1916442c8c5928b2716582c905930b2816522cac5968b2a165e2cb85980b3416622cc85998b39166c2cd459c0b3a1677fffc59b8b3d16882cf059f0b4116802d0c5a10b3f168a2d185a38b4916902d2c5a50b4c169a2d505a70b4f16a02d445a90b5516a62d5c5ab0b5816b22d685ae8b5c16be2d845ad8b5e16c02d885b28b6316c82d985b38b6816d82da45b50b6b16da2dcc5b7070116e9fffc5b80b6f16e22dd85b90b7516ee2de45bc0b7b16f42df85be0b8116fa2dfc5c00b85170c2e105c38b8217062e285c40b8c17162e245c78b90171c2e345ca0b9117242e4c5cf0b95172c2e605cd0b9717382e6ffff8b9f173a2e645d08ba2174e2e8c5d00ba417522ea85d28bab175c2eb05d98ba8175a2e985da8bb017642ebc5db0bb1176e2ed05dd8bb817742ee45de0bbe17802efc5de8bcd17822f105e10bc3178a2f185e50bc717922f385e58bc817982f405e98bcf17a21c33fff8bd217a82f585ea8bda17b22f5c5ec0bdd17b62f785ef8be017b82f985f08be417c42f8c5f28be717d02fa45f58bea17da2fb05f78bf017dc2fc85f88bf317ec2fe45fa0bf517ee2fe85fd8bf817fe2ff0600ffff18062ff86000bfd180e30106010c08180c30246028c0a181830406070c0b181a303c6098c111828304860a8c161830306860d8c171832307860e8c1f183830906100c221842308c6138c25184c30a46150c28185630b46160c30185e30c46190c38185c30d0619870f186ffffc61c8c35187430ec61e8c3c186c30fc61f0c40188c31086208c43188831146238c48189231286260c4e18a431346278c4b18aa31446298c5718a831606280c5618b2317862e0c5a18b6317c6308c5d18c1fffc6320c6518c631886330c6718d231a86368c6818d631b06378c6e18e231dc6380c7218e631d063a8c7818f431e463d8c7618fa31f063f8c851904320c6400c81190831f86430c89191032306438c8a191a323c6490c8b191c324064a0c931922325464b0c99192e1c2c38a8c981934327464e7fff1936327c64f0ca0194632886530ca4194232946538ca8195632c06560ca9195a32a86570cb1196632d46578cb4196c32e46590cb8196e32e865e0cbd197632f86608cbf198033086627fff0e20330c6638cc5198c33246640cca199633346680ccf19a233386690cd31998335466a0cd619b2335c66d0cdb19b0337066f0ce019c233746718ce219c8337c6728ce619ce33a46758ce819d433b46778cee19d833cc6780cf119ea33d86790cf419f033f067b871119f3fffc67e8cfa19fc33fc6808cfb1a0834006810d031a0c341c6848d051a1634206850d0c1a1a34386888d0f1a2034486898d141a2e345468c0d1b1a2c346468f0d1d1a34347068f8d221a42348c6930d201a51fffc6920d271a5c34946948d2c1a5434ac6968d311a5e34c06998d321a6a34d869b8d341a7234e069d0d3c1a7634f469f0d3f1a8035046a18d421a88352c6a30d451a9235206a38d4c1a9435346a78d4e1aac35446a80d521aaa35506a98d581aae35646ad0d5c1aba1c346af8d5bfffe35786b00d611ac835946b10d691ac635986b38d6b1ad035a86b60d6e1ada35bc6b80d741ae235cc6b90d791af635d86bd0d751af835dc6bc0d7e1afa36046bf8d841b0436006c18d851b0e36246c40d86fffe36286c58d8c1b22363c6c70d921b2036546c68d961b28365c6ce8d981b32366c6c98d9e1b3836686cf8da01b4436846d38da51b48368c6d48da81b4c36ac6d50dac1b5e36c46d80dad1b6436b86da0db31b6a36d86dc0db91b7636e86db8dbe1b7836fc6de8712fffe37006e08dc21b8637146e30dc71b8837286e48dc81b9a372c6e80dce1b9e37306e88dd51ba437506ec0dd31bac376c6eb8dd91bb437706ef8ddd1bbc37946f08de21bc037906f18de61bce37a46f50de81bdffffc6f70dec1be037ac6f68df21be237d06fd0df31bea37d86fc8dfc1bee37e06fe8dfb1bfc38146ff8e071c0038187048e021c0638207008e041c1438387058e0c1c1a384c7080e121c1e384470a0e1b1c2a385c70b0e181c32386870e0e1d1c3c388c7100e221c3e1c5c7108e241c4ffffc7128e261c5038ac7148e2a1c5838b47170e2f1c6038d47188e321c6838cc71d8e381c6c38dc71e0e391c7a38f871d0e3f1c8439107200e431c82391c7228e461c9239207250e4b1c9c39347267fff1c9e39407290e531caa394472b0e541cae396072c8e5a1cb6397072e8e611cbc397c7318e601cc439907338e681cca39ac7350e661cd839bc7370e711cda39c87398e7c1ce039d873a8e741cf039dc7400e791d0839e873e8e7f1cf639f87408e821d0a3a1874407131d0ffffc7418e891d183a387450e8d1d163a487498e8f1d203a4474a8e941d2c3a7074b8e9e1d303a6474d8e9a1d3a3a7c7500ea21d463a847530ea41d523a947538ea81d543aac7568eac1d5e3ac87580eae1d623acffff8eb51d683adc75c8eb61d703ae875f8ebe1d763af07608ebd1d803b107628ec81d843b0c7638ecd1d8c3b247650ece1d983b2c7678ed41da23b407690ed51da63b5876c0ed71db23b6876d8ede1dba3b807708edf1dc83b8c76e0ee21dd03ba47788ee71de61c507e9ffff1de43b9477b8fd21fa83f547eb0fda1fb63f607ee0fd71fb23f747ef0fdf1fc23f887f20fe31fc03f947f30fe71fd23fac7f40fea1fde3fc87f60ff01fda3fb87f88ff41ff03fd47fc8ff31fec3fec7fbffff1ffa3fe877a90001ff83ff880090021ffe400c8021006200a401c804100c2014402c8069009201c403c80890102024406080a9014202c405c80d10132038406480e901e2036408480f9020205040908111025204e4098811902c205240ac817902d205440c477a0716fffe40b88181033206840c881a9036206e40e481c103b207840e881f903e20824100821903d208841188239042208a412082510492098412c8289050209c4134827905320a8415882c105220be415482b905a20b7fffc82c905c20c24174831905e20c04194831106620c8419c834906820e041a8836106d20d641b8837907120e841dc839907620ea41e083e907a20f841e4839107f20f64200840908320fc42108411085210c42208449087211a422c846108e2114424084790911dec1c63fff9092212a424c84a1096212e426084d90992138426884e909f213c428085090a62144428c85390a4215c429485410a9215642b085510ad216042bc85990b2216242d085a90b7217642d885c90b8217442f885e10bf217a4303fff90c12184432086790c32188431886290c72198432486710ca2196433486890d221a8434086b90d321aa435886c90d821b6437086d10dd21bc438886f90e021ca439c87090e321c8439887410eb21d243b887610ea21e443c087690ef21e243cc77f871a21e9fffc87a90f621ee43e487c10fb21fa43f087f110021f443fc88111012206441088311052210441c884910b2218443c88691112214445488711102224445088c1113222c446888d91172232447088e911e2242447c8907fff2244448c8929124224e4498894112c225244a8896912b225e44b88991133226044c489b1134226e44e089d1135227244f089d913d227e44f88a09144228045088a19145228c45208a51149229845408a3914b229a454c8a7914e22a445448aa11551df41c67fff915722ac45608ad115b22ba45708ac915e22c445808b0916422be458c8b2916c22cc459c8b5116922d045c08b6916e22e445e08b7916b22ec45c48ba117322ea45dc8bc917a22fa45f08bd917e230046048bfffff230646148c1118a230c461c8c21188231246308c9118b231a463c8c71191232046548cb11982338464c8ca11992334465c8cd919e234846808ce91a1233e468c8d111a5235e46988d391aa235a46a48d591a8235846b88d911b0236246dc8da11b5236646e077d871c2373fffc8db11ba237646f88de11bd238047048df91c2238847188e191c5238e47208e511cc239c47248e791d1239647408e911cd23a8474c8eb11d923ae47608ea91da23b647708f091dd23c447788ef91e023c7fffc8f211e523cc47a48f411e723d447c48f591ec23da47bc8f711f023e447e88fa11f323ec47d48fb91f923fc47e08fd91fc23fe48009011203240247f49029204240e4818904920824164828908120c241a484890792112428486090a92132434485890712191df21c6c90f1217fffe487090d921d243e488c9101221244448a4912122724504894916922f244c48a8918922b245848b891a9232246048d091b1237247048cc91c923b2478490491f123a248e48f491f924424844900922ffff2492490c923124a2490492c927924c249c4934928125224a2494c92a925724b2496092a125e24b6496892b126024c64970932125d24be4984931126524ce4998934926824d449b0935926d24e449b8938127424e649d4938927624de49dc93c127f24f249e877e071dfffe49f493e127b25004a0493f128525044a109419288250c4a1c944928a251c4a30947928b25244a4094c9291251a4a5094a9293252c4a6894b929d25304a7c94d929c25424a8094f12a225464a9495392a425504aac95512a6fffe4ab095492ae255a4ac095792b225624ad495b12b425664adc96092b825724ae895d92bc257e4b1095e92c025844b1496312c3257c4b1c96492c825944b3096592ce259e4b3496892d325a04b5496912d725ac4b5096c12d925b44b6c97192de1dfa1c7c96e12e0fffe4b8496e92e525be4b9897112e725d24bac97212e825e04bbc97512ec25da4bb897a92f125e44bd097992f725ec4be097c92fd25f44bec98012fe25f84bfc980930226064c109829306260e4c389847fff26124c28985931126184c3c9869312262c4c50988131526304c4c98d131b262e4c6498e931c263e4c78990932326404c889939324264c4ca4994132c264a4cb4995932e26664cc0995132f26624cc899a9336266e4ce099a133e26724cec99f933c26744d0477c072126804cf49a17fff268e4d0c9a2134a26904d149a6934926964d389a7934626a44d309a8135126a64d509ab135526ae4d649ae935826b44d6c9ae136126be4d789b0136226c64d909b3936526d04d989b5136926d64db09b77fff26da4dbc9b8137326e24dd09bc137226ea4dd89bd137726f24df89bd937d27004e089bf938427024df09c2938627104e249c5138b270e4e0c9c6138d27204e389c89396271e4e4c9c9139527284e649cb93a127304e689ce139b27444e749cf13a01e021c789cf93a3fffe4e909d293a9274c4ea09d393ae27564ebc9d913aa27584ec09d693b127664ed49da13b627704edc9dc93ba27764ef09de93be277e4f0c9e013c1278a4f249e113c427904f289e593c7278c4f309e6ffff279e4f409e713d327a84f449ea93d627a44f649ec13da27b64f709eb93df27ba4f849f293de27c04f889f193e427cc4f9c9f513e927d64fa09f713ed27d84fd09f813ef27e44fc49f993f527ee4fd89fd93f927f44fe09fe13fd27fc5000a0213ff2802500c7810720fffe3c00a061402280a5018a04140a280e5040a04940b281c5034a0794122822504ca0a14162832505ca0c141528385074a0d941e2834507ca10142128445090a13942a28465094a131428285250b4a1594302859fffca188efe285c50c8a179434286a50e8a1b1433286e50e4a1c143d287e50eca1f144228785110a2094402890510ca231445288e5124a25944a28a05130a28944d289e5154a291453289c5150a2b145828b45164a2b945d28b65170a30145e28be5188a3194611e061c8ffff946628ca519ca32146828d451aca36946928d851b8a39146f28ea51c4a3a147028e651d8a3c147728f451e4a3e947b28f851f8a3f948029025208a419486290a5210a43948829125228a46148b291c523ca46ffff29205244a49149429265254a4b149729305264a4d149b29385274a4f949e29425280a5214a3294a5288a5494a6295452a0a5394ab295852b4a5794ae296652c0a5914b1296a52d0a5b14b7297052e4a5d14bc297652f8a5f94c0297a5304a6114c3298e5314782872429885318a657fff29965324a6694c829a05338a6994d2299e5330a6a94d729a25350a6b14d829b65370a6c94de29b4537ca6e94e029c4539ca7094e329c85394a7494e629d053aca7794ee29d453b0a7694f329e053c8a7b94f1fffe53d8a7c14f429ea53eca7e14ff29f253e8a7f14fd2a025400a8115032a0a541ca8215062a10542ca8695092a18543ca87150a2a2c5440a8895132a2a5448a8b95142a305464a8d951a2a385474a8f151f2a405488a9215212a465498a9715251e101c88a9415272a5654b3fff95292a5454b4a9795302a6454e0a9895342a6654e4a9a953a2a6e54eca9e95362a7c54fca9e15412a845500aa315432a885520aa395452a925554aa5154b2a985540aa7154f2a9a5544aa91556fffe554caaa15572ab25568aac155b2ab85574aaf155f2ac05584ab115632ac85598ab395682aca55a4ab5956c2ada55b8ab795742ae055a8ab895732ae455dcabb15792aea55e8abf95782af855ecabf15812b0c5608abe95842b10560cac395802b1256147820737fffe562cac5158e2b245634ac6158f2b225640acc15932b2a5658acb959a2b285664ace159b2b3a5678acf95a02b42568cad295a22b485698ad395aa2b5256bcad595a82b5856b4ad715b42b6456ccadb15b02b6e56c7fff95ba2b7256e0add95bc2b6a56f4ae015c32b7c56fcae095c62b885714ae415c92b845728ae395cb2b9c5730ae695d02b9e574cae895d22ba8575caec95d62baa5760aed95dc2bba5768aef95e52bc25778af115e32bc85780af315e82bd8579caf495eb1e0c1ca7fff95ed2bd457bcaf715f02be257c8af995f62be857dcafa95f82bf257e8afd95fc2bfa57fcb0095fe2c00580cb0116052c085820b0396062c125834b05160b2c18583cb0716102c225848b0996152c2c5850b0bffff2c325860b0d161b2c385878b0f961d2c405888b1096232c525890b1316282c4e58b8b15962c2c4a58b4b1516322c5e58c0b1996312c6e58d0b1c16352c7258ecb1b163a2c7858f8b1e96412c8058fcb2116472c885918b2196492c8a5920b25164b2ca0593078387351e165934b277fff2c9e5944b2996582ca85958b2c96552cae5968b2d965d2cbc5970b3016622cbe5984b3216652cc65998b3396682cd259a8b35966c2cde59b8b3816722cda59ccb3896772ce859e0b3a967a2cec3c37fff96792cfc59ecb3e967f2d005a0cb3e16842d0c5a04b4296822d0e5a20b44968c2d145a2cb46968e2d245a3cb4816912d265a50b4a96962d2e5a64b4d96982d345a74b4e169e2d405a84b4f96a32d445a94b5216a62d505a9cb5496aa2d5c5ab4b5616af1e3e1cdbfff96ab2d625ac0b5996b42d645ad4b5b16b82d725adcb5d16bc2d7a5aecb6096c02d7e5af8b6116c32d885b14b6396c82d8c5b24b6516cc2d965b38b6896da2f7e5b40b6916db2db85b4cb6f16df2f805eecbde17c12f7c5f0bfff97c32f7a5f10be317c72f925f20be297ca2f965f30be717d12f9a5f3cbea17d02fa65f54beb17d82fa45f5cbec97df2fb45f6cbee17e02fba5f78bf097e22fc85f9cbf297ec2fcc5fa8bf417e92fd65fb4bf917f02fdc5fbcbf997e32fe25b74790073a2feffffcbfa16cd2fea5fe0bfb17f92ff65fe8bfe17fe2ffa6000c0397ff30046004c019804300a6020c04980630146040c07980b30186034c07181130246050c0a9813302c6064c0b981d30346060c0d981f303c5b80c0e18223042608ffff9825304c6080c149824305060a8c18982c304e60acc19182e305a60ccc179830306860d8c1a9838307660dcc1c983d307460f0c20983f30846110c1f18453090610cc20184630a46124c23984a309c6130c26984f30966140c2896d61dd41c10c29ffff30aa6150c2c185930ac6168c2e185e30ae617cc2e985b30c26188c31986030c86194c33186730d261a0c36186b30da61a8c3a986f30dc61c0c38987430f061e4c39187330f461dcc3d987d30ec61f0c3fffff31006204c41187e310c6220c45188331086214c43988931166238c46188f31206250c48989631246234c4998953130625cc4d989c31326268c4f18a03142627cc4e98a2314c628cc5218a8314e6294c5498ab315462b0c5698ae316062bcc5a98b231685b8879107383167fffcc5c18b6316e62e8c5898b9317662f0c5e98be317e6304c6018c23188630cc6298c7318c6324c6418cb31946330c6718cd31a46344c6798d031a6635cc6a18d531ac6360c6d98da31b26370c6f18dd31be6387fff98e031c46390c7298e631ce638cc7518e831d863a4c7718ed31d663dcc7818f231de63d0c7998fb31e263e0c7a98f631fa63e4c7d18ff320063f0c8098fe32066410c81190532106424c839906321c6428c86190b321e6440c86991232286460c8896e31e3c1cecc8a9913322e6458c8cffff32346470c8e991b323c647cc9019213244649cc931924324664b0c92992e326664a0c951929325e64acc969930326264c8c9a9936326e64d0c9c993d327064e8c9d993f327c6510c9e7fff32806508ca09943328a651cca3194832986524ca5194f329c6534ca9194b32a2654cca8195432ae6554cab195832ba6564cae195b32bc6568cb0195f32cc6584cb1196832c86594cb1996732d265accb5196c32da65c0cb7997132e665b8cbc197532e45b84790873932edfffcb73997732f265d0cbe197a32fc65eccbe998032fe6604cc1198433066614cc3198d330e6620cc61989331e662ccc5198e33226640ccb199233266650ccd9995332e667cccc999c33306674ccf199a3340668bfff96e433466684cd219a5334e66a4cd419a6335866a8cd699ab336066bccd919ae336266cccda19b5336c66e4cdd99bc337066dccdd19bd337e6700ce099c3338e66f8ce119c4338c6728ce419cb338a6730ce799cd33926738ce899d233a0674ccea16e61e461cf7fff99d533b06758ceb99da33be6764ced99e033b86778cee99e133cc6788cf199e533d06790cf519e933ce67accf619ed33de67b8cf819f233e667c4cfb99f833e867d8cfa99f933f667f0cfd19fd33fe67f8d00ffff34066800d021a05340c6824d039a0e34046830d041a0a34166834d079a1034226850d091a17342a6858d099a1834326870d0d1a1d3436687cd101a2234426894d0f1a23344c68a0d149a2a3448689cd161a2e345668b4d179a32346668c0d1a1a3534625ba0793073cfffe68d8d1b9a39347068ecd201a3a347868fcd1f1a42347a6904d219a45348c691cd241a4f34886928d249a4b349a6938d281a5234986944d2a9a5634a8695cd299a5834b26968d2e1a5d34be696cd2f1a6134c5fffcd321a6034c66994d331a6834d6699cd349a6c34da69b8d351a6f34e069c4d3b1a7434f069e4d399a7234ea69f4d3b9a7a34f669f8d3f9a7c35006a04d411a8335086a14d441a87350c6a2cd451a8935186a3cd469a9235226a38d499a94352c6a40d4d16e51e481cfcd4c1a95353a6a5cd4dffff35326a80d4f9a9c353c6a88d521aa135506a98d519aa535546aa4d539aac355a6aacd571aaf35626ac0d591ab3356c6ad0d5b9abb35726ae0d5a9aba35786af8d5e9abf35846b00d637fff35826b10d619ac7358a6b20d651ac935966b34d671acc359e6b48d699ad635aa6b40d6a1ad735b06b44d6d9adf35b46b64d6f1adc35ba6b8cd701ae135c46b94d739ae835cc6b90d759aec35d26bb8d789aea35da6bbcd781af235e86bccd7b1af735f45bac7928740fffe6bd4d7c1afb35f86be4d7e9b0135fe6bf8d811b0036086c0cd839b05360c6c2cd841b0c36126c28d869b10361c6c3cd8b1b1336226c50d8a9b1236326c5cd8c1b1b36346c70d8f1b1f36406c74d929b2236466c9ffff9b24364c6c84d949b2a36666cb0d941b2f365c6cb4d959b3436606cd8d989b3836646cdcd9c9b3a36786cd4d9f1b4136766cf4da01b43367e6d10da11b48368a6d1cda31b4936966d28da61b4f369a6d4cda71b5036a26d48daa1b5636aa6d5cdac96ee1e4e1cf8dac1b5b36b9fffcdaf1b5a36c06d7cdae9b6436c26d98db11b6536ce6d8cdb49b7236d66db4db61b6836e26da8db71b6f36e06dccdba9b7636e86de0dbc9b7736f66de8dbe1b7d37006dfcdbf1b8137086e0cdc31b87370bfffcdc49b8237146e2cdc79b8c371c6e40dc69b9637266e20dca9b9137286e5cdcd9b9237306e68dcc9b9c373e6e80dd09b9e373a6e90dd11ba337546e94dd31bab37526e9cdd61bad37506ebcdd71bb237666ec0dda1bb1376a6ed8ddb9bb837765ba479507423773fffcddd1bbd37806ef8dde1bbf37846f0cde09bc4378c6f1cde41bca378a6f24de59bcc379c6f54de69bcf37a06f44de91bd737a86f4cdec9bd637b06f80ded1bdb37ba6f84def9bdc37c46f78df21be337ca6f9bfff9be937d66fa0df71be737de6fb0df51bf037da6fc4df91bf337ec6fd0dfa9bf737f46fe0dff1bf937f66ffce001c0138046ff4dfe1c0c38067010e039c06380a7028e041c0d38127038e079c0b38227048e099c1538207060e0a1c19382c705ce0d16f01e501d04e0f9c1cfffe7074e0d9c2038427078e111c23384c7090e129c283854709ce169c2b385270b0e171c2f386270c0e1b1c33386470d0e1a9c37387470e0e1d9c39387a70f0e201c3f387c7104e211c4438867118e22ffff388e7120e251c4d38967138e249c4c38a2713ce2a1c5038b67148e299c5538ac7160e2e1c5738b27174e2d1c5e38c27180e2f9c6538c4718ce359c6738c87198e341c6a38d271b4e379c7038dc71c4e361c7538ec71d0e399c7238ee71ece3c1c7938f45ba87958746fffe1d0ce3e1c7e390071f4e411c7f3908721ce419c81390c7228e429c8839167230e489c8d3912723ce471c9039267250e491c96392e7254e4d1c9839327270e4f1c9d393e726ce511ca03942728ce521caa394bfffce541ca90e8872b4e561ca7394c72b8e579cab396072c8e589cb3396872d8e5a9cb9396e72e0e5e9cbb397c7308e5f9cbc39867300e5d1cc739827314e641ccb398c7310e649cca39987334e671cd039a6733ce689cd439a47364e6a9cd639ae7360e6e16ec1e641d14e6d7fff39ba736ce6f1ce139c07388e6f9ce339c87394e731ce839d273bce739cea39d673b0e769cf139e073c8e771cf439ec73cce7c9cf539ee73f8e7c1cfb39f473fce7e1d003a0673f4e809d053a04742ce837fff3a087420e839d0a3a127430e871d0f3a1a7444e891d143a267454e881d173a347460e8b1d193a38746ce8f1d1d3a3e7484e901d223a4a748ce939d243a507498e949d2a3a5a74ace961d2e3a5e74c0e9b1d343a6474cce9a9d313a6e74e0e9c9d3a3a7e5bc479687473a7c74f0e9dffff3a7a7504ea01d423a867518ea21d4a3a8a751cea41d493a967534ea89d4c3a9e7550ea81d4e3aa4754ceaa9d563ab2755ceac1d5a3ab67578eae1d5d3ac47580eaf9d643ac67584eb31d653ace75a3fff9d6b3ad475b0eb79d693ae475d0eb89d753adc75c0eb69d733af675e4ebb1d773af075e8ebe1d7e3afe7600ebe9d833b027608ec21d873b0a7624ec31d883b187638ec59d8f3b207634ecb1d8a3b267650eca9d973b307648ec89d993b3a766cecd16ed1e521d23fff9d9c3b40767cecf1da63b44768ced39daa3b4876a0ed09da93b5676b0ed29dad3b5c76bced81db13b6476d4ed99db43b6c76dcedc1db93b7676e8edf1dbc3b7a76fcee09dc63b8a7700ee21dc23b8e770cee41dca3b9c7727fff9dcb3b9a7730ee79dd03ba27748eea1dd33bac7754eec1dd93bb8775ceee9dda3bb67778ef01de13bcc7788eef9de43bc67794ef51de73bd077acef49dec3be077b4ef71def3be277d0ef99df63bee77c8efc1df53bfa77e4efd1dfc3bf65bc8796074bfffe7800eff1dff0e927810f031e013c047820f039e033c0a7824f059e0c3c1a7828f071e103c1e7844f099e163c247850f0c9e1a3c2a786cf0b9e183c387878f0e9e223c407884f0f9e233c4a7898f121e283c541d2bfff9e2b3c4e78a4f169e2c3c5c78bcf181e343c6678c4f191e353c6c78e0f1c9e373c7478f4f1e1e3e3c7e7908f209e403c8a7918f219e443c92791cf251e4e3c90792cf279e4c3c9a7944f281e533ca47954f2b1e583ca87968f2b9e5b3cb27970f2e96ef1e5e1d33fff9e5e3cc6797cf309e603cc87998f339e653cd279a0f351e6b3cda79bcf311e6c3ce879b8f381e733ce479c4f3f1e753cec79ecf3b9e783cf279e8f3e9e813cf879fcf411e833d007a10f431e853d1e7a28f44ffff3d107a44f461e8b3d207a1cf491e8e3d2a7a34f4a1e973d307a4cf4d9e963d327a70f4d1e9d3d3c7a7cf501ea23d4c7a8cf529ea43d427aa0f539eac3d527aa8f559eae3d5e7ab4f581eb13d667ac8f5a9eb73d687ae8f5d9eb63d7c7b10f5e1ec93d865bd0797074e3d8a7b23fff9ec73d947b18f669ece3d967b3cf661fa43f567e94fd39fa63f527ea0fd81faa3f587ec4fd99fb43f5a7ebcfd91fae3f6c7edcfda9fb83f747eecfdc9fc03f787ef4fdf9fbe3f827f0cfe11fc53f89fffcfe39fc83f947f24fe59fcc3f9a7f38fe31fcf3fa27f48fe99fd53fa87f64feb9fd83fac7f6cff09fdf3fb87f78fed1fe33fba7f80ff11fe43fce7fa4ff41fe53fcc7fa8ff61feb3fda7fc0ff91fee3fde7fd4ff99ff63fe87fc4fff9ff73ff27fe0f6817071e601d43fff9ffe40007fe8ffd9ffc4002800d00120054008801d003200d40148025009200b401e802100a200e4020804d008a01a402a80590062018402e806d00ca01c403a8079010201f4042808d0112024404a8099013ffff405080a5016202b406680bd017202d406080d10192039406a80c501b2037407680e901c203c407a80f901fa04340828111021204540908101023204740968125025204c409c8135027a05040a48161028a05340ac815102d205b40b2815502e205e3da45bd8799874d40be8183fffa06140ba8189032206540cc81a1035206740d8818d034a06b40e081cd036a06e40de81c5039207740e881d503c207940f481ed03b207d40fc820103e207f41068205042a08641048225043a0884117fffd046208a411c8235048a092411e824d0482094412a825904ca0974130826d04e209a413a827904fa0a14144828105320a341508291052a0a9414e82b1056a0aa415682c1057a0b2417282cd05720b4416a82e105da0b6416e82f105ea0be417482fcf68970a1e621d3ffffa0c14180830906220c3418e832106720c5418c8329064a0cd4196833106820cf41a2836506a20d341ac834906ba0da41b0836d06aa0dc41c0837d070a0dd41c88389071a0e541d08399073a0e941e083b10757fff41d683d5076a0ee41e483c5077a0f341e883d907f20f841f2840d07ba0fb41f483fd07ea0fc42008409080a104420c8415084210d421c841d084a10c42288429088211142168379058a08440ae80a8ffe9fd0421e844908aa1134234845d08c211c3da85c3479b8753422c846ffffa11d423c847d08ca12442408485093a12842448495094a126424684ad095212c425a84b90982132425e84d5098a134426c84cd09c2139426e84f109d213b427c84fd0a0213d428285090a22145428c850d0a52147fffe85250a6a148429885450a7a14b429c85490a8215642a685550aa215a42b0855d0ada15942b885750af215f42c285810b1a16542c485910b3a16942d085b10b3216b42d485b50b7217142e085bd0b9217342ea85ed0ba217642ee85e8f6997081e681d50b6a217cfffe85e10bf217942fa85fd0c12181430086110c3a183430c86290c2a1894310862d0c7218d431886410c921914328864d0c7a195433086650cb2197433686750ce219a433c86810cfa1a3434486910d3ffff434286a50d421a62daa86950d5a1ad435486b90d621af436086d50d8a1b2436686d10db21b7437086e50dda1bc437486f50df21c7437e87010e0a1c5438c87090e4a1ca4396870d0e421c4439887350e721cf43a087450e921d343a887610eaa1d63dae5c2479b0751fffe87650eba1da43b8876d0eea1e343bc87850efa1e743c087a50f121e843c887950f321eb43de87a90f6a1ec43e487b90f8a1f443e087cd0faa1f643f287e10fba1fc43fa87fd0ff2200440287e9101a1fb4409fffd1012205440e8821104a2064414882d107a20c441a884110722114426884910c22154428885d10b22194434886d10ea21c443c887d11022214444888d113a225444c88a51142224446088a9116222e445a88ad117a232446888c511aa233446e88e8f6b17111e741d54b8622383de1fffd11b2239447688f111ea23e4480890d11fa24144888909122a2474490892d123224a449289351282251449e8931127225344aa895112b225944ae894912da25c44ba897912c225f44c089691327fff3db65c2d134226344c48995130a26644d289a9135a26744d889b9136a26f44e489c5139a27444e089d913aa27744f489e513c227c44fa8a0513f228344fe8a0113da28445048a19143a289450a8a21145a28a451e8a35146229445208a39148a2923de25c3879a8757fffe7b61149a296452e8a5514c229945368a6914e229d453c8a8514fa2a245468a9115022a6454a8ab515422a745528aa9155a2ac455e8ac915722b045628ad515a22b3456c8af115ca2bd45708af916022bb45748adffffa2c23de88afd16322c345828b11163a2c545908b2516522ce45968b45166a2d245a08b51167a2cc45ac8b4d16aa2d745b28b6d16ea2dc45bc8b6117022da45c28b7d17122e345ce8b91172a2e645d28ba117522eb45d88bb517722f145de8bd0f6e17131e721d891790eebfffe8bd917ba2f045ea8bcd17c22f945f48bf117da2fd45fc8c0917fa30146068c11183a30546008c25184230646148c2d186230d461e8c41187231246288c4d188a317462a8c5918ca31b46308c7118d231d463c3ced18fa321fffe8c911902322464c8c95191a32746528cad195232c465c8ca1196a33346608cbd198a33446648cd519b2339466e8cf119fa33a46768ce11a1233d46828cf91a2234046868d151a3a346469a8d211a6234b46928d391a7a3523d705b3c77306fd46a08d4d1aba34a46b3fffd1a8a35446b68d551ab235c46b08d691af235d46be8d811b1a36446c28d891b4a36546ce8d991b5a36846d88da91b7236d46de8dc11b9237146e88dd91baa37846e68ddd1bca37a46f68dfd1beffff47008df11bf238147068e091c22385470c8e1d1c4238b47148e251c6238e471a8e3d1c8239147268e491cba394472a8e691cb239d47388e6d1cf239847328e811cfa3a247428e8d1d223a6474a8ea91d4a3a8474e8ead1d623ad475c8ec0f7917181e781d4bfffa3b2475e8ec51d9a3b747708ed11dda3b5476c8ee51dea3ba47788ef91dfa3c447808f051e2a3c747868f191e123c847928f291e623d1479a8f391e823cf47968f511e9a3d547a48f591eba3d947b08f791ed23db47b9fffd1eea3e247be8f911f0a3e647c68f9d1f2a3e047d28fa91f6a3e847d68fb91f623ef47e68fc11f8a3f247ea8fd91fba3f447f08fe51fe23fd47f48fed1ff240048068ffd200a4024808901d202a40848169019204a40f48149031206a4103dea5c4079c0756fffe7b692072414482c905d208a4124826905520d24184832906d20f241f483a9081211a41c484890852112427484a90992142429485890a9215a42d485c90c12192433485e90d121ba436486290e121d24354877fffd21c9ef3487890f52212440487e910d220a43e48889115223244a4892911d226a4484896913d22724504898914d229245148b0915122aa45648ae916922ca45f48b69171230a46048bc9175231a46448ce9189232a46848cc91a5236a46b48d891a8f7c170f1e7e1d8ffffa46e48e891c5239a46f48f491c1239247548ec91ed23ba47948f0920523ea47e490091f1241247f49069211243a48649109215244a48e4914922d246a48f4918924124a24914924924d24b2495492e926124cffff4934927d24e249d493c928125124a449469285253a49b494c929525424a9495492b1256a4af495692b925824b2496a92dd25a24b1496692e525da4bc497a92d925c24ba497e92f9260a4c44990932526024c349849319263a4ca499a9315265a4cc3dfa5c487a70764fffe935126724cf49a09349268a4d549a6937526b24d749b0936526da4da49b8937926fa4e149c49381271a4e849c89395274a4e649d4939d275a4ed49d893bd27724f049e293c9279a4f449ec93d527ba4fb49f293f3fffa4fa49f093fd27ea4fe4a029401281a5064a049411282a50a4a10941d286a5094a169439288250c4a229449287a5144a2a9461289a5194a2c946928ba51e4a369471290251d4a3e9485292a5224a52949929225234a5494ad293a5284a5894b8f7b17151e981d95298ffff4a5a94c129797174a6494cd29a25354a6c94dd29c25394a7694f529e253f4a7494f92a025414a84950d2a3a5444a8a95212a325494a94952d2a6a54c4aa6953d2a725504aa295592aa25524aaa95692ac25572e29fffd2aca55b4ab895792aea5614abe958d2b025624ace95992b2256b4aca95a12b4a56e4ada95a92b625754ae095bd2b8a5734ae895d92bba5784ae495e52bd257b4b0095f12bea5834b0495f92bfa5844b14961d2c0a5864b0a96212c4a58e3dee5c587a687664b19fffd2c6a58b4b20963d2c8a5944b24964d2cb25974b2a966d2cc259a4b3896792d025994b3a96852cfa5a44b4696892d2a5a64b5696b92d3a5a84b5296b12d525af4b6096b52d8a5b84b6496cd2da25b64b6e96e52daa5bb4b7896f7fffa5ba4b8296f92e025c24b7e97112e1a5c54b9297212e525c64b96971d2e6a5ce4b98973d2e825d14baa97492ea25d34bac975d2ec25d94bb4976d2eea5de4bb8977d2f025e24bc2978d2f225e64bce97952f425e94bd897a8f5c96d81dd81c1bfff9ef94bd67bfd2f6a5ef4be297c12faa5ee4be897c92f9a5f84bf297d92fba5fa4bf697f130025fd4bfc980530525ff4c06981530326044c049825303a6084c169831307a60e4c209835309a6144c2298593091efafffe7bed30c26174c2a986530d261b4c3a9871310a61e4c40988930fa6264c4698a1312a6274c5298b1315a62e4c5498b5318262f4c6298c9319a6344c6c98d531c26394c7498ed31f26374c7898fd320263d4c849905321a6454c8c9911324a6483e025c647a987684c97fffd32726474c949931327a64d4ca29941329a6544ca4995932ba6554cb0997132d26594cb69979330265f4cba9991331a6624cc299a133326674cd29995336266f4cd499c1336a66e4cd699cd338a6724cebfffd33b26774cf099d133ca67b4cf499fd340267c4cfa9a0534126844d0c9a15344a6874d069a2d344268a4d1a9a31347268f4d209a4d3c926914f1c9e453c6a78f4f269e553c827974f309e513cb27a04f329e693ce279b4f429e793d127a34f3a9a50f7e171a1e7c1d9ffffa79f4f489e953d327a94f509eb13d7a7aa4f569e9d3d6a7b14f609ec93da27b34f6c9eb93daa7bd4f6e9ee93dda7bc4f7c9f053e027bf4f849f0d3e327c54f8e9f293e6a7c44f909f253e5a7d34f989f413e727d1fffe9f3d3e927d64faa9f5d3eca7da4fa89f6d3ef27dc4fb09f753f027e14fc49f7d3f427e44fdc9f9d3f1a7ea4fd29fc53f5a7ec4fde9fc13f6a7f24fe69fd13faa7f94fee9fe13fda7f64ff49ff53ff27ff4ff8a001400a8075004a00d40326923dfc5c6c79e87694d2dfffcb8e26975008a025406a8055014a021405a80c501ca045407a8105028a06940b2815502ea06540e2818503aa06d40fa820503ca0954112824504ca09d41428215046a0ad414a82e5054a0b141aa82d505ffffcb8f26984d36a0c9419a830506ca0d141c28395062a0dd41d283d5076a0f141f28415084a10d42228465090a115423a8495094a12d4262857509aa145427284f50a0a149429a85550a8a15942ca85850b6a16942ea85c50bca181432285f50c29a54f8197201e961da94317fff50c65c75437286750cca1a5435a87150caa1a9434287050dea1d143b287350e4a1d543ba87850f2a1f943d287c50faa1ed43fa8805108a205441a886510ea209442a8885116a225446a88c5114a239447ffff51225c7d44b28905124a24d44a2897513ca25544c289b5138a28944ea89f5146a299450a8a4514aa29d45428aa5140a2a5455a8ae515aa2bd458a8b25158a2c145aa8b35168a2d945ba8b95174a30145e28bd5176a2f945c28bf5182a309461a6993e085c847a7876dfffe9a7d462a8c85188a32546628cf5194a341466a8ce5196a345469a8d251aaa35946a28d751b0a36546d28db51b8a37d46f28dd51c0a385471a8e451c4a3a9472a8e751d0a3b547628eb51cca3a5477a8ee51e2a3c947aa69c51e1fffd47ba8f851f4a3e547da8f651f8a40147f28fd51fea409481a9015208a415483a9065210a425485290b5218a445486a90e521ea4494882913522aa45148b29185234a45d48ca91e5236a47148ea91f5246a4894922925524c9a68f6a96f51e141c95495ffff5250a4a934ea9275252a4b5498292e5258a4c5497a9325266a4d149b2935526ea4e149ca93d5274a4ed49f293f5284a5054a0293c5288a5214a5a9495286a5154a3294a5298a51d4a8295252a2a54d4ae7fff529e9a814aa295652aaa55d4ac295b52bea5654ad295d52bca5814b0a96352c8a5954b3296752d6a5894b4296952d4a5b94b6a96c52dea5c54b8297252e6a5d14baa97852f2a5f14bba97e52eca6014bea9815304a6154c1a9875310a6114c6269e3e045c8c7a8877052fffffd4c529864d4aa62d4c4a98d531ca63d4c82994532ca6494c8a993532aa65d4cc299a5332a6714d2299d533ea6794d029a5534ca66d4d0a9a25346a6ad4d629ae5354a6a54d829b1535ea6d14db29ad536ea6e9350a9b35365fffd4dc29b9536aa6ed4de29bd537ca6fd4e129c05388a7154e3a9c35390a7254e329cb5398a74d4e0a9ca539aa73d4e929ce53b0a7454eca9da53aca76d4e829d753b8a7754f029df53c2a7794f329e553d4a79d4f129e353d09a88f6c96f31e1e1ca3fffa9e453d2a7b14f6a9f453dea7ad4f729f053e2a7c94fc29f553e6a7d94fba9f953f4a7f14fda9fd53fea80d50029fe540ca8155022a085416a81d504aa0e541aa829508aa10541ea84950aaa0c5428a84d50c7fff542ca85d50d2a1b543aa86550e2a1f5442a8795102a225446a8915132a2b544aa8a5513aa2d5450a8a95162a305462a8c951a2a33546ca8d551c2a39546ea8e951daa3c547aa8fd51f2a425482a90d5202a44548aa919523aa485492a929525a6a43e0a5c887a8076e1ddea93ffffaa505498a94d52baa58549aa949528aa54549ca95552b2a5954baa9815312a5a54bca98552faa6454c6a9955332a6a54cea9a1535aa6f54d2a9c15362a6d54e4a9cd53a2a7154dca9d553b2a7854effffd53d2a7954f8a9ec776aa7d54fea9f95412a805506aa055422a87550aaa195452a8b551aaa415472a8c551eaa4954aaa915526aa5154baa965530aa6554d2aa05536aa7954faaa15544aa71551aaa95548aa755542aa6554eaaad557aaa555609a8cf8017281ea41dc55572aacfffeaac55552ab2555aaad1559aab85572aaed55baabe5574aaf155faabd5584ab11560aac3558aab015632ac95594ab1d5662ac8559aab39565aacf55a2ab495682ad355aeab5156b2ad855b2ab6956affff55b6ab7956faadd55c0ab715722ae155ceab995742ae955d6ab955752aee55e0abb1576aaef55e4abc557a2af355eeabd557c2af655f2abe957daafd55fcabf157fab005604ac05581ab04560aac195892b08560eac25585ab0a561aac3158a26a83e0e5c907aa076bfffeac39588ab13562aac5958c2b19562eac695902b1f5638ac6d58f2b1d5644ac8d592ab275642ac915932b285652acb1596ab2b5654acc159a2b315664acb9597ab33566cacd55a02b385672ace959bab3f5676ad0ffffab44568ead0559f2b425698ad215a2ab465694ad255a72b4b569aad3d5a92b5156aead415aa2b5656a6ad555ac2b5a56b2ad755adab5c56bcad815afab6156c4ad955b32b6456ceada15b5ab6c56dead8d5b72b7256daadc15b9ab7156e89ab0f8617251eac1db3fff8f0c2df0add55bb2b7d56eeade55bd2b7856f6adf95be2b7f5702ae095c02b83570cae115c2ab8a5712ae395c9ab875716ae3d5c62b885720ae355c8ab925728ae555cc2b9c5732ae6d5ceab9a573cae7d5d00f592e4eae915d0ffff5744ae8d5d42baa574aae995d5aba9574eaeb15d9abae575aaebd5dd2bb05762aed55d92bb7576caef15deabb45770aef95dfabbb5780af155e0abb95784af1d5e32bc95794af215e62bcd579caf2d5e9abcf57a2af415e926ad3dbe5be87888726fffeaf555eb2bd757a8af615ecabdc57b4af855edabdd57c0af795f12bdf57caaf915f1abe657d6af9d5f4abea57daafa15f72bf257d8afcd5fa2bef57eeafd55fb2bfa57f8afe15fdabf957fcaff55ffac055807fffd6012c015800b011603ac095816b0216032c0c581cb029606ac0f5820b0456092c13582ab05960a2c175834b06160cac1b5838b07d6102c215846b0956112c24584cb09d6142c2a5852b0b1615ac2e585ab0c56182c2f5866b0d561b2c3858649abcf8417351eaa1dcffffa6b1586eb0d161cac3a5878b0ed61eac3e587eb1096202c455882b10d6242c47588cb139624ac445898b1356282c5158a8b13d629ac5258aab15962e2c5758b6b16162cac5d58bcb16962fac6058c4b1856337fff58c8b1953572c6358ceb1a56342c6a58d6b1b16372c7158dab1c96382c6f58e8b1cd63aac7658f4b1ed63fac7c58f2b1f563f2c805902b209642ac875916b211641ac86591ab2216462c895914b2396482c93591eb249648ac945930b25564b26b03e125cdc7ab876f4d66b25ffffa6b24d6cb26964dac9c593ab2656502c9e594cb28564faca95946b29d6542caa5944b2b1655acaf5968b2b56572cb15966b2c16592cb5596cb2dd65d2cb85976b2f165cacbf597ab2f96602cc15985fffd35aa6b74d70b30d662acc4598cb31d6642cc95994b32d6662ccd599cb341667acd459aab34d66bacd959b0b35966dacdc59b4b37966eacdf59c2b3816712ce759d0b391672ace959c6b3b16752ced59ccb3b9677aceb59e4b3c1678acf559ee9ad0f8317381eb01dcbfff867f59e6b3d967cacf459f6b3f1681acf85a00b4056812d045a0cb425685ad055a0eb4296872d085a20b43d688ad125a18b45d686ad165a26b45568c2d145a32b47568e2d1a5a42b47968dad1f5a40b489692ad235a48b4a1694872a5a4cb49d6957fff5a5cb4c96982d2f5a5ab4c569c2d345a66b4d969aad375a7eb4f169cad3a5a84b4f56a22d415a8cb52969dad3e5a86b5016a82d475a90b5156a62d495a9cb52d6a6ad4f5aa2b5496a9ad555aacb5516aba6243c76594873486804d73fffd6ad2d5b5ab8b5796afad5d5ac0b5856b12d635ac8b5956b32d685aceb5a96b4ad6c5ad6b5b96b7ad735adab5c96b82d745ae2b5d56bb2d775af2b5e16bd2d7b5af8b5f56c02d835b04b5f96c0ad7f5b0e9ae96c27fff5b10b6316c52d895b22b62d6c6ad905b24b64d6c72d965b28b6556cc2d8f5b32b6756cd2d975b3cb66d6d02d9c5b3eb68d6d12da65b4ab6856d22da85b54b6ad6d4adae5b60b6d56d3adac5b68b6b56db2db75b70b6e56ddadba5b789af8f8797341eb81dd7fffadbd5b7cb7056e42dc25b7eb70d6e2adc05b88b7256e52dcb5b9ab7196e72dcc5ba4b71d6ecadcf5ba0b7456eb2dd35ba8b75d6f0ade35bbcb7a16f12de55bc8b7a96f3ade95bccb7ad6f72dec5be4b7b56f9adfafffeb7c16f7adf15be8b7d56fbadf65bf0b7f56fdadf95bf8b8016ffae015c06b819707ae0e5bfcb841708ae165c24b84d70e2e145ef2bdd97bbaf7c5ef4bdf57bc2f7b5f02bdf97c1af7f5f00be117c12f855f0cbe217c3af8a5f12be3970ba6bd3e165cd87ae8774fffe9a9d70aae185c3cb3e97c61f0a5f16be357c82f945f2cbe457c92f8f5f2abe4d7cc2f975f32be717cd2f9b5f3abe797cfafa05f44be917d1afa75f4abea17d32fac5f52bea97d5afaf5f5abec57d72fb25f61fffcf8facfd5c32bed135dae1a5f6abed97d9ae215f70bee97dcafb75f7cbef57de2fc25f7ebeed7e0afc45f86bf017e2afc75f8cbf257e5afc85f94bf317e7afd05fa2bf4d7ea2fcd5fa4bf557eb2fd75fb0bf657edafda5fb8bf757f02fdf5c369af0f86973e1ec01ddffff9ec15fbc5ced7f0add55fc4bf917f1afe55fcebfa17f5afe65fd2bfb17f6afea5fdcbfbd7f8aff35fe0bfc97faaff45feebfe17fd2ff65ff2bff17ff30005ffec011800affd6004c015801b006600ec0298062e1ffffec02180796f73d7ac04d805b00d601cc025808b0106024c05180ab0176034c05980cb01d603cc06d80e3020603ec085812b0186044c08d8123029604ec0a981730266058c0ad816b031605ec0d581830326068c0d981db0336070c0e56ec26bf3e405cfc7ad07781ebc9b056edffff4d80b77581eb0376074c0f181f3043607ec10182230466082c1218253042608ec125822b04b609cc131828305160a6c13d826b05860a4c15182b305d60b2c16d82e305a60c2c15d82f305f60c43d6ffffae1d4d849b0d8302e0460c6c191834306560ccc1ad835306c60d2c19d836b06f60e4c1cd838b06e60e0c1d183bb07560ecc1e983cb07860f8c20583eb07e60f6c1fd84030836108c215843b0866110c225845b08c6114c245846b08f5c409b10f94173d1ebe1ddbfffa6c64db6c24184bb08e612ac2518493093612cc26184cb09a6138c27584f309f6136c28985030a1614ac28d85230a66150c2a5853b0ac6156c2a985830ad6168c2c585930b3615cc2d585b30bd6172c2dd85d30b8fffec2ed36ca6c56178c2f985fb0c56182c301863b0c26186c311864b0c8618cc329865b0cd6198c339869b0d0619ec355868b0d661a4c35d86a30da61b6c36186cb0df61bcc37587030e161c6c39987230e561c4c3a187530eb61d8c3b971126de3e3a5cf07b10779fffe9b69712ae235c4cb89d873b0ed61d2c3c1878b0f261dec3cd87a30f661eec3e987ab0f861f6c3e588030fc61fcc3f587fb1036202c4118833102620ec41588731086214c42d887b10c6222c455889310d62269b83fffae245c54c45188c2e286220c45988cae2b6234c45d88e311e623ac48188db11f624ac489890b1236248c499894312a6256c49d898b12c6252c4b5897312f626ec4c189ab1346264c4e1899b1396274c4f189eb13b6280c4f989fb1425c529b70f8f173a1eca1df3fffb1411e807c398a2b1436288c51d8a431466292c5298a8b14c629cc53d8a8314b62a4c5518a6b15362aac5598aeb15962aec5698adb15f62c2c5618ae316662bcc5818b2316562c4c5a18b5b16c62d2c59d8b78f783e42c5b7fffb16a62e0c5b98bc317162e6c5c98ba317562eec5d98bd317b62f2c5f98beb17f6300c5f18c13181630cc6158c1b1876318c62d8c431846314c6258c7318d631ec6458ca31926326c65d8cab1966338c6698cc319e633ec66571626df3e2a5ca47a1875afffec6818ceb1a36336c6918d2b1a86342c6898d3b1a66352c6a98d631ab6360c6b58d7b1ae6362c6c98d9b1b4636cc6d58dbb1b86376c6e98de31b9637ec7018df31c1638ac70d8e131c6638ec7218e231c96394c72d8e67fff639ac73d8e831d1639cc7498eab1d663a6c7518ec31d763b8c7818ecb1db63bcc7698eeb1df63c4c7858f431e363c8c7998f3b1e563d2c7ad8f631ed63dcc7c18f8b1ef63e4c7cd8fa31f663f0c7dd8fab1fb63f4c7e58feb2015c5a9b74f9117401ec61de98fe3203fffec7f98ffb2006404c811902b2066410c82d904b2076418c839906b2106414c83d9093211642ac84d90c32166428c86590d321b6438c87990fb2206446c875910b222644ec891912b228644cc8ad9163229fffec8a991732346460c8b5917b2316464c8d5919b2396474c8ed91b3237647ac90591e3238647ec8f992032426490c90d922b246648ec925925324b6498c941929324d649cc945929b25664aac965927b25464b0c95d92db25a64b8c97571826e13e465d047b0877bfffe9b89718b26064bcc989932326164cac98d933325f64d0c99d935b26964d8c9a9936b26e64dec9c193a327364e4c9d593c327764f8c9fd93d327964f6c9d9940327d64fcca059413283650cca11943b2856517fffd94626e55c5cca25945328f651cca21948b2906524ca51946b295652eca6594d32936536ca6194e3296653aca7d95032a36542ca9595132a4654ecaa195332ab655ecaa595632aa655ccab595a32b16560cacd95932b6656ecad595db2b95c789b8cf9217421ef21e3d3727fff4dceb81595e1f25657ccae195eb2c16574cb0995fb2c56580cb0d96232c66590cb25963b2cf6594cb3196732cd65a4cb5196832d365accb4596ab2d765b6cb7196f32da65bacb7d96cb2d865c0cb99970ffff4dccb8bd9711edd4d4ccb8d97232e565d0cb9d974b2ea65dacbb9977b2f065d6cbb197ab2f265e2cbd197bb2f365f2cbd997d32fb65f8cbf997eb30365fecc05982b3026600cc1d984330c6608cc25983330a661ccc2d986b30f6620cc4d70426eb3e4c5d207b307813dc8b8f99897fff6622cc5198ab316662ecc6998f33186632cc71991331d663ecc8598db3236648cc999903328664ecca5995332b6658ccb599733326660ccbd999b3316668cce199ab336667ccce599bb33c6674b8ecf95b33f6685fffd99eb3446676cd019a0b3466686cd159a3b3496690cd299a6b34b669ecd399a6335166a0cd599a9b35466aecd619aab35966b4cd6d9af336266bacd819ae335f66c2cd8d9b2336866cacd9d9b3336966d6cdb19b5336d5c809b20f6f16fc1e121caffffa6e95c66b8c99b7b37066dccdd19b9337966eacdcd9bb337166f0cddd9bd337c6702cdf59bdb37e6706ce099c03384670ace1d9c433866712ce299c5b38c671cce3d9c6b3906722ce499c9b3956734ce599ca26e8fffeb8d171eb3976736ce799cc33996738ce819d0b39d6744ce8d9d2b39f674ccea19d233a76754cea59d5b3ad6762ceb99d7b3b36760cec99dab3b8676eced19db33b96774ceed9de33be677ecf059deb3c26788cf019e2b3c66786cf1d720a6ee3e4e5ce47b2077d4d8ffffd71f9ee16790b90d9e4b3cb6794cf419e6b3cc67a8cf399e8b3cf67a4cf5d9e9b3d667b8cf559ed33d867bccf859edb3df67c0cf759f1b3e267c8cf9d9f433e567cccfb19f533ef67e4cfb59f5b3e967dc9bc1703ae453e21fffd9f9b3f067eccfc59fa33f867f2cfd59fbb3fa67f6cff1a0133fe6806d0019feb3ff6802d015a0234096810d029a05b407681ad041a06340e6824d055a07b4116826d051a0b3418682ed069a0e341f6840d065a0f341b5c889b28f7016f91e1c1c9ffffb4224d92d075a11b4256842d091a1334276856d0a9a14342c6852d0b5a17b42e6860d0c9a18b434686ad0dda1b343b6874d0f1a1cb43f687cd0e1a20b440687ad119a2134436888d115a23b4496890d12da25344c689c9ba9a27ffff689ad159a29345068a6d145a2a345568aed165a2d345868b6d171a2f345d68c4d191a30b46368bed195a33b46968d0d199a35346d68d6d1b1a37346f68e0d1cda38b47468ead1c9a3c347968eed1e9a3b347c68f6d1f572126cb3dc45bec788072efffed1f9a40348168fed211a413485690cd21da4534886916d239a41b489691ed231a4834916924d24da4f3494692ed259a4d34986932d289a5034956936d27da50b4a3694ad271a54349d694cd291a5734a9694ffffda5534af695ad2b1a55b4b0696cd2c5a5934b36978d2d1a5ab4b7697ad2e1a5cb4be6976d2fda6034c36982d309a6234c5698ed321a6334c96998d335a67b4ca69a0d349a65b4d3699cd351a68b4d569acd369a6c34db69aed365a6e34dd5c8c9bb4f9497431efa1e53fff8f1369c2d389a7026cd69bcd37da7234e869c6d395a7534e669d2d3ada7734ec69dad3bda7834f169e4d3cda7ab4f469eed3d9a7c34f969f4d3eda7e34fd69fcd409a80b50369fed401a8235076a10d415a837fff4dd8d425a868f146a14d44da85b50c6a1ed439a8835156a22d449a8b35176a32d469a8e351f6a3ad46da8c35266a3cd4a1a9135206a42d491a93b5236a56d4b1a92b5296a62d4a9a96b52f6a66d4c1a9db5366a6ed4b9a9935346a6ad4e1723a6ef3e5e5d107bd0790fffeb929a9cb5406a7cd4e9a9eb53c6a7ed50daa135446a8ed515aa4b5466a90d535aa5354c6a9cd541aa5b54f6aa4d54daa8b5546aaad561aab355e6ab2d56daad35576abad571aafb5636ac0d595ab0b5626ac9fffdab335676ad0b925ab5356c6ad6d5c1ab4b56f6adad5c9ab9b5716ae8d5ddabab5766afcd5e1abd357b6af2d5fdac1357d6af8d601ac0b5836b08d615ac3358b6b0ed625ac4358c6b14d635ac735906b1ed645acb35926b2ad661aca35935c969bd4f9517451ef61e497247fff5c9ab931acbb59e6b32d67dacd359d6b40d685ad135a36b4cd695ad3b5a46b52d6a9ad635a86b56d6b5ad835ae6b62d6bdad935b36b6ed6d1adb35b56b76d6e5adc35bc6b74d6f5ae135c36b80d705ae235bffffeb93dadf2e505c9cd715ae5b5c66b92d741ae635c76b94d735ae735d46b9ed745ae9b5d26baad75daee35dd6bacd769aec35d96bb6d781af0b5e26bc6d779af3b5df6bc8d795af335e86bd2d7a9af5b5ec6bdad7e1afbb5fa6ec0d7f572926f43e5c5d187bf07914d9dfffd36635f96bf6d7f1aff36006ec2dd7dbb1b7626ecadd99bb237696ecedda9bb6376b6edcddc9bb437736edaddc1bb8b7746eecddbdbbab7796ef4ddddbbc377d6ef6ddf9bbfb77c6f0ade01bc0b7826f08d80d378b5ff6c09fffd35536026c02de25bc3378c6f06de3dbc5378d6f22de39bc8379a6f24de4dbcab7946f2ede59bccb79d6f30de79bcdb7a06f38de7dbd237a16f44de95bd337a76f46dea9bd437a96f5adeadbd637ae6f5edec5bd836055caa9b40f7196fd1e2a1cb078937b3fffeded9b0337b96f64dee9bde37b76f86deedbdeb7bf6f7cdf01be0b7c46f92df15be337c26f8edf21be537cb6f98df3dbe837ce6fa2df35be9b7d56fb0df51be937d96facdf5dbed37db6fbcdf71beeffff6fc8d81dbf00f176fcedf7dbf637e86fc6df99bf4b7ea6fd6dfb5bf737ef6fe6dfc5bfa37f06fe4dfd5bfb37f76ff6dfe1bfcb7fa6ffadff9bfe37ff700ae005c0338007004e00dc03b8047012e021c06380a701ae041c05b8147026d821728a7063e5a5d1c7be07934decd825729974afffee045c0bb815702cd839c0c38197036e069c0eb81c703ce07dc10b8227046e081c1338277048e095c14b82a7050e0adc16382d7060e0d1c17382f706ce0c5c193835706ee0e9c19b8397071fffd38517496c16b951c1eb60c707ce101c20b8427086e115c2338487088e11dc26384a709ae125c27384b70a0e13dc28b85270a6e159c2a385770aae169c2db85870bae171c31b85970c2e179c2fb86470cce181c33b86570e2e1a9c36b60f5cac9c1cf98974c1f021e587b4ffff4e10b95dc37386b70dee1cdc3a386270eae1c1c3bb87270f0e1d9c3cb87c70f4e1edc41388070fae1fdc40b87e7106e211c42b8867112e231c43b88b7110e235c45388e711ee241c4a38927126e269c488f7f4e19fffd72cb8987136e25dc4eb89c713ce295c4fb8a07142e289c51b8a87148e299c53b8aa7156e2a5c56b8ac715ce2bdc58b8b07166e2c9c5a38b6716ee2e1c5ab8bb7172e2e9c5e38bd7180e2f9c60b8bf718ae311c63b8cc7192d82972c270b3e585d2c7b4077f6c1ae321c657fff719ce32dc67b8d071a4e335c68b8d471aae361c6b38d371b2e369c6bb8db71bee389c6e38dd71bce385c72b8e071c6e391c7438e671d4e39dc75b8ec71dae3c9c74b8ee71e2e3d1c7ab8f771edfffdc7cb8fa71f0d841c7fb8fc71f6e3f9c8138fd7200e40dc80b9067210e411c82b9077214e42dc84b9107218e445c8ab90d721ee439c8939137228e459c8cb91b7230e45dc91391e7234e47dc90b9237248e495c93392d724ee4a1c94b6135cb49c24f9997531f041e543cc7fff4de6b96daf7b9306c22e4b1c95392b725ce4cdc97b931726ae4c9c9a39367270e4e5c9bb93a7276e4f1c9eb93f7280e4f9ca0b9427296e50dca2b9447290e51dca3395072a2e531ca7394f72a4e54dcab3954fffe1e013792e5c72aad849cabb61472bae561cadb95972b4e571cb0395e72bee585cb1b96472c4e595cb3396b72d0e5a9cb3b96c72d2e5b5cb7396f72e6e5c1cb9397172e8e5e5cbab97c72fae5e1cbdb97e72fee605cc039837304d85572ea7163e605d347c18799fffed860f9a39857312d859cc239887316e619cc3b98c7320e635cc5398e7328e649cc7b993732ae645ccb39987336e689ccbb9997338e669cceb9a0734ae679cd4b9a6733ee6a9cd439a17356e6b9cd639ad735ffffcf9936177362e6c1cd9b61a7364e6d1cdab9b67372e6e1cddb9b7737ae6e9cde39bf7384e6f9ce1b9c07382e721ce3b9c4738ce725ce5b9cc738ae729ce7b9d3739ae739ce939d673aae765cec39d773b6e769cee39de73bee781cf136245cbe9c48f9a974e1f081e6ffffb9e473bae785388b9e373cce795cf439e773d2e7b1cf539eb73e2e7b5cf739ef73e0e7c9cfa39f373eae7d9cfcb9fb73f8e7ddcffba0073f0e7e9d01ba047410e809d02ba077414e82dd033a09741ce835d06270ffffee841d07ba137422e861d0aba127428e859d0dba1a7432e871d0eba17743ee879d103a227442e891d133a23744ae8a1d16ba2c7452e89dd1a3a2f7460e8cdd1bba327462e8d5d1cba38746ce8e9d1eba3b7478e8f9d203a41747ed86d72f270e3e705d847c4079a7484d89bfffba43748ed865d233a44748ae921d24ba4b7494e93dd263a4d74a2e94dd283a54749ce949d2e3a5974ace991d2aba5a74bae989d2fba6074c2e979d31ba6574cce9a9d33ba6974d8e9a1d35ba6e74e1fffdb12b62774dae9c5d37ba7274e6e9d9d3a3a7874f2e9ddd3aba7a74fae9edd40ba7c74feea01d3f3a877504ea0dd433a8a7516ea31d44ba8d751eea49d483a937522ea39d4bba957528ea61d4b3a9a753eea6dd4e3a997540ea79d5136295cd29c34f9b17641f0c1e75b16362b753bfffc3c23aa17548ea9dd533aad7546eaa1d52baaa7552eabdd563aae7556ead1d583abb7566eaddd5b3ab97570eaf1d5fbaba757ceb09d5ebac37580eb11d63baca7596eb05d62bac67592eb21d6636280f3ffffdd66b62d759ceb3dd683ad275a2eb4dd6a3ad575aceb65d6bbad875b8eb69d703ae175b6eb75d723ae375cceb95d73bae875d8ebb9d75baed75deeba9d7a3ae975e0ebc5d79baf275ecebddd7abaf975f6ebe1d7d3afe75fad8b973427143e725d3c7b3877efffe9c407b52e6a75feebf1d80bb037604ec01d83bb04760cec15d843b0a7612ec41d873b0d7624ec4dd88bb157628ec5dd8cbb1c7630ec59d8d3b1e7636ec7dd8ebb207642ec89d933b247646eca1d92bb277653fffd38a8f6d765aeca9735bb2b765cecd5d963b31765eecc1d993b367666ecf5d9a3b3a766eecedd9f3b40767eed09da0bb43768ced21da23b47768aed2dda6bb497694ed31da73b51769eed41daa3b5376a4ed69dabbb5576b0ed65dab35ee5cda9c4cf9b97631f001e5ffffae6f76b8ed6ddaebb5e76beed81db0bb6276c6ed91db3bb6876d8eda9db5bb6f76dcedb5db8bb7076e4edd1dbabb7376ecede5dbd3b7776f0ededdbe3b7d76fcedfddc03b82770aee05dc43b877706ee19dc4ae70fffeee29dc23b8d7718ee51dc73b907716ee45dc7bb977734ee55dcc3b997736ee79dce3b9d7742ee7ddd03ba2774aee99dd43ba37748ee9ddd53bab775aeeb1dd8bbae775eeec9dda3bb97760eea5dd9bbb6776aeee1ddbbbba7776d8a973727173e945d9c7c587a26c5ffffd738b6307782eef5dde3bbe7796ef09de23bc7778aef19de73bc97794ef3dde43bcc77a2ef35de83bd377a4ef59dec3bd977a8ef69dedbbd577b8ef75defbbd777bcef81df2bbe177c6ef89df23bea77ceb9b1b18ffff77ccd8c9df43be977dcefbddf8bbeb77e4efd5df9bbf477f0efdddff3bf677f2effddfe3bfa77f6f00ddfebc007808f009e00bc05780cf01de043c097816f029e073c0c7826f035e07bc107824f051e08bc167830f055e0f36335ce49c68f9d17511ee61e28b963634fffed8d9b1d3c1b783ef05de103c1c7842f08de113c25784ef099e143c247854f0ade16bc327852f0b1e173c30785ef0c5e1a3c33786af0d9e1c3c3c786ef0ede1cbc3f787cf0e9e20bc40787af10de223c4c6c78d8dffff97007892d8d5e213c48788af135e25bc4e78a0f149e28bc54789ef161e29bc5578aef169e2b3c5978b6f171e2ebc5e78bef181e30bc6278c6f195e323c6678cef1a5e343c6f78d4f1b1e36bc6e78e0f1c9e3abc6b78f6d8e173aa6f83e245ca87a087586be3fffdb0eb5f06be4d879b0fb61c6c82d8e5b10363b6c7ad8fdb2036446c86d909b1f36476c8ad921b2336496c94d945b2bb64b6ca6d949b2a36556cb0d959b2d365c6cc2d965b2f365b6cc6d97db3336626cbbfffdb3036646cced995b34b64c6c42d7cdae4359b6adcd505a8a34e76974d235a303433680ccf659d6337f66a4cc9597c32cb653cc9c5922321763d4c6f58c83163626cc42586e30af6104c1558142ffb5f9cbe85e38bc7678f4f1e1e3cb6685cec9c60fa797691f0e1e78f89ffff5ce6d9a9e3e366b6cdad9b9e40366c78fcf211e40bc7f78faf221e44bc827906f215e433c8d7920f229e43bc8e7916f249e463c917926f255e47bc94792cf265e4c3c9c7936f25de4ebc9a793cf289e519f3c5cc0da07fffb66f6ce0d9f9e5335f4794af29de543ca97954f27de55bcac7962f2bde573cad7966f2d1e583cb57964f2e1e5b3cb77974f2ede5fbcbd797cf2f1e5cbcc07982f309e61bcc4798af319e67bcc77990f325e653cd079a4d9fd73ba6f93e225c987a10759fffe7cfd73a26fa79969c65e66367179a6da0de6bbcd679a8f365e6abcdb79b0f375e6e3cda79c4f385e6f3cdf79ccf381e71bce479cef3a1e75bce579d4f3a5e763ced79dcf3c1e77bcf179e8f3c9e79bcf579f27d3938e7fff4e36da15b403cf679eeb9ede7c3cff79faf401e7e3d027a02f40de823d067a0af425e86bd087a14f441e85bd077a1ef431e88bd0e7a24f44de8a3d167a2af45de8c3d1a7a36f471e903d1f7a3af465e90bd2c7a3cf4b5e9836845cf29c7cf9e97541ed61e0bfffae787a44f48db43bd257a48f4c5e973d267a66f4dde9b3d2f7a52f4c9e9abd347a70f4e5e9dbd3a7e90f501fa53f497e98fd39fa7bf4b7ea0fd45fa6bf537ea4fd55faa3f567eb4fd5dfac3f5b7eb2fd71fafae7a6d0cf4f1e9fffff7a84f4f5faebf607ec4fd8dfaf3f647ec2fd95fb33f677ed0fda5fb63f6e7ed4fdadfb7bf717eeefdb5fb83f757eecfde1fbe3f7b7ef2fdf5fc03f7e7f06fde9fbfbf867f02fe15fc23f827f10fe25fc3bf8a7a7cda2973ea6d13dcc5bfc78b072dfffef505fc5bd437a90fe31fc6bf8e7f1efe49fc83f967f22fe51fc9bf977f32fe55fcc3f9b7f34fe75fcf3fa37f48fe71fd13fa57f4cfe9dfd4bfab7f54fea1fd7bfac7f5cfeb5fd93fb17f66fed1fdb3fb07f71fffdea23d467a94fee5fdabfba7f76fef5fde3fb77f7efef9fe0bfc07f86ff09fe43fc47f8aff25fe3bfd47f8cff29fe5bfd07fa4ff4dfe8bfcf7faaff59fec3fd97fb4ff79fedbfdc7faeff75ff1bfdf7fc4ff81ff0bfe47fceff99ea3b6825cf89c74fa597621f0a1e73fffbd456d16f531ff43d4b7a92f535ff4bd507fd6ffb9ff63fed7fd4ff95ff7bff07fe2ffd5ff93ff47fecfff1ff9bffd7feefff9fffbff880050002001c00480030026002c008800d002a003c00c801b0052005ffff7a9eda21ea8bd527ab6f566007bd4e80270042008c015801d004a00d40168033005e00dc018803d007600fc01c80490082010c022804700a6012c02a806100ae017c02c805b00ce018c02e806b00d20194036807300de01d40387abada2573f271e3e985da07c507a13dcada35b477fff7ab8f56a020c03c807700fa01ec0428081011201fc047808b0122021c04a809b012e024c0468099013a028c04f80b1014a028405980ad015e02dc05a80bb017e030c06080b9017a031c06280c9fffdb47b68c7abe7b9deb1406580cd019e035406c80d101ba034c06b80df01b6038407480e501d6039c07680ef01e203f407180f301ea03dc07d80f901fe041c086810b021e044408481150226046c08c811d0242048c0948117023deaf36905d009c84fa917651f1a1e916ed7fff2eac9b3d73fb6916ce4f559eb0c0927ac9024e04ac097812d026204ec0998135026e04e409e813f028205240a1814502a205340ab814702c2052c0a9815502b2059c0b2816d029e058c0b5816f02d205c176a5bb9fffd740a6d26ce8f581b49bd66817302edeb1c0bc817502fe05ec0c2818302fa062c0c08191030e06240c7818d032606540cb819b033a067c0d18199034a069c0d081a9035a06ac0d781b3036206ec0e081bd038a071c0e17ad0da51742a7273e765d407b60783fffedaadeb2bd6c5d08dab1eb3c0df7ad3039e07440e57ad5039207340e981d503b607640eb81df03ba07840f281ef03ce078c0f581e903e607b40fd81f503e207e410381f703fa08240ff8203040a0804106820adac17413695fffef5adeb6c10a7ae1042deb7bd6e821b043208741108223044e08a41158231043e08b411a8225046608dc11d822f047208fc11e8241049a090c12382450492094412a824b04ae093c129825b04b20974131825f04c1eba36925d069bdcf8a172b1e881d6d7437fff4e40ba29eb936ad6d32f5d609941337ae304ee09c4139827504de09ec13e8279050209fc1428287051e0a24141828b051a0a541488293052e0a7414c829f05460a9414d82a705520a8415582af05620ab7fff5d0e9c8974bb6ae6ce6f5da0acbd7782bd056deb9c15c82b505820b2c15d82c9057e0b3416782d305aa0b4416d82df05ae0b6417382dd05d60b8417282e905c60bb417782f105e60bec17a82f705f20bf4181830906020c1c17f7af2dac574aa7343ea25db07c607a35d30da5bfffae997af6f5f20c2c1828312da720c34187831906220c5418d8327062e0ccc1918325065a0cc4194832b065e0cdc19c833b066a0cfc19e834106860d141aa8347069a0d2c1a48357069e0d6c1ac8350b8d574d41a96d69fffdec336b3835ef5ea0d8c1ae836106ce0d941b5836f06da0dcc1b4837106ea0e0c1c4837d06fe0e141c0838d070e0e3c1c5839507220e5c1c9839907360e8c1d0839d074a0e9c1d6839f07520ec41d783b30755ec3b6975d2c9b58f7696fe1e361ccbfffb6b283badade0edc1de83b9076a0efc1e183c1079a0f141e383c907b20f3c1e583d707be0f741f083e507b60f8c1f383e907d60fcc1f783ed07e20fdc1fe83f907ea0fec20183ff0802102c202840f080e1037fff6d76dabe10242088417082a106c21484350826106420f8421084e107421984310872108c2128437087610f421f84410886111c22284490896113c226845308ae114422a845908b61174230846508c6117c233846908da11ac2377af0dad5761a7333e9a5db47c487a0fffed9d8f5fb6777afad9e9ec0423a84710905ec4c239847708f611e423e8481091a124c23f848b091e124424a849b093a126424f8497094a128c25084ad095212c425384b9095612bc25a84bb097e12f425b84c4dae0fa836b96d6d0967fffbd8a84c0f632132c2677aa70986131c26484d5099a135c26884d909ba134c27284db09d213b427584ef09e6139c27a84f109f613f427b850309f2140428284ff0a161444283850d0a12144c28a85170a3dec436755d109aa4f6016d71ddc1c17fffbd8b4e46da7db3cbd8f7b1d0a1e146428d85230a39392c29085250a4e14a429585330a5a14c429785370a6a14fc2a385410a8615142a685490a96153c2aa85510aa6155c2ac855d0ace15842ad855f0ad6158a7354e73fffe15cb69a6d890ad9ec842b77b22f64e15942b485750ae215e42bd85770afe16042be85850b0e162c2c785830b3a166c2c885890b3e16342cc85a30b4216942d385a90b6e16b42d585af0b8216cc2d885b50b7616fc2e17b24daf174da7243e805d487b70785fffeba71763b6ba7b2cf651ec6bd9785bd0b8a17342dc85cb0b9e171c2e485dd0ba2175c2e985df0bb217542f085db0bc617a42f285eb0be617ec2f385f90bea17fc30085fd0c0e180c30485f70c161854308860ffffdb5eae9d5d84f669ecc3d9c860cf656184c30286170c32187430d861f0c4a188431186290c56189c318862d0c5e18cc31b86390c7e18ec31e86410ca618d4321864d0c8a193c32886550cba195c32d86590cbe198433986630cd1eccb6bf5d409ca4faa176b1f1c1e95b5f7fff7b36f685ecebd9e866f0ce219e433286670cd619b433a86770cfa19fc34186810d0a1a1c345867b0d1e1a3434486930d3a1a4434a86970d321a7c353869b0d661aa435686af0d6a1aec35886b70d561ae3d9f6d810d7ffffc3607b40f6921af3da386c30d8a1b1c36486cb0d9a1b5436886cf0da61b6437486d70dc21b6c36e86e30dbe1b9437586e70dda1bbc37886f50e0a1c0c38086f30dee1be438387090e1e1c34388870b0e321c4c38b7b52db0d76226fb3e305cbc7a3075d6d84db19eda3db6fffef6cdedac38f871d0e2a1c6c390872d0e4a1cbc39487230e4e1cac39987370e621cd439c873d0e761cfc3a087430e9e1d143a587470e921d443a9874d0eb61d743af87630ec21d9c3b48772db6ffffb6d8876af6e1edbc3b27b750ede1db3dbb87710eea1ddc3bd87810f061de43c2877f0efa1e2c3c3878d0f1e1e443c487930f3a1e5c3ca87990f421e8c3d5879f0f361e943d387ad0f721ed43db87bd0f821eec3e287bf0f85edeb6c55d929cd8fa9976e1f221ea3fffb69b6d3ada61ebf3dbc7b7d0f921f343ed87d30f961f1c3e787d10faa1f7c3eb87e10fb21f943f487e30fda1f743f387eb0fde1fc43fb87f90fe61fd440087fb0ffa1ffc4018805100e203c40888171026207bdb96d82db65edfffff7b8ed93e206c411881510322084412881d105220ac413882d106620bc41b8835106220e441d8843107a20fc420884d1092211c422884f10a2212c42c885710b6214c42e885510be2184436886910d621bc4387b80da7974f26d33dd45c0478c072ffffe5dc5705ae027b88f70621cc43a887710fa21e443d888310fe2214440888f110e2234444888b1122224c44b88991136225444e88a3113e229c45788a1115622d445288bb115222c445988ad1172230c45b88caba87fff97555d3f1191ee13dc388c5118e233446788d311aa234446e88d911ae237c47188db11c223a447288eb11de239c47688f311e2240c47a890511f223fc47b88fb11fa241c4878901121a2424488890b123a24844898915123dee336dd5d4a9ce8fac17661f261eabfff97576d42f721ee29f3e8927125624944968929125e24dc4918939126624c449e8941126a24ec49f8943128a398c7348e651296399c4a38e6b1cda39bc7388e791ce639ec73a8e771cfa3a0473f8e851d063a27fff3eaa5d71ee536df8949129e2533dcc895112ae25547438e8b1d1e3a4474b8e931d363a3474e8e951d3e3a847518e991d4e3afc75e8ec71d823b547648ecb1d863b347678ec51dae3b4c76c8edd1db63b4476f8ee11dce3bbc4a97b9edb7176527373eac5dbc7c787a6fffeba89ee5bdcd7b9cf726256c4ac895d12be3ba44b5896312ca3bac7768ef51dc63bcc7788ee51dee3bec7808ef91e363c6478e8efd1e3e3c847938f171e523c947918f2b1e623cbc7998f2d1e723cec79b8f34ba8dee87fff8966f745ee944b0896912da3cf3dd68f4312de26044bc8f451e7e3d247a08f471e963d347a78f531eb63d5c7a88f551ee23dd47bc8f731eee3dec7be8f811efe3e0c7c28f871f123e347c58f8f1f2e3e4c7c88f9512f5ef0b6de5d8c9c98fa097581ede1e19eea7fff7bd0f795b70c4be897f12ee260c4c68f9f1f363e647ce8fab1f423e8c7d38faf1f523eb47da8fcb1f623e947e78fd11f9a3f847e98fd71fb63f547ec8fdd1fc63f7c7f88fe71fca3fa47f58fed1fde3fd7fff6dc6f781ef144c2898af78e26244c78ff3130e3fec7fc8ff72006402c7fe9001200e40147ff90252012403c813902b205240b48179033206240e481d9037208640d4820903d208a40fc8249047209e4144825904d20a6415c4cd7bc8db89762a7383eb45dc07c807a7fffe9cf5ef3aec88993132226544cb899f1342416c4cc905f20aa417482c906120c642048329069210a422483f9083210e422c84a9091211e424c84690972132426c84f90a3213a429485090a9215642d485390adfffd39dc4ce5d97134def344d189a5135242cc4d690af135642dc85890b9217a436485d90db218642fc87090e921be437487190ed21ca43cc87d90e721d643bc87c90f121ee43d488090fd21fe44448829103220e4454885910f1365ef536e55d9a9cf8fab97751f281eacb8236a09109fffdeecc4d789b12226443488b9119226a447489b91392276450c89f9133227a451c8a29141229645248a69155229e454c8ac915722a2457c8ae915b22c645a48b091653c6e45b4f1a9e3922d678e97736db4f74e26d7fff89b922de46348b8916722e646548bb9191231e464c8cb919b233a46648cf91a1234e468c8d491ab234a46b48da91b1235e790cf1f91b3237678f4f209e453c96791cf479e913de67a5cf279e933d3246f44db7bd2da95753a6d43dd05c0878c8730fffef7adb703ded7c1d1376270c4de89c113ae46dc4df91b9237e47048e891c52386471c8e691cb23d247248f591ef23e2479c8f691f923ee47cc8fd91f523fa48048ff9203240a482c90692072412483c90a9216db9def7ffff7bdcf83627144e389dd13aa274490889d32426487c913921d24324894910921b245649049219223249e491c925924d248a492492b925124b2496c91491cf22ea446c8609067201a3ecc7ac8eff1d4a7a54f75925313b1f0836e45d989ca0fa2175b1ee41e27fffb6c789dedb29b6636c87b4524aa278c4ed926113e1b65c4f3925d24ce497c931926524d249ac936926f24e249cc93a927b24fa49e4f2492773dd249fcf4f9e9d3d467a6cf509ea93d5a7bbcf769ef13dee7bd36e86dd513cbfffbdf06cf8d94227ac4f09282d6724a6c4f4928513da4a0494f929d25464a9495092a7255a4aa495592af25664ad495892b725727becf559efd3ca27be4f7f9f433e067d14fa39f493e1a7a94f299f513f464aec4fe7be2db2576726fc3e345cb47a4075fffff13e575444f76dd67d65ed2b6e689f513ee4af495f92c1258a4b2c96192cd258e4b2496892d325aa4b3c96b92d925b64b7c97a92fb25ee4b7497f92f925fa4c049819305260e4c3c98c9309261a4c549859311fffcfaf36ec7c1f13f1744c4ff6ddf13f6280c989931726364c749929323263e4c84994932d26564c9c998932f26664cd499b933926a64d3c9ab933b25c24a1c91691d322f2447c862906b20223edc7ae8f031d527d34fa7935b1401f08b6ed5d489cf0fad97771f2a1eb3fffbd577b60ba2d3a03dad7b58f6aded53dec7b50f69ded33df27be8f7cdefabdfb7becf7e5efc3df77bf4f7f1efebdfe7bfef849f013e137c2af85df0cbe147c2cf869f0dbe187c3af871f0f3e1f7c42f889f11ffff4e7ef8917473e207c4ef895f00bdda7b62f60deac3d2b79fcf345e523c777894f075df83bc3772ceda5d9e3b0f75c4ead5d443a5b745ce805cea39a772f4e535c9038f3718ce265c36383f7024df95bdc378b9f4b3f3a4d645027c4cdbb9767a7433ec25dc87c907a97c59fffdf16c5038a0d1416282450b8a0f1422284c50a8a1b143a28645158a21143e28b451a8a37146228ec5198a2f147228f451f8a41148629145248a471496293c5268a5114be29545298a5914ae296c5308a5dfffdf1445317c5314ca29a45378a6b14da299c5388a73144e27344b98919117e219440587b10eae1bf435186490bde165429d84e1090e10b41e98379063e0b141358211036e057408180a9009dffd3fcd7f40fdce7d4cfab93511511f15b6f35da29d04fae97741f501efd755ffff935f150e2a2c9b18a8526ba4d549b2936b26c24d9c9b8936926da4de49b9937526de4ddc9bf937b27024df49c49f0527064e14fac9f9f3eaa4e3cfd09f5f3f627d74fd29fb73f4e7fe4ffe9fa93f567fdffff5d4d151a2a4c9c38a9727164e349c893a927564e4c9d693af27664eec9d893b727724ed49df93c127864f1c9e593bd27924f149e69f093caa7eb4f579fb93ec6801cfd79fff3ff67eecfd99f613e0e7ad4f2ca00540a24f4c5477c5edc1576827423eb85dd87d287bcffff1531769454e6dd2dbd1f1545488aa127ae4f449ec93cf27ba4f6c9ea93e127be4f9c9f493e527c64fac9f693ef280a500ca059409280e504ca08940d281e5054a0c9417283a5084a0d941f285250bca119427fffdb83b6f07c751529746c54d8a9f284a2aaca159431285a50cca1a9437287a50e4a1d9445287e5104a23944928ba510ca2f946328964fc49ca933d25c64a2491791d522f64484863906d20263ee47af8f051d56800d02994611549f1db6f15da69d18faf977a1f4e1efbfffae616deada8a2ab3e0089c8dc1a2a8b70a946528ce51a4a35947128da51cca37947728f651d4a3c947d29025214a419487291251fca45948d3ece525cf2d9491291e7accfe1a0573ed28005005a00940b68157fff5da8dbc9b66b7098aa6f8f252535f59493155252745599499294a52dca4d949f297a528ca5094bf298252eca5c94cb299a531ca6194c9299e534502c9eb729a6797508294c540c28044fde9f6b3e1e803500aa06340ca53645577c7cdc21731274a3ec45de07d487c0ffff1569f172ea98ab715622ae455d94d7157a537ca6a94db29c65394a6e94e729c253bca7494ed29e253e4a7994f5402653aca7f94f729f653f502e951340be82ad033a01b415a82bd058a0b3420e842505fa10bfffd76b45637c6315822afc5629511159a548ca8a951715c6546ca90951f2a4a54aca93952d2a625474a9495372a6a5464a9c952f2a6654eca9e9e5f42327ae4f88a01f421e82f5035a06d3f827db5038a06f4222b81d08b954115c1f1fb70c5d609d80fbb978e1f4c1ef5f207fff8a76f8f5f213e437c832a7e29d453d954914f2551453e95432a9a552caa3954f2aaa55b4aa895573e2682d4fe3a01d2aa681d505ba113417255ad086a11542ca846d091a121423e84a50b0a16342ce857ffff7c8915bde953e4b8aeaf8c22b9c5749570f5fe5564572956f2ae655d4abb957b2b1255e4abe95852afe5604f539e4d423a7c050079fb53eb681a50b5a12d42d285b5092a0bb40ee8094fe59f713e2e7af4f31af1f42f2560c5767c8cdc35777a7443ef45e407d607c3fffedc2db8737117baaf8c9f22c5408aef2b162be49cb8af12b0e2bccac695972b1e5644ac995992b46566cacf95952b4a5674ad395a92b5656b503ca0c1418a8085061a0cb4192833d063a12b425eb82d069ae68dc3ffffb6f66d9d15e9f243e478af6f9262becad095b115fa56bc58195c52b8e5724ae795cd2b965754aec95db2ba6579cf6295df2bae5744f35a16f2bd67c7cfe9a1754276805d03dae11410e7de5707ae6542e6b84d06a95dd15fdf2537125dee9d24fb0177c1f2c1eb5f267fff6d47160df33be688b0516022c245858b132bc2578caf495ef2bda5794afa95f12bee57ccafe95f92c02582d01695ff2bf684cd0bba17142f685f50c4a1bd437286fd0e1ae6b5cceb985706aebf4376b9b37137cd4fb05f26ffff8b0d15862c44b018b15161e2c5cb0296072c125884b0f9f6f2c1a588cb1296292c4e58acb1696312c5e7aecf309f153f8a808d0e6a21940fa85fd098a0d7430abb05763aec35d76b98d704aebd438a58cc58c7cd6da9d75626d53dd25c0c78d07316e67fffe2c7be6c5c6cfb0e2c6c58e9635164a58e4b1f96372c76590cb20963d2c8a591cb2496512c9a592cb2996592c9e5955068a1c1430e885510ba18b443a886d110a26d464abc6578aaec55e42bc6d78baf73fffdf373e698b20baaa2ce459e6d4d2cae596c59f96672cca597cb2e96612cf259ecb3e967f2d025a0cb429eb12d125a34f859e572d0e7d94fdfa2c7403281cd066a181424e884d7baaf775edebc95765ae715c2ebf2513b96911689f36b7145c6e9d20fbc178f1f561f09b523e376d51fffcf75c59d8b412d162d0c5a59693169e5a5cb4e969f2d1e5a550e896992d365a850f39fc9439687850efa18343b687650eba1d543a688ad0e7a223444a87250e3a21f444e89d513ca27144de89cffff6e20dbde2d19eec7cdf169a2d245ab96a315925a9cb5296a92d565abcb5696b32d627994f5f9f193ee67f3506da027426a863d0f4a07f45928b2d13fa22943ba864509ba0dd410280a4fe79f753e367b04f33b07d47ae5adc5a87d8cdc55756a7633efa5e447d807c7fffef9cdf38c5a97ce916aa2d64b5a8b5b16be5afcb5d96d72d725b54b6996db41c25b650f1a24341b288fd0f2a18d447288dd11aa233446288bd116a2df44fa8b6d11da27b459e8b4d168a285459a8b5516ea2e5fffdf3abec58b6116c5f2745b496dd16ca5b7c56d96e12dca5b8cb7396eb3cd25bb4f619fd13eee7c75015a0df432687b509ca23d46468215190a2d7450289250f9a199427e8395041a0313fae7df4f919ec93cdec08d16c96e916d5f3837165de29d14fbc97921f5a1f113957fff5d5c5e565bcbe518b5d15ae5bd36cf96f12dee5bbcb7d97032df25c1cb7e96ff2e0a8a1cb84a2ed2e028a0d170a2e345d68ba5178a32d46628f551eca3df4b32bded1f3af715f96bf457e6afd360febf67fff2ef69cb9b6845958b66fb0a5c3aeaf970b2e265cb4b88972f464e5c54b86a3292e6a5ce51bda3dd451e8cd51f0a48949c69675217a59f4a7a966d325a5a34d4aa19d2cbb025604ebf6d7c0af275d9ab9cd70cb02d4be25cc45ca7caadcc976aa7613ef65e607d787c67c0d16dbfffc5b87c08f80e2dbc5cd8b9916e65c5cb9997372e7a5cfcb9d97432e825d14ba7a2892e8e87bd045a32b44828bbd179a333466e8cbd19ca33b467a8cfd7bcb0354692bf55840b0db6106c21d86eb08ffffdf643ecb7ca917262dd45ce8b972e922c9c5cf974d2ea25d54bae974b2f227decba99ec72eae79b4f90a5a1405e8224feaa0e347c684f5122a2f545268be50f5a19561aec22d817afd75efabc8d764ae6f5c2ac7951a097871751f0537345de09d88fbf97961f621f21f287fff8ba0f94e2e927688bef17465d64bad97612ebe5e2cbc7979d2f1a5e4cbcb97992f125e54c20a1f1451a8a45145a297452a8a6514fa29b453a8a85151a2a763d2c0ad872b08561b2bc757e7b0df63cec38ffff4e9717562e9be768bad2f35f05cbcf97a317625d8cbd397ab2f425eb4b5e9ecb2f4a5ea4f3897e53e4a7f64fbfa033411a892d073a2a9468e8bed0a0b1eb43ea866d870b08d6052bf757c1af295d9eb9d570db2414b4a5ebc5d77d88dcd577a27653ef85e4c7d507c1ffff1768fb345f66e2f16ee2fccbd88bf12fc25eccbdc97e72fda891d180a2e745fa8d151a6a34347528d451a5a35347428e7d1cea39b47328e5d1caa39347228e3d1c6a38b47128e1d1c2a38347028dfd1bea6fe7e07fffb7388bb918025f8c5fb97e917ea60ec565983d4b5a8eb51a7a759501a96e53ada7014d4e99352f9a5a74a7e9395245a43147b68e8d1aaa2f7455689450fba197428683a5047a0353fb67e04f939ecd3ce6c7d5460989719fdf64b71a5dea9d34fb1977f1f321ec3fffbe727d98f9e25d9c5918b292fde5fc3ec797eb308660fcc22a039308e80ed1ab984b474a8e9d1f2a5a946b28fad2d5a3f14bea96bd2fba5ff4bf69825302b14561d2c50589fb13d6276c4e589bb1356266c4c3e7c7ceffffe2fe4c268bfaf8e25fcbdd8984f30926144c29985b475e6154c4ea3e9486a93a5247a5434b6296cd2fca6514d5697f53afa7b34e0a9ee58f6b1f9501ea04d873b0896062bf857bfaf2d5da6b9e570fb1494f6a61746ab7d9adbe1779272b3e845d647b807874e9d16f1704ffff985716fe6164c319864d7da619cc2f9861313679dcc4a9e7947de8fb51f9a4334872916d21da437487a90fd228a443488e912d220af87488ac0dd8f7b03363e6c2458f8b0eb63eec90d922b23e9d93fffb7378bfd2ff62ffcbfa989ebb5e61a4c4c98a1314e6524f6898a33e567e14fefa0ed4126851d301a5bd44aa8675157a24f47ee8ead1ada2ff648ec8150fdb14361eec255821afe95f1ebcd576dae815c4eca6522e98a91805f67371b5de69d1cfb6177e1f341ec5b11ffff8bb314462b3be079719176e5ed4bfb98012f765fe4bff980343425f04f96a35d2ffa6015152a30347668c151afa30946c6c2751fda3b547f2c0ed1ffb1fd6492c92d877b29b649eca7594fb2a1654acaac6037d9f188e2efffff97b730e1b114c5598af18165d94c04986b30da6294c589ed332967e1d12ba0ef3fc2868d04aa14945628ec5185a3f546caca9d926b1ff43fac52d878b097607abf8d7c4af2f5daab9ed710b3514c0e62b46067cf2daa5758a6d73ddc5c1478e07337b0bfffd75a2ef97c9f16f5f2945be8b852f7e2e0cb8d8b812d825ef51fe97c3477a9004be2a449481a913522aa40348a6918d22fb1ab48c2913d8d2b1a348dac67d8ceb19b6332c65d8cab1936322c63d8c6b18bfffd75abed07b0918917463e598c4b180a304cc59980d171e62e4c5ba48d3176939cc5ea5414c02993d354a7035022a1a5435a75d518acaa5436b2a364a6c8053dbb14d61e6c26581fafe55f16bcc576bae7d5c46c69d46198b5181df3d37365df49da4fc017971f5c1f1533f17798b88b98d37f7fff8bbd30de63c4c79a3b9481e63bd203a409449a902d22ba46948ca919d235a4b548b2924524ba4714956924d253a4a5492a928524fa49d49369265278a4ef49da93ad463aa8355beab71794ffff18a137fcc7a99509d9a653c627a974bbda640d48fa91b5192a1bd40aa7bb4ec29c1d356a6534c1696ed2a2a4f5494691bd208a3b746c28c1d156a25343f2867d0a2a0eb412280dcfee9f833e527b3cf3ab34d550e654c6817da2dc6575c274c3eca5e007cb87ae6e39fffe62fbed28bc1318263dccab994d31f28efd202a3bb48269055239a4ad497e92f525da4b9496e9315259a4b1495e941d282a4a94986930527ea4fb49f293dd281a4f34a12942d280a91d5242a5e54bba9cffffdb8c3e7d987531f63134caa995b4c1aaa34c7e98ff52f6a495465a871502e9ef53b1a7094d5e9955307a5bf4a8e93fd263a477482e8f0d1b4a30f456a896d100a1a7429a83cd04ca03f3fca7e2cf989ed73cfacd3d4e899591ab1f65373a5dbe9dacfc297991f661f2bfffa7507cacb995f6a3eee8b8718b63024be3987730e6943cad9a4cb30f29075286a5134a92952d2a6a54f4aaa95452aba5594abec9452adb2b5655ac95d2a9b2b9660acacd958b2ff65facbed97cb2f765eacbcbed5fffe9cb5eebae647cfd18aa3174c828c5332c267fccae99a54ac2947d2daa6b14eca995d3dfa6154e16a065466a8735246a5f54e9b3535516cb2592cb2156376c545883b0ad60a6bfe57cfaf455dd6ba4571bb30155c2668c67d7da6dc7577c274f3ec85e087cd87b26e47fffdf78373c7ddf17762cb45e198073016603cc08a563302697152e0a5114ad2985d2e1b1614c269acd30ca6b54d6e9ae535eb25b4d7ecd55986b3034d76cc1d9acb357676acecd9d8b3af675acead9d4b3a7fffdb8f3ed66da6fa02315cc848c5f334e3554cb4995f32ca957528ba6114b6e9b153b3a65950369c353e0a875519eaa25493a9835302cd7d984b2af64aac7ed8d0b14761dac24d81cafdf5f0abcad768ae775c3acee55719a0318b1f7bb7395df69db0fbf179a1f641f25ed93dde7bbabb63fffbe347cb4f77df2bbe587cb8f96df2fbe5d7d02f9fdf413eaf7d5cfab5f563eab7d54faa5f30bea77d4cfa95f523ea37d44fa85f503e9f7d3cfa75f4e3e9b7d34fa65f4c3e977d2cfa55f4a7fff7de4fb5d76dbe7b7cbcf8d5f02bddb7b5cf605eaa3d2779f4f335e503c73788cf065df63bbf7724ed95d9c3b0b75bceac5d423a577454e7f5ce839a372ece525c8e38ef7184e255c34383b701cdf85bda3787b3bd550a696467e7d50dced77e276a3f045e707db07cdffff18c1b7cc6508c187d9e328cc6298c33192999cc66a519318e959532da65f4cba9985331b35b4cf299dd332a66b4ce299bd336b35d4cd2ceed9b1b3bf68e2d1bda36b46b68d2d19da32b46368c2d17da2eb45a7e0ffffb6fa8bcd194e3044c858d0132ce658d2b59971335290652e3a6734c3a9b053b4a7c3503a9c3d4c2a8775252a3454bfaa8f676ecd85987b2bb64c2c81d8d6b15361f2c27d822afeb5f22bcdd76eae835c52d1d557299fd1ab9f78b7205e009d48fb517811f301ebdf41ffff99ab340e3194cd69a5d320e9344d2da4cd4a36932528ea5154a42948d2b9a5714ade95b5361a6cb4ace9b3d366a6c94d8e9f4d3e8a7cf4f9a9f2d3e4a7c74f8aa4ad4eeab4353bea75559eaae95672acdffff7deb194a632cd59996b336e6ad5573aa933402a75d4c3a92d51a6a1e540fa7d54ed69c45368a6754c36972d2bca525499e91d520da3c146ce8c35159a25943fe86950a5a0f1412e80f4ff19f893e5e7b54f3db4735676697c6387d08dcf577ea7673f0c5e747da07cb7c18f981f42ffff7c10f991f433e8a7d16fa45f44be887d0efa35f58beb37d68fad5f6c3eda7db2fb71f6dbedd7dbcfb7df7b3ef37dc0fbd1f71bef87df6fbe5f7d3efc7dfcfbf5f90bf207e3efc79f8ebf1c7e37fffdf7fbee27d60fa3df31be337c12f771ed7bd827aaaf4a1e7dbcce7942f1d1e23bc1a77daef01dc9bb667672ec31d6fbab2750ae961d15b9fe73a2e691cbbb94a723ae3c1c61b89670d2e0f1c07b7e26f6ade22c9bd5489a611959f91b7405dfc9db4fc4979f1f6e1f3bfffbeb65db27c59f5945e38bc919522f14c3d97c9321a32bcc3f99014afa94a52baa57b3232cc8d2bba6d54da69b5d36ca6dd6626cd9d36fb36966facf0d9e4b3c76782d1dda3db51b6a32d45da45b5136a22d439f847e0abc0bfffc5e58c62fc9232ccc898cb1340a633c60e99b134169c4d33da87b34129db5410a98953b2a355578a92f68f2aa5d9e2b3656622cadd92eb2036352c53d87ab09b6082bf9d7c6af335db2b9fd712b51f5692698c6857d6edb4976d26fd3e2e5cb87a2875c7e051a0a343ffff99b32f9a6454cd799b51a0e987ccdca6214cfe98953b8a76f4eee9dcd3bab3d74ef29ded3c1a7814efe9df598ab25f66d6d345a3eb4cd66ded325a63b4c56986d305a5fb4bd6976d2e5a5bb4b5fffdf80460a8cab3102357cd0b996d34ae95fd2e799bd35629a0d392a7874c529f65419a8e7511aa66d4faa9416a2aaaa5a40ab3f679acdcd98cb2bf64cac82d8d8b15761fac28d824afef5f2abced770ae875c5ad32d5759b0b1a21f91373e5dfe9dc4fc4179b1f701f3db90c633ffff18d231ac636976b32de9b84cb9a78532ea9e253eba7df4fba9f853eda98d5322d0c53f1a98b531ea655a13a9936846d085a0fb41d6836d065a0bb4156826d045a07b40d6816d025a03b4056806d00373fffff1ac6307c65c8d09321e6aecd33a5d34c5a6835371a6874e329e553f3a881504ea36d4eda997553aa4d5a8eb4d56906ad059e7b3756636cb05933b20d6366c56587fb0a56096bfc57cbaf3d5dc6ba25717b42955da6c346377e02dc7d76e27513ed25df47ce07b37d71179df84460bfffefc96344c68697cb31b6598cc69981532226344c6a9981302e6474cbd997732fe65e4cdd99c1342a65f4ce19ab734226ae4dbf9a6b357e6b14d5e9ac136e66c3cdb79b6d36d66da4db39b65fffdf81c6397d751969f3146ad8bd336226b24d349a0f337e6614c8d98d930fa6064be797692e3e5b14b3596112b6e5574a8194a9289e4fd49cd934125ce4a3491991d922fe44948659071202e3ef47b18f091d5ed48554a9b711a2df93b7425e029dc0fc3979e1f6a1f30fb6c5f4ffff17162f443d48bd517ba2f6c5ec8bd718362f846108bdf184630a46138c2518f6320c63a8c77196e32fc6408cc91a2a31e465d8d1d1a32346c6b08d1f1ace35946de8dbb1ade36dc6da8db31b6236bffff3ed11ad234946608c7d185e2f945c68b2f15a229fc51289cb12e2245c45e886310121ebc3aa86fb0d42191c2f685930a72137c242842b07a20ddc18e82c304d2083c0da815b0202029c0267ff2ff31fcfbf72b52355de6b0c6df7e4cdd0d782276f3f1c5e807de07d3ffff198634846988d273426621d36da71535969b9cd67a7174e369ced38ea7214e3e9c9d397b4e54e5a9cad394b4cf6a4a9c8da6bb36d6a5ad49da95b30b6afed4a5abdb5796aeed5d5ab9b5716aded5b5ab5b569fffe37046b98b31198a69b4d8a9b754b9a9cd53139a19534a9a05372a78d4fd2a1f5411a8d753c6abcd54ca9316a5ed375a43b42d67a6cde598fb2c564d6c8458dbb15d6206c2a5827aff55f36bd05773ae8d5c66d60d5a29acd1a45f94b7415e0e9dccfc517a11f741f45f82463f7e0cfc37fffc5699921303a635cc8b991f32466494c95a5274b0a94ad2eaa5833252d6152ecb4db4baed4ddac7a5c96b0edbc5a69b6ed6dd6d605b73b6e56dc6db85b6fb6dd6db6db65b6bb6d56da6db43f28fffefba1f5cc663988334e6686ccc19ad51a5a5dc4c0d99c5362e9cdd415a8df5272ad55442aaf75542d625a98b4df690ad0ad9e8b377663acb0d934b20f636ac56d880b0a7609abfcd7ccaf3f5dcaba2d718b6fb53c26ddc6e27e0edc9176ea7533ede5e0c7ce87b4fffe7e3171c2e0a5d20bad9759aeb25d6ebae97722ede5dc4bba1781aee35e0abc19770af0a5e10bb81784af0d5e18bd717872f5a5eb2bc2d7abaf565eaabd517a9af525ea2bd417a7af4e5e9abd317a5af4a5e93fffcfb5af105dccbaed748ae675c74b8356f02daf5b0cb5656962cff59a4b29563c2c4b583cafc55e22b9756d4acf55882ae3556caa2552e2a2f5404a7554d4297b529ca48547a28c75134a1b542028134fcc9ee6dbbd57d9b131ae9f96b7475eb09ddcfc897a31f7e1f5bfffc65e8ccb19a2607be8c992d330e6724be999c7339a6744cefa67d4b029745344a5dd4d16d4e5346b57d6b26d7ada9aa6856bcad78daf0b5df6bbad76daecb5d76baad74dae8b5cf6b9ad72dae4b5c76b8ad70c6dc7e131ad634bffff98dd34ca663cd639b1936f65dccc1399cb50fea09546ca933533adba54f3aaf55536d62da99b4d968fed0959e5b371662ecaf5931b209635ec55587db0a1608ebfb57c9af395dbeba15715b5e7568e687c6667d1cdaa975ca6d83dde5c1878e87348ccf19a7fffc66c6df9324e3354c12a6394c6e976d319a6314c5ea125315a79150869ccd311a83d5076a0e541ba8355606a0c5417a82d569aa0a54f2aba9574ead2d5a7aba1573eae755cdab99572eae555c9ab91fffe370b6fd8d2935ae6c6c618ab5155faaa8c56ca9ef5332a4ed470a887507e9f953c5a7314dd29a7d31aa5eb4b2294dd26ea48348528f3d1baa31b4582899d106a1b342b283fd052a04b3fe27e5cf9e9ee33d12d6555d79b7d19adf9537455eb69dc8fc597a21f721f43fffbf0c7e1efc29f8946428c872eda3234bb7a6912ef2322cbbaa6ed4e869ce539ea73f4e82d4fd3a9b4e16a76da7daf6b5e96d32da5db4ab6936d22da3db46b68b6d12da1db42b6836d02d9fdb3eb67b6cf2d9dbf2effff1a65f5e466d7ccaf8da35c4d3899d536f26884619a8dd5106a4dd4d0aba3553edbd54f4aaf96be2d635a9eb4e36912d0bd9eab37b6642cb1d936b2136372c57d882b0ab60a2bfdd7ceaf435dd2ba3d71ab69b56a66c746e37e16dca174927553edc5e187d007b7ffff1ad9b94cd0ea7eb344668953c7a888dbeea22cd13a88f5082a28d448a8955126a25d44cb5916c96d925af7b6456c86d905b1fb63d6c76d8e5b1bb6356c66d8c5b17b62d6c56d8a5b13b6256c46d885b0fb61dfffdb9136ff9a6f370635ed3f69b1f4d26a4f53c999d3533ea11d44da9f1554aa38d5acb6f36d42abfdafab59b6a82d39da46b43367b2cdfd992b2cb64e2c85d8deb1636212c2bd82aaffb5f42bd1d776ae935c72d9355d29a2d1ba5f97b7445ec69de8fc917a51f801f5d75e7fff7d24fa42a284c9999cf4fdea395475a89d33b2a3a5477a8ed51e6a3e5478a8f56c9ed665acbb5f36c8eda75b52b8036df2dffdbfeb7fb6ff2dfddbfab7f36fe2dfbdbf6b7eb6fd2df9dbf2b7e36fc2df7bf2c9a75fffdf5daebd9adb4dd66e1d3cba93f514aa3dd4d1a7f1554ea7b5422ab0156aedbfdb51b6516beed675aa1b4e9691ed0d59edb381664ecb35939b219637ec595885b0b160aebff57d1af495ddeba5571db80157566c846bb7dc2dbf978aa72c3e865d687b887882f131afffffc6e48c34dc9e64ec6e8992f331a675cc98998933ba6784d3e99db34ee69ecd3c9ad934fe6b74d409ae135a26cbcd699adf35ca6ba4d919bd737aa6f4cde89bcf379a6f2cde49bc7378a6f0cde09bbffffcbc246be8d2b186db3c466e9b81364e6b9cd429a2b33ca662cc9a98e13112608cbea977b2e425b1cb3696132b72557ca8294ab28a24fdc9ce934325d24a3c91a91db2302449c866907320323efc7b28f0b1d62e0155ae9bd91b99f95b7485eba9db8fc697a41f761f493804d185dcbfffe68a469a9a35346e68ccd17a6f9347268ed347a7474fea9fcd3fcb6a76dfae8adc03b701701ae02dd10ba1f743ae86dd0cba17742ae84dd08ba0f741ae82dd04ba07740ae80dd00b9ff73fae7ea7748dcabc3ffffcc109b25350664dcd1e9ae3371aa69ccf1a94553d6ac1dc04aaad56b6dc0db56b6536bf2d67daa2b4eb6922d0dd9eeb3836652cb3d93ab21b6382c59d886b0b360b2bffd7d2af4b5de2ba5d71eba2357626f6c69e7d7adb45773a7013e325cc07a3875efffedd25ba63e938c8f327a67a466f9a4134866a1cd1f9a4535126a2cd469a8f35de6bacd769af336526bdcd9a9b3336566cdcd969b8b370a723ce469b893912721ce429c83390271fce3e9c7b38f271dce3a9c73fffdb96b7008ce2fc3a3264def9b9136626bd4d489a4933ce666cca098e3311a60b4bec977f2e4a5b2cb3896172b7a558ca8494af28aa4fec9d0934725da4a4c91c91df230a44ac8689077203a3f0c7b48f0f1d6adbdd4f99c8b1af1f98b74b5ebe9dd8fc817a71f7c1f57fffc6756e8d349e3384ccb999519ce6644d259a9335326a5cd4a9afd353a6f8cdc79be137ba6f9cdf49c913926726ce4c9cf1392a725ce759ce939ce7394e719ce139be7374e6d9cd939ae7354e699cd1399e7337fff8dcf1b0234dce4e6cf737ca6e4cd9c9af9353e6934cf59999327e6394c4598292fae5df4b9196c92cde5854add95612a0e52b4a2993f9273e4d149759291246e47748c19129219e41d480d8fc11ece3c34759b705575a73cc6747e60dd297af27753f1e5e987de87d4fffefb926cfbee5a84b3676a50d47ea94751f6a27cd9ea94b529aa5254a7a951701ee04db54b86970cee195c31b86170bee175c2db85970aee155c29b851709ee135c25b849708ee115c21b841707ee0f5c1db838fcca727ffff7d7d51566e553fb9beb4f3aa7ddd13a8ff5366a145555ab057022aed54abb7076d5ed955afdb5a16a8ed3b5a49b43967bece15995b2d164eec8758e1b169621ec2d582db0015f4ebd35779ae995c7ee1b55af9cf51b05f73b7015e249cbcfa3175d1ee81e2ffffcda05ec135366e646499ba94bbe6e5cdcea645373e6e6d3a2a7994f36dd8dbb0b75f6ebadd6dbacb7576eaadd4dba8b74f6e9add2dba4b7476e8add0dba0b73f6e7adcedb9cb7376e6adccdb98b72f6e5adcaffff8d84bc4660c4d539ced37de6c04da19bab7452a7f4cf7a9b95562e1adc0babbf56c2dc5db5eb6636c12d6bdaaab4fb6942d11d9f6b3936672cb7d942b22b63a2c5dd88eb0c360d2c03d7daaf5b5e02ba9d726b7715616728c6ec7e68dd357b127793f2c5ea47e207db8d891b0ea01c6c5ffff368e3634cf9a7a150a6a4153fda84d52b2a6ad4aaa953540aa6bd500a9ff56caa7ed4fcabb95766b03d5ddac0b5812b01d602ac035802affd5feabfb57f2afdd5faabf357e2afbd5f6abebfffe37546788d41368a6fb55dbab69561eaad456aaa035352a58d484a8af50aa9ffd3d2a74b4de29a5d31ea5e34b1294bd26aa47b48428f1d1b6a3134572897d102a1ab42a283dd04ea0433fd27e3cf9a9edb3d02e1fd6089ca11b35f9f37555ed09de0fcd17a81f901f7ffffadb1a860baf97b24d51a84f3552a6b5456a95f5152a29d533a9b15416a81d506aa5d54b6a96552baa5554a6a945527aa4d5496a925523aa455486a90551faa3d5476a8e551baa355466a8c5517aa2d5456a8a7fff5d8336917754dfbac0d577aad8d584aaaeb6cea8254e0a967521aa2cd42ca8054f569d4537ba69d4c8697a52c7a53549b69205213a3cd46e68c6515fa265441686c50aba0fd41468124ff79f953e767b84f43ba3154be73e46eb7e66dd397b0a77b3f265ea87e087d8fffedb5538136d48b3317ce339545d9b4d6f969e7cc738d394f5aa5b54aeb7bd6f76dee5bdbb7b56f66dec5bd7b7ad6f56dea5bd3b7a56f46de85bcfb79d6f36de65bcbb7956f26de45bc7b78d6f16de25bc3b7849df1b93459affff1bb66d2b7518d8f394eaaddd12a9bd1856adad588b8737032b055bb2b7096d62d95dafeb5a36a92d3bda4ab43b67c2ce1d996b2d364f2c87d8e2b16b6222c2dd82eb0035f52bd3d77aae9b5c82defd5e29cf71a85f6036d75dd89c14f8e17311e941d87fff97ad9ba137eaa84d50daabb542ea98dc12aa6d37e2aacd55caabf6e16e32dc0ab6ab718ae1bdc60b8bf717ae2edc5cb8b7716ae2cdc58b8af715ae2adc54b8a7714ae28dc50b89f713ae26dc4cb897712ae24ffff9cfb5200b99d4ad9af1541e6e95586aa617466af054daab675826e1c5c0eb7c36ed2dc3db5ab65b6c02d69daa6b4f36932d0fd9f2b38b6662cb5d93eb2236392c5bd88ab0bb60c2c01d7d6af535df2ba7d722b8c3557a6fcc6ee7e6add417b2a77e3f2a5eb07e187da4ead1885b277fff8c2d187630e5481982f71b2a41cc19a85f719aa455cc0b97f72fae31dcbcb97772eae5cdcb8b96f72dae5adcb4b96772cae58dcb0b95f72bae56dcacb95772aae54dca8b94f729ae52dca4b947fffd3ac46798d3f39dea99364d8d9736aeadb5d17ab13187eaf1dc67b8757036df05bb3b70d6d66d965affb5a56a96d3c5a4bb43d67c6ce25997b2d564f6c8858e3b16d6226c2e582fb0055f56bd4577bae9d5c86e60d60b9ca51bbdf9bb7545ece9dfcfcc97b01f8e1f7bfff9785a9615171381cdd1aac137faab0d4ddab215226ac7558dab19562eac5560cac1d5786b06d639ac7158deb1b5635ac6958ceb195631ac6158beb17562dac5958aeb155629ac51589eb135625ac49588eb1117b1ffff36a13c1ce02ac3157aeadf5591aac954dea8554e1a969521ea2d542da8014f4e9d35379a6994c7e97952c5a53149ae91f5211a3c946de8c5515da261440e86b50a9a0f9413e8114ff59f913e6e7b74f41b98d58ea72e46f37e20dcad774a7543ee05e1c7cf07b58de1375a73f4dff9d01fffe74155349d077536a5bd535a9b770eee8ddd1ab8d17516e8e5d16ba857506ea05d3fba7d74f6e9e5d3bba7574e6e9c5d37ba6d74d6e9a5d33ba6574c6e985d2fba5d74b6e965d2bba5533e3fffc6c99aff354aac94dfc9ba73952adcdd21abcd72f6b07dc64b881704edf35bb9b7196d7ed995b05b5b16aaed3f5a51b44967dece5599db2e1650ec8b58e9b179623ec315835b0115f6ebd75781aea95c9eea2563c9d031bc5f88b7255d1e9d5cfb897881f3e1edbfffc6448deb3802ab1d567ab6f54e2e4d5c99ab2956eaadc5c95b929724ee495c91b921723ee475c8db919722ee455c89b911721ee435c85b909720ee415c81b90171fee3f5c7db8f971eee3d5c79b8f171dee3b7fff8ced584a73fd53a8c975422ab1558fba877476af2dcc3ac7771a6e1e5c0fb7c56ed6dc45b5bb65d6c06d6a5aa7b4f56936d1059f3b38d6666cb6593fb2256396c5c588bb0bd60c6c0257d7af555df6ba85723b92d56f26fec6f27e6cdd4d7b527813f305ebc7e307ddfffefce5f9d4cfa9b5b36b26ec46a39b533c426d3cdda9bb3395a702ce869cab3c22783cf069e0b3a1e781cf029e033c0277fcefe9dfb3bf277dcefa9df33be277bcef69deb3bd2779cef29de33bc2777ceee9ddbfffdf89bee69d09395e3274e019bb736ba6c0cd569a5333f2667cca298eb312260dcbee97832e525b3cb3a961b2b82559ca8694b328b24ffc9d2934b25e24a5c91e91e3231244bc86a907b20423f1c7b68f131d72ea3d63d9e091bd9f9c374f5ecc9df4fca17ab1f841f67fffcd833e8b3822701ce069cbf1b2272c4e899cb7396a72cce5d9d633982757ceae9d5b3ab2755ceaa9d533aa2753cea69d4b3a92751cea29d433a8274fce9e9d3b3a7274dce9a9d333a6274bce969d2b3a52749cf093ee5fffe742ce5e8c9138126ebcdaa9afb3542691ccf699933272637cc42982b2fa25ddcb8e96c32cd2583cada955b2a02529ca2693f327324cfc972928b2462475c8be9123219241bc80a8fbb1ec23c1c756b8db58fe75946cc7dd4dc0d78a27313e905d7c7bb078d6e5919dffffce618d451bde37c54e3b98f7482a875511ba8d730aea45dfbbbf577e6efc5df7bbed77d6efa5df3bbe577c6ef85defbbdd77b6ef65debbbd577a6ef45de7bbcd7796ef25de3bbc57786ef05ddfbbbdfffdb95467a8d3b56eeb09c6208d953ac2ea55d1eabd17312e4bdc6ab87b7042df1dbb6b7136d72d97db02b5ab6aa2d3dda4eb44367d2ce3d99ab2db6502c89d8e6b1736232c2fd832b00b5f62bd5d77eaea35c92efe56429e151bd1f9db7525ed29e00fcb97ae1f8a1f73fffc6ceaa7d54f6745d53baad1398aab2d69fac2156feb4e5614ac815a66b08d697ad2d5a56b4a5693ad255a46b48568fad1d5a36b46568bad155a26b445687ad0d5a16b425683ad055a06b40567facfd59f6b3e7fff8df33a22759d63eac2b5792ae05593aacd54e6a8654dfa9655216a2c542ba7fd4f469d25377a6954c7697852c3a52d49a691e520fa3c546d68c4515ba25d440686a50a7a0f541368104ff39f8d3e667b64f3fbbfb5a62786c6cf7e7edd597b6a7843f365ec87e487e0fffe9d66a7255109d1956f6af755edabd95916b0b55e9acdf579eb36d66cacd759aab34d668accf599ab32d664acc7598ab30d660acbf597ab2ed65cacb7596ab2cd658acaf595ab2ad654aca7594ab28d650ac9ffffd3ad569b9d695906b0bd5eaab835656ab4d53caa1f538aa5ad488a8b750baa00d3d4a74f4dea9a6d320a5e74b1a94cd26ca47f484a8f2d1b8a317457a898d104a1af42aa83ed050a0473fda7e4cf9c9edf3d0aea4d66e9e191a99fa2375b5ee49e24fd017b71f9c1f96746ffff9d1555aaaf7d619ac3759c2e7a5cf3ace373c6e785cefb9dd73b6e765cebb9d573a6e745ce7b9cd7396e725ce3b9c57386e705cdfb9bd7376e6e5cdbb9b57366e6c5cd7b9ad7356e6a5cd3b9a57346e684f0b9cc95913fffd61abc0157c2ae1d596ba97747eb4d5cc5b93171aee1f5c11b7c96ededc55b5db6616c0ed6b5aa9b4f9693ed1159f5b391666ecb75941b229639ec5d588db0c160cec0357d9af595dfeba95725b9e559ca74746a87d7edb59775a7043e365cc87a48760ffff5875789d646ac95570ab245643ba9d7806f16ddffbc5778aaf14de28bc4f789af12de24bc47788af10de20bc3f787af0ede1cbc37786af0cde18bc2f785af0ade14bc27784af08de10bc1f783af06de0cbc17fffd78b556bace75a7aeff55f2ab8b5662ea65d22b9eb7322e4ddc6eb8837052df3dbbab71b6d82d99db06b5b36ab2d3fda52b44b67e2ce5d99eb2e36512c8bd8eab17b6242c31d836b0135f72bd7d782aeab5ca2f17d6479e1d19edf9eb7575ed69e08fce17b31f941f857777fff5d7ebc5d7a22f435e84bd057a02f3f5e7cbcf579e2f3b5e74bce579c2f375e6cbcd579a2f335e64bcc57982f2f5e5cbcb57962f2b5e54bca57942f275e4cbc957922f235e44bc857902f1f5e3cbc7578e2f6cfffebc69776aec05d26b99971cae0c5bbeb6c96c2ad585a56b3f9668aca458eeb12960eabf05786ae595b4ab3c561eab8955aaa8854b6a8b9500a9d4534ea5e94a6a92051e6a31944ca86c507ea0493f2a7b8bc5d59d675b46fa7e2adcbd7a3275b3ee85e2c7d107b97c729e17fffcdb07e79565e30f5d7cbaf775eaebcdd78baef75daebadd74bae775caeb8dd70badf75baeb6dd6cbad775aaeb4dd68bacf759aeb2dd64bac7758aeb0dd60babf757aeaedd5cbab7756aeacdd58baaffffd3aebee9ad4378c2f023f148da13ad6ea7dd23b9ed7326e4e5c6fb8857056df45bbbb71d6d86d9a5b07b5b56ab6d405a53b44d67e6ce6599fb2e56516c8c58ebb17d6246c325837b0155f76bd85783aead5ca6ebed6749e1f1a91fa037585edc9e18fce97b41f961f8bfffc6d38d4f1cb6352c6d18dfb1ca639447278e4d1bee39247238e451c86390471f8e3d1c7638e471b8e351c6638c47178e2d1c5638a47138e251c46388470f8e1d1c36386470b8e151c2638447078e0d1c163827fff8dfd1b4a354c67c8c95188a2f8c5c88b3715ba2a0c51489cf12ea246c4608867101a1ecc3ac86ff0d4a192c2f885970a7a138c244842f07aa0dec19082c704da084c0dc815f020a02ac0287ff6ff39fd0bf74baa15872788c72a7e82dd697b7a7883f3e5ed87e687e45e30fbb3fffcddd8beb5712ed55da9bb51769eed35da5bb49768eed15da1bb41767eecf5d9dbb39766eecd5d99bb31765eecb5d95bb29764eec95d91bb21763eec75d8dbb19762eec55d89bb11761eec35d85bb08bdc5f8b7fffaced78b2f014e078e4b75faea8dd24b9ef732ae4edc70b887705adf4dbbcb71f6d8ad9adb08b5b76abad40da54b44f67eace6d9a0b2e7651ac8cd8ecb17f624ac32d838b0175f7abd8d784aeaf5caaed5d69d9d6f1b51f75b7025e329cc0fa3975e1eea1e33fffce8fabe33ae275d5dd8bbaf775aeeaddd4bba7774aee8ddd0bb9f773aee6ddccbb97772aee4ddc8bb8f771aee2ddc4bb87770aee0ddc0bb7f76faededdbcbb7776eaedcddb8bb6f76daedaddb4bb6776caed8cf139d23fffeb3cde31bc0f382aed6dd80baa7749ae7cdcccb93f71cae22dc18b7d76efadc8db64b66f6c2ad6edab0b507695ad14d9fcb39f668acbad948b23763bac60d894b0cf60eac06d7e0af675e1abacd72cbbb55a8a75cc6d57ddadc1178da7323e925d807bb878e9e2dfffeb24d61ead415a8eb7e56fbadf55be6b7c56f7aded5bd6b7a56f3ade55bc6b7856efaddd5bb6b7656ebadd55ba6b7456e7adcd5b96b7256e3adc55b86b7056dfadbd5b76b6e56dbadb55b66b6c56d7adadfffe75dd6a4acef5932b0fd5f3ab8d5666ab6553faa255396a5c548ba8bd50c6a0253d7a7554df69a85323a5ed4b2694e526fa48548568f451bba31d458689a5107a1b542b68405053a04d3fe67e64f9f9ee53d16f1956fd9e251cadfa137595ee09e1cfcf17b51f981f8df8c7fffacf1798636b5e05bcbd7976f2e5e5bbcb57966f2c5e57bcad7956f2a5e53bca57946f285e4fbc9d7936f265e4bbc957926f245e47bc8d7916f225e43bc857906f205e3fbc7d78f6f1e5e3bbc7578e6f1c3f43ffff1cb2b7f5e33bc077766ed65d7fbaa57496e7c5ccbb93d71c6e225c17b7d56ef6dc85b63b66d6c26d6e5aafb5056956d1459fbb39d6686cba5947b23563b6c605893b0cd60e6c0657dfaf655e16bac572bbcbf59ea75e46fc7e2edcb97a2a75c3ee65e287d087b8ffff5936b535e34bd1b7a32f45de8abd137a22f43de86bd0b7a12f41de82bd037a02f3fde7ebcfb79f2f3dde7abcf379e2f3bde76bceb79d2f39de72bce379c2f37de6ebcdb79b2f35de6abcd379a2f33de66bccbfffeb25d6a5bcc178d6f045ddbbb5d7606eaa5d27b9f57336e505c73b88d7066df65bbfb7256d96d9c5b0bb5bd6ac6d425a57b45567f6ce859a3b2ed6526c8e58efb1856256c34583bb01d5f86bda5787aeb55cb6f4756ff9e291cb9fa2b75c5ee69e28fd097b81f9e1f9bfffd6a7ada75b4ab68d6d0ad9f5b3ab66d6ccad975b2ab64d6c8ad8f5b1ab62d6c4ad875b0ab60d6c0ad7f5afab5ed6bcad775aeab5cd6b8ad6f5adab5ad6b4ad675acab58d6b0ad5f5abab56d6acad575aaab54d700ffff5aa2b3dd64eac4157d2ae3d59aaadb5502a89d4e6a9735232a2fd432a80b4f629d5d37ea6a34c9297bd2caa53b49c2921d216a3d346f28c7d162a26b442286dd0aea1034152813cffa9f9b3e827b9cf46bd1f5b5275f47007e32dcc17a3a75e3eea5e307d187baffff38de326ce359c6938ce7194e319c6138be7174e2d9c5938ae7154e299c51389e7134e259c49388e7114e219c41387e70f4e1d9c39386e70d4e199c31385e70b4e159c29384e7094e119c21383e7074e0d9c193c5637fcebd9d21398ffffce099bb936be6c14d559a5133ee6674ca198e9311e60d4bed97812e4e5b34b3996192b7e5594a8594b128ae4ff49d1934925de4a5491d91e1230e44b48699079203e3f147b58f111d6ef0356219c6d193df33367d5d289aacf6116d91de01c1ffffc702bcc57aeef5d5eb9bd717adef5b5eb5bd697acef595eb1bd617abef575eadbd597aaef555ea9bd517a9ef535ea5bd497a8ef515ea1bd417a7ef4f5e9dbd397a6ef4d5e99bd317a5ef4b5e95bd297a4ef497fff8e037a42f31de36bc137772ed7dd82baab74a2e7ddcceb94371d2e23dc1ab7db6f02dc9db66b6736c32d6fdab2b50b6962d15d9feb3a36692cbbd94ab23b63c2c61d896b0d360f2c07d7e2af6b5e22badd72ebd795c0678bc72f7e8cdd757ba278b3f445ee47e807e7ffff7baaf74dee8bdcf7b9af72dee4bdc77b8af70dee0bdbf7b7af6ededcbdb77b6af6cded8bdaf7b5af6aded4bda77b4af68ded0bd9f7b3af66deccbd977b2af64dec8bd8f7b1af62dec4bd877b0af60dec0bd7ffffef5ede91bcc978def055dddbb61760eeab5d29b9f9733ee515c75b891706edf75bc1b7296d9ed9d5b0db5c16aced435a59b45967fece959a5b2f1652ec8f58f1b189625ec35583db0215f8ebdb5789aeb95cbef75d7029e311cc1fa3b75e5eea9e30fd197ba1fa21fa3fffceeb9dd53ba67744ee79dcd3b967724ee39dc53b867704edf9dbd3b7676e4edb9db53b6676c4ed79dad3b5676a4ed39da53b467684ecf9d9d3b367664ecb9d953b267644ec79d8d3b167624ec39d853b067604f19ffff3afe7494e659c71382e6ef4db19b09355e6954cfd99a1328e63b4c4998392fbe5e14b9596d12cee5874ae195692a1e52d4a2d9401274e4d349799299247e47948c5913121ae41f48118fc91ede3c5475dbd7d5b5677647037e34dcc57a4275f3eec5e347d207bb
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 24300 24786)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 24300 24786 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n96 := eval% (catRows 24300 (row 12 45 45 P) 96 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n96eq : catRows 24300 (row 12 45 45 P) 96 0 = block0n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block96n97 := eval% (catRows 24300 (row 12 45 45 P) 97 96)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96n97eq : catRows 24300 (row 12 45 45 P) 97 96 = block96n97 := by decide +kernel
def block0n193 := block0n96 + (block96n97 <<< 2332800)
theorem block0n193eq : catRows 24300 (row 12 45 45 P) 193 0 = block0n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 0 block0n96 block96n97 block0n96eq block96n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block193n97 := eval% (catRows 24300 (row 12 45 45 P) 97 193)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block193n97eq : catRows 24300 (row 12 45 45 P) 97 193 = block193n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block290n97 := eval% (catRows 24300 (row 12 45 45 P) 97 290)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block290n97eq : catRows 24300 (row 12 45 45 P) 97 290 = block290n97 := by decide +kernel
def block193n194 := block193n97 + (block290n97 <<< 2357100)
theorem block193n194eq : catRows 24300 (row 12 45 45 P) 194 193 = block193n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 193 block193n97 block290n97 block193n97eq block290n97eq
def block0n387 := block0n193 + (block193n194 <<< 4689900)
theorem block0n387eq : catRows 24300 (row 12 45 45 P) 387 0 = block0n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 0 block0n193 block193n194 block0n193eq block193n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block387n96 := eval% (catRows 24300 (row 12 45 45 P) 96 387)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block387n96eq : catRows 24300 (row 12 45 45 P) 96 387 = block387n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block483n97 := eval% (catRows 24300 (row 12 45 45 P) 97 483)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block483n97eq : catRows 24300 (row 12 45 45 P) 97 483 = block483n97 := by decide +kernel
def block387n193 := block387n96 + (block483n97 <<< 2332800)
theorem block387n193eq : catRows 24300 (row 12 45 45 P) 193 387 = block387n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 387 block387n96 block483n97 block387n96eq block483n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block580n97 := eval% (catRows 24300 (row 12 45 45 P) 97 580)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block580n97eq : catRows 24300 (row 12 45 45 P) 97 580 = block580n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block677n97 := eval% (catRows 24300 (row 12 45 45 P) 97 677)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block677n97eq : catRows 24300 (row 12 45 45 P) 97 677 = block677n97 := by decide +kernel
def block580n194 := block580n97 + (block677n97 <<< 2357100)
theorem block580n194eq : catRows 24300 (row 12 45 45 P) 194 580 = block580n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 580 block580n97 block677n97 block580n97eq block677n97eq
def block387n387 := block387n193 + (block580n194 <<< 4689900)
theorem block387n387eq : catRows 24300 (row 12 45 45 P) 387 387 = block387n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 387 block387n193 block580n194 block387n193eq block580n194eq
def block0n774 := block0n387 + (block387n387 <<< 9404100)
theorem block0n774eq : catRows 24300 (row 12 45 45 P) 774 0 = block0n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 0 block0n387 block387n387 block0n387eq block387n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block774n96 := eval% (catRows 24300 (row 12 45 45 P) 96 774)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block774n96eq : catRows 24300 (row 12 45 45 P) 96 774 = block774n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block870n97 := eval% (catRows 24300 (row 12 45 45 P) 97 870)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block870n97eq : catRows 24300 (row 12 45 45 P) 97 870 = block870n97 := by decide +kernel
def block774n193 := block774n96 + (block870n97 <<< 2332800)
theorem block774n193eq : catRows 24300 (row 12 45 45 P) 193 774 = block774n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 774 block774n96 block870n97 block774n96eq block870n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block967n97 := eval% (catRows 24300 (row 12 45 45 P) 97 967)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block967n97eq : catRows 24300 (row 12 45 45 P) 97 967 = block967n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1064n97 := eval% (catRows 24300 (row 12 45 45 P) 97 1064)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1064n97eq : catRows 24300 (row 12 45 45 P) 97 1064 = block1064n97 := by decide +kernel
def block967n194 := block967n97 + (block1064n97 <<< 2357100)
theorem block967n194eq : catRows 24300 (row 12 45 45 P) 194 967 = block967n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 967 block967n97 block1064n97 block967n97eq block1064n97eq
def block774n387 := block774n193 + (block967n194 <<< 4689900)
theorem block774n387eq : catRows 24300 (row 12 45 45 P) 387 774 = block774n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 774 block774n193 block967n194 block774n193eq block967n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1161n97 := eval% (catRows 24300 (row 12 45 45 P) 97 1161)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1161n97eq : catRows 24300 (row 12 45 45 P) 97 1161 = block1161n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1258n97 := eval% (catRows 24300 (row 12 45 45 P) 97 1258)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1258n97eq : catRows 24300 (row 12 45 45 P) 97 1258 = block1258n97 := by decide +kernel
def block1161n194 := block1161n97 + (block1258n97 <<< 2357100)
theorem block1161n194eq : catRows 24300 (row 12 45 45 P) 194 1161 = block1161n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 1161 block1161n97 block1258n97 block1161n97eq block1258n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1355n97 := eval% (catRows 24300 (row 12 45 45 P) 97 1355)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1355n97eq : catRows 24300 (row 12 45 45 P) 97 1355 = block1355n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1452n97 := eval% (catRows 24300 (row 12 45 45 P) 97 1452)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1452n97eq : catRows 24300 (row 12 45 45 P) 97 1452 = block1452n97 := by decide +kernel
def block1355n194 := block1355n97 + (block1452n97 <<< 2357100)
theorem block1355n194eq : catRows 24300 (row 12 45 45 P) 194 1355 = block1355n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 1355 block1355n97 block1452n97 block1355n97eq block1452n97eq
def block1161n388 := block1161n194 + (block1355n194 <<< 4714200)
theorem block1161n388eq : catRows 24300 (row 12 45 45 P) 388 1161 = block1161n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 1161 block1161n194 block1355n194 block1161n194eq block1355n194eq
def block774n775 := block774n387 + (block1161n388 <<< 9404100)
theorem block774n775eq : catRows 24300 (row 12 45 45 P) 775 774 = block774n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 774 block774n387 block1161n388 block774n387eq block1161n388eq
def block0n1549 := block0n774 + (block774n775 <<< 18808200)
theorem block0n1549eq : catRows 24300 (row 12 45 45 P) 1549 0 = block0n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 0 block0n774 block774n775 block0n774eq block774n775eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1549n96 := eval% (catRows 24300 (row 12 45 45 P) 96 1549)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1549n96eq : catRows 24300 (row 12 45 45 P) 96 1549 = block1549n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1645n97 := eval% (catRows 24300 (row 12 45 45 P) 97 1645)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1645n97eq : catRows 24300 (row 12 45 45 P) 97 1645 = block1645n97 := by decide +kernel
def block1549n193 := block1549n96 + (block1645n97 <<< 2332800)
theorem block1549n193eq : catRows 24300 (row 12 45 45 P) 193 1549 = block1549n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 1549 block1549n96 block1645n97 block1549n96eq block1645n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1742n97 := eval% (catRows 24300 (row 12 45 45 P) 97 1742)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1742n97eq : catRows 24300 (row 12 45 45 P) 97 1742 = block1742n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1839n97 := eval% (catRows 24300 (row 12 45 45 P) 97 1839)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1839n97eq : catRows 24300 (row 12 45 45 P) 97 1839 = block1839n97 := by decide +kernel
def block1742n194 := block1742n97 + (block1839n97 <<< 2357100)
theorem block1742n194eq : catRows 24300 (row 12 45 45 P) 194 1742 = block1742n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 1742 block1742n97 block1839n97 block1742n97eq block1839n97eq
def block1549n387 := block1549n193 + (block1742n194 <<< 4689900)
theorem block1549n387eq : catRows 24300 (row 12 45 45 P) 387 1549 = block1549n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 1549 block1549n193 block1742n194 block1549n193eq block1742n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1936n96 := eval% (catRows 24300 (row 12 45 45 P) 96 1936)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1936n96eq : catRows 24300 (row 12 45 45 P) 96 1936 = block1936n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2032n97 := eval% (catRows 24300 (row 12 45 45 P) 97 2032)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2032n97eq : catRows 24300 (row 12 45 45 P) 97 2032 = block2032n97 := by decide +kernel
def block1936n193 := block1936n96 + (block2032n97 <<< 2332800)
theorem block1936n193eq : catRows 24300 (row 12 45 45 P) 193 1936 = block1936n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 1936 block1936n96 block2032n97 block1936n96eq block2032n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2129n97 := eval% (catRows 24300 (row 12 45 45 P) 97 2129)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2129n97eq : catRows 24300 (row 12 45 45 P) 97 2129 = block2129n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2226n97 := eval% (catRows 24300 (row 12 45 45 P) 97 2226)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2226n97eq : catRows 24300 (row 12 45 45 P) 97 2226 = block2226n97 := by decide +kernel
def block2129n194 := block2129n97 + (block2226n97 <<< 2357100)
theorem block2129n194eq : catRows 24300 (row 12 45 45 P) 194 2129 = block2129n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 2129 block2129n97 block2226n97 block2129n97eq block2226n97eq
def block1936n387 := block1936n193 + (block2129n194 <<< 4689900)
theorem block1936n387eq : catRows 24300 (row 12 45 45 P) 387 1936 = block1936n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 1936 block1936n193 block2129n194 block1936n193eq block2129n194eq
def block1549n774 := block1549n387 + (block1936n387 <<< 9404100)
theorem block1549n774eq : catRows 24300 (row 12 45 45 P) 774 1549 = block1549n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 1549 block1549n387 block1936n387 block1549n387eq block1936n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2323n96 := eval% (catRows 24300 (row 12 45 45 P) 96 2323)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2323n96eq : catRows 24300 (row 12 45 45 P) 96 2323 = block2323n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2419n97 := eval% (catRows 24300 (row 12 45 45 P) 97 2419)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2419n97eq : catRows 24300 (row 12 45 45 P) 97 2419 = block2419n97 := by decide +kernel
def block2323n193 := block2323n96 + (block2419n97 <<< 2332800)
theorem block2323n193eq : catRows 24300 (row 12 45 45 P) 193 2323 = block2323n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 2323 block2323n96 block2419n97 block2323n96eq block2419n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2516n97 := eval% (catRows 24300 (row 12 45 45 P) 97 2516)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2516n97eq : catRows 24300 (row 12 45 45 P) 97 2516 = block2516n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2613n97 := eval% (catRows 24300 (row 12 45 45 P) 97 2613)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2613n97eq : catRows 24300 (row 12 45 45 P) 97 2613 = block2613n97 := by decide +kernel
def block2516n194 := block2516n97 + (block2613n97 <<< 2357100)
theorem block2516n194eq : catRows 24300 (row 12 45 45 P) 194 2516 = block2516n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 2516 block2516n97 block2613n97 block2516n97eq block2613n97eq
def block2323n387 := block2323n193 + (block2516n194 <<< 4689900)
theorem block2323n387eq : catRows 24300 (row 12 45 45 P) 387 2323 = block2323n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 2323 block2323n193 block2516n194 block2323n193eq block2516n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2710n97 := eval% (catRows 24300 (row 12 45 45 P) 97 2710)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2710n97eq : catRows 24300 (row 12 45 45 P) 97 2710 = block2710n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2807n97 := eval% (catRows 24300 (row 12 45 45 P) 97 2807)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2807n97eq : catRows 24300 (row 12 45 45 P) 97 2807 = block2807n97 := by decide +kernel
def block2710n194 := block2710n97 + (block2807n97 <<< 2357100)
theorem block2710n194eq : catRows 24300 (row 12 45 45 P) 194 2710 = block2710n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 2710 block2710n97 block2807n97 block2710n97eq block2807n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2904n97 := eval% (catRows 24300 (row 12 45 45 P) 97 2904)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2904n97eq : catRows 24300 (row 12 45 45 P) 97 2904 = block2904n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3001n97 := eval% (catRows 24300 (row 12 45 45 P) 97 3001)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3001n97eq : catRows 24300 (row 12 45 45 P) 97 3001 = block3001n97 := by decide +kernel
def block2904n194 := block2904n97 + (block3001n97 <<< 2357100)
theorem block2904n194eq : catRows 24300 (row 12 45 45 P) 194 2904 = block2904n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 2904 block2904n97 block3001n97 block2904n97eq block3001n97eq
def block2710n388 := block2710n194 + (block2904n194 <<< 4714200)
theorem block2710n388eq : catRows 24300 (row 12 45 45 P) 388 2710 = block2710n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 2710 block2710n194 block2904n194 block2710n194eq block2904n194eq
def block2323n775 := block2323n387 + (block2710n388 <<< 9404100)
theorem block2323n775eq : catRows 24300 (row 12 45 45 P) 775 2323 = block2323n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 2323 block2323n387 block2710n388 block2323n387eq block2710n388eq
def block1549n1549 := block1549n774 + (block2323n775 <<< 18808200)
theorem block1549n1549eq : catRows 24300 (row 12 45 45 P) 1549 1549 = block1549n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 1549 block1549n774 block2323n775 block1549n774eq block2323n775eq
def block0n3098 := block0n1549 + (block1549n1549 <<< 37640700)
theorem block0n3098eq : catRows 24300 (row 12 45 45 P) 3098 0 = block0n3098 :=
  PivotSteps.join 24300 (row 12 45 45 P) 1549 1549 0 block0n1549 block1549n1549 block0n1549eq block1549n1549eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3098n96 := eval% (catRows 24300 (row 12 45 45 P) 96 3098)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3098n96eq : catRows 24300 (row 12 45 45 P) 96 3098 = block3098n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3194n97 := eval% (catRows 24300 (row 12 45 45 P) 97 3194)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3194n97eq : catRows 24300 (row 12 45 45 P) 97 3194 = block3194n97 := by decide +kernel
def block3098n193 := block3098n96 + (block3194n97 <<< 2332800)
theorem block3098n193eq : catRows 24300 (row 12 45 45 P) 193 3098 = block3098n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 3098 block3098n96 block3194n97 block3098n96eq block3194n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3291n97 := eval% (catRows 24300 (row 12 45 45 P) 97 3291)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3291n97eq : catRows 24300 (row 12 45 45 P) 97 3291 = block3291n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3388n97 := eval% (catRows 24300 (row 12 45 45 P) 97 3388)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3388n97eq : catRows 24300 (row 12 45 45 P) 97 3388 = block3388n97 := by decide +kernel
def block3291n194 := block3291n97 + (block3388n97 <<< 2357100)
theorem block3291n194eq : catRows 24300 (row 12 45 45 P) 194 3291 = block3291n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 3291 block3291n97 block3388n97 block3291n97eq block3388n97eq
def block3098n387 := block3098n193 + (block3291n194 <<< 4689900)
theorem block3098n387eq : catRows 24300 (row 12 45 45 P) 387 3098 = block3098n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 3098 block3098n193 block3291n194 block3098n193eq block3291n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3485n96 := eval% (catRows 24300 (row 12 45 45 P) 96 3485)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3485n96eq : catRows 24300 (row 12 45 45 P) 96 3485 = block3485n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3581n97 := eval% (catRows 24300 (row 12 45 45 P) 97 3581)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3581n97eq : catRows 24300 (row 12 45 45 P) 97 3581 = block3581n97 := by decide +kernel
def block3485n193 := block3485n96 + (block3581n97 <<< 2332800)
theorem block3485n193eq : catRows 24300 (row 12 45 45 P) 193 3485 = block3485n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 3485 block3485n96 block3581n97 block3485n96eq block3581n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3678n97 := eval% (catRows 24300 (row 12 45 45 P) 97 3678)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3678n97eq : catRows 24300 (row 12 45 45 P) 97 3678 = block3678n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3775n97 := eval% (catRows 24300 (row 12 45 45 P) 97 3775)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3775n97eq : catRows 24300 (row 12 45 45 P) 97 3775 = block3775n97 := by decide +kernel
def block3678n194 := block3678n97 + (block3775n97 <<< 2357100)
theorem block3678n194eq : catRows 24300 (row 12 45 45 P) 194 3678 = block3678n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 3678 block3678n97 block3775n97 block3678n97eq block3775n97eq
def block3485n387 := block3485n193 + (block3678n194 <<< 4689900)
theorem block3485n387eq : catRows 24300 (row 12 45 45 P) 387 3485 = block3485n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 3485 block3485n193 block3678n194 block3485n193eq block3678n194eq
def block3098n774 := block3098n387 + (block3485n387 <<< 9404100)
theorem block3098n774eq : catRows 24300 (row 12 45 45 P) 774 3098 = block3098n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 3098 block3098n387 block3485n387 block3098n387eq block3485n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3872n96 := eval% (catRows 24300 (row 12 45 45 P) 96 3872)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3872n96eq : catRows 24300 (row 12 45 45 P) 96 3872 = block3872n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3968n97 := eval% (catRows 24300 (row 12 45 45 P) 97 3968)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3968n97eq : catRows 24300 (row 12 45 45 P) 97 3968 = block3968n97 := by decide +kernel
def block3872n193 := block3872n96 + (block3968n97 <<< 2332800)
theorem block3872n193eq : catRows 24300 (row 12 45 45 P) 193 3872 = block3872n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 3872 block3872n96 block3968n97 block3872n96eq block3968n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4065n97 := eval% (catRows 24300 (row 12 45 45 P) 97 4065)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4065n97eq : catRows 24300 (row 12 45 45 P) 97 4065 = block4065n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4162n97 := eval% (catRows 24300 (row 12 45 45 P) 97 4162)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4162n97eq : catRows 24300 (row 12 45 45 P) 97 4162 = block4162n97 := by decide +kernel
def block4065n194 := block4065n97 + (block4162n97 <<< 2357100)
theorem block4065n194eq : catRows 24300 (row 12 45 45 P) 194 4065 = block4065n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 4065 block4065n97 block4162n97 block4065n97eq block4162n97eq
def block3872n387 := block3872n193 + (block4065n194 <<< 4689900)
theorem block3872n387eq : catRows 24300 (row 12 45 45 P) 387 3872 = block3872n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 3872 block3872n193 block4065n194 block3872n193eq block4065n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4259n97 := eval% (catRows 24300 (row 12 45 45 P) 97 4259)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4259n97eq : catRows 24300 (row 12 45 45 P) 97 4259 = block4259n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4356n97 := eval% (catRows 24300 (row 12 45 45 P) 97 4356)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4356n97eq : catRows 24300 (row 12 45 45 P) 97 4356 = block4356n97 := by decide +kernel
def block4259n194 := block4259n97 + (block4356n97 <<< 2357100)
theorem block4259n194eq : catRows 24300 (row 12 45 45 P) 194 4259 = block4259n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 4259 block4259n97 block4356n97 block4259n97eq block4356n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4453n97 := eval% (catRows 24300 (row 12 45 45 P) 97 4453)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4453n97eq : catRows 24300 (row 12 45 45 P) 97 4453 = block4453n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4550n97 := eval% (catRows 24300 (row 12 45 45 P) 97 4550)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4550n97eq : catRows 24300 (row 12 45 45 P) 97 4550 = block4550n97 := by decide +kernel
def block4453n194 := block4453n97 + (block4550n97 <<< 2357100)
theorem block4453n194eq : catRows 24300 (row 12 45 45 P) 194 4453 = block4453n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 4453 block4453n97 block4550n97 block4453n97eq block4550n97eq
def block4259n388 := block4259n194 + (block4453n194 <<< 4714200)
theorem block4259n388eq : catRows 24300 (row 12 45 45 P) 388 4259 = block4259n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 4259 block4259n194 block4453n194 block4259n194eq block4453n194eq
def block3872n775 := block3872n387 + (block4259n388 <<< 9404100)
theorem block3872n775eq : catRows 24300 (row 12 45 45 P) 775 3872 = block3872n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 3872 block3872n387 block4259n388 block3872n387eq block4259n388eq
def block3098n1549 := block3098n774 + (block3872n775 <<< 18808200)
theorem block3098n1549eq : catRows 24300 (row 12 45 45 P) 1549 3098 = block3098n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 3098 block3098n774 block3872n775 block3098n774eq block3872n775eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4647n96 := eval% (catRows 24300 (row 12 45 45 P) 96 4647)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4647n96eq : catRows 24300 (row 12 45 45 P) 96 4647 = block4647n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4743n97 := eval% (catRows 24300 (row 12 45 45 P) 97 4743)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4743n97eq : catRows 24300 (row 12 45 45 P) 97 4743 = block4743n97 := by decide +kernel
def block4647n193 := block4647n96 + (block4743n97 <<< 2332800)
theorem block4647n193eq : catRows 24300 (row 12 45 45 P) 193 4647 = block4647n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 4647 block4647n96 block4743n97 block4647n96eq block4743n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4840n97 := eval% (catRows 24300 (row 12 45 45 P) 97 4840)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4840n97eq : catRows 24300 (row 12 45 45 P) 97 4840 = block4840n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4937n97 := eval% (catRows 24300 (row 12 45 45 P) 97 4937)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4937n97eq : catRows 24300 (row 12 45 45 P) 97 4937 = block4937n97 := by decide +kernel
def block4840n194 := block4840n97 + (block4937n97 <<< 2357100)
theorem block4840n194eq : catRows 24300 (row 12 45 45 P) 194 4840 = block4840n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 4840 block4840n97 block4937n97 block4840n97eq block4937n97eq
def block4647n387 := block4647n193 + (block4840n194 <<< 4689900)
theorem block4647n387eq : catRows 24300 (row 12 45 45 P) 387 4647 = block4647n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 4647 block4647n193 block4840n194 block4647n193eq block4840n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5034n96 := eval% (catRows 24300 (row 12 45 45 P) 96 5034)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5034n96eq : catRows 24300 (row 12 45 45 P) 96 5034 = block5034n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5130n97 := eval% (catRows 24300 (row 12 45 45 P) 97 5130)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5130n97eq : catRows 24300 (row 12 45 45 P) 97 5130 = block5130n97 := by decide +kernel
def block5034n193 := block5034n96 + (block5130n97 <<< 2332800)
theorem block5034n193eq : catRows 24300 (row 12 45 45 P) 193 5034 = block5034n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 5034 block5034n96 block5130n97 block5034n96eq block5130n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5227n97 := eval% (catRows 24300 (row 12 45 45 P) 97 5227)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5227n97eq : catRows 24300 (row 12 45 45 P) 97 5227 = block5227n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5324n97 := eval% (catRows 24300 (row 12 45 45 P) 97 5324)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5324n97eq : catRows 24300 (row 12 45 45 P) 97 5324 = block5324n97 := by decide +kernel
def block5227n194 := block5227n97 + (block5324n97 <<< 2357100)
theorem block5227n194eq : catRows 24300 (row 12 45 45 P) 194 5227 = block5227n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 5227 block5227n97 block5324n97 block5227n97eq block5324n97eq
def block5034n387 := block5034n193 + (block5227n194 <<< 4689900)
theorem block5034n387eq : catRows 24300 (row 12 45 45 P) 387 5034 = block5034n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 5034 block5034n193 block5227n194 block5034n193eq block5227n194eq
def block4647n774 := block4647n387 + (block5034n387 <<< 9404100)
theorem block4647n774eq : catRows 24300 (row 12 45 45 P) 774 4647 = block4647n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 4647 block4647n387 block5034n387 block4647n387eq block5034n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5421n96 := eval% (catRows 24300 (row 12 45 45 P) 96 5421)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5421n96eq : catRows 24300 (row 12 45 45 P) 96 5421 = block5421n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5517n97 := eval% (catRows 24300 (row 12 45 45 P) 97 5517)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5517n97eq : catRows 24300 (row 12 45 45 P) 97 5517 = block5517n97 := by decide +kernel
def block5421n193 := block5421n96 + (block5517n97 <<< 2332800)
theorem block5421n193eq : catRows 24300 (row 12 45 45 P) 193 5421 = block5421n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 5421 block5421n96 block5517n97 block5421n96eq block5517n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5614n97 := eval% (catRows 24300 (row 12 45 45 P) 97 5614)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5614n97eq : catRows 24300 (row 12 45 45 P) 97 5614 = block5614n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5711n97 := eval% (catRows 24300 (row 12 45 45 P) 97 5711)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5711n97eq : catRows 24300 (row 12 45 45 P) 97 5711 = block5711n97 := by decide +kernel
def block5614n194 := block5614n97 + (block5711n97 <<< 2357100)
theorem block5614n194eq : catRows 24300 (row 12 45 45 P) 194 5614 = block5614n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 5614 block5614n97 block5711n97 block5614n97eq block5711n97eq
def block5421n387 := block5421n193 + (block5614n194 <<< 4689900)
theorem block5421n387eq : catRows 24300 (row 12 45 45 P) 387 5421 = block5421n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 5421 block5421n193 block5614n194 block5421n193eq block5614n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5808n97 := eval% (catRows 24300 (row 12 45 45 P) 97 5808)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5808n97eq : catRows 24300 (row 12 45 45 P) 97 5808 = block5808n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5905n97 := eval% (catRows 24300 (row 12 45 45 P) 97 5905)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5905n97eq : catRows 24300 (row 12 45 45 P) 97 5905 = block5905n97 := by decide +kernel
def block5808n194 := block5808n97 + (block5905n97 <<< 2357100)
theorem block5808n194eq : catRows 24300 (row 12 45 45 P) 194 5808 = block5808n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 5808 block5808n97 block5905n97 block5808n97eq block5905n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6002n97 := eval% (catRows 24300 (row 12 45 45 P) 97 6002)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6002n97eq : catRows 24300 (row 12 45 45 P) 97 6002 = block6002n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6099n97 := eval% (catRows 24300 (row 12 45 45 P) 97 6099)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6099n97eq : catRows 24300 (row 12 45 45 P) 97 6099 = block6099n97 := by decide +kernel
def block6002n194 := block6002n97 + (block6099n97 <<< 2357100)
theorem block6002n194eq : catRows 24300 (row 12 45 45 P) 194 6002 = block6002n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 6002 block6002n97 block6099n97 block6002n97eq block6099n97eq
def block5808n388 := block5808n194 + (block6002n194 <<< 4714200)
theorem block5808n388eq : catRows 24300 (row 12 45 45 P) 388 5808 = block5808n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 5808 block5808n194 block6002n194 block5808n194eq block6002n194eq
def block5421n775 := block5421n387 + (block5808n388 <<< 9404100)
theorem block5421n775eq : catRows 24300 (row 12 45 45 P) 775 5421 = block5421n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 5421 block5421n387 block5808n388 block5421n387eq block5808n388eq
def block4647n1549 := block4647n774 + (block5421n775 <<< 18808200)
theorem block4647n1549eq : catRows 24300 (row 12 45 45 P) 1549 4647 = block4647n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 4647 block4647n774 block5421n775 block4647n774eq block5421n775eq
def block3098n3098 := block3098n1549 + (block4647n1549 <<< 37640700)
theorem block3098n3098eq : catRows 24300 (row 12 45 45 P) 3098 3098 = block3098n3098 :=
  PivotSteps.join 24300 (row 12 45 45 P) 1549 1549 3098 block3098n1549 block4647n1549 block3098n1549eq block4647n1549eq
def block0n6196 := block0n3098 + (block3098n3098 <<< 75281400)
theorem block0n6196eq : catRows 24300 (row 12 45 45 P) 6196 0 = block0n6196 :=
  PivotSteps.join 24300 (row 12 45 45 P) 3098 3098 0 block0n3098 block3098n3098 block0n3098eq block3098n3098eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6196n96 := eval% (catRows 24300 (row 12 45 45 P) 96 6196)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6196n96eq : catRows 24300 (row 12 45 45 P) 96 6196 = block6196n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6292n97 := eval% (catRows 24300 (row 12 45 45 P) 97 6292)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6292n97eq : catRows 24300 (row 12 45 45 P) 97 6292 = block6292n97 := by decide +kernel
def block6196n193 := block6196n96 + (block6292n97 <<< 2332800)
theorem block6196n193eq : catRows 24300 (row 12 45 45 P) 193 6196 = block6196n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 6196 block6196n96 block6292n97 block6196n96eq block6292n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6389n97 := eval% (catRows 24300 (row 12 45 45 P) 97 6389)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6389n97eq : catRows 24300 (row 12 45 45 P) 97 6389 = block6389n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6486n97 := eval% (catRows 24300 (row 12 45 45 P) 97 6486)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6486n97eq : catRows 24300 (row 12 45 45 P) 97 6486 = block6486n97 := by decide +kernel
def block6389n194 := block6389n97 + (block6486n97 <<< 2357100)
theorem block6389n194eq : catRows 24300 (row 12 45 45 P) 194 6389 = block6389n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 6389 block6389n97 block6486n97 block6389n97eq block6486n97eq
def block6196n387 := block6196n193 + (block6389n194 <<< 4689900)
theorem block6196n387eq : catRows 24300 (row 12 45 45 P) 387 6196 = block6196n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 6196 block6196n193 block6389n194 block6196n193eq block6389n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6583n96 := eval% (catRows 24300 (row 12 45 45 P) 96 6583)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6583n96eq : catRows 24300 (row 12 45 45 P) 96 6583 = block6583n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6679n97 := eval% (catRows 24300 (row 12 45 45 P) 97 6679)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6679n97eq : catRows 24300 (row 12 45 45 P) 97 6679 = block6679n97 := by decide +kernel
def block6583n193 := block6583n96 + (block6679n97 <<< 2332800)
theorem block6583n193eq : catRows 24300 (row 12 45 45 P) 193 6583 = block6583n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 6583 block6583n96 block6679n97 block6583n96eq block6679n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6776n97 := eval% (catRows 24300 (row 12 45 45 P) 97 6776)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6776n97eq : catRows 24300 (row 12 45 45 P) 97 6776 = block6776n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6873n97 := eval% (catRows 24300 (row 12 45 45 P) 97 6873)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6873n97eq : catRows 24300 (row 12 45 45 P) 97 6873 = block6873n97 := by decide +kernel
def block6776n194 := block6776n97 + (block6873n97 <<< 2357100)
theorem block6776n194eq : catRows 24300 (row 12 45 45 P) 194 6776 = block6776n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 6776 block6776n97 block6873n97 block6776n97eq block6873n97eq
def block6583n387 := block6583n193 + (block6776n194 <<< 4689900)
theorem block6583n387eq : catRows 24300 (row 12 45 45 P) 387 6583 = block6583n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 6583 block6583n193 block6776n194 block6583n193eq block6776n194eq
def block6196n774 := block6196n387 + (block6583n387 <<< 9404100)
theorem block6196n774eq : catRows 24300 (row 12 45 45 P) 774 6196 = block6196n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 6196 block6196n387 block6583n387 block6196n387eq block6583n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6970n96 := eval% (catRows 24300 (row 12 45 45 P) 96 6970)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6970n96eq : catRows 24300 (row 12 45 45 P) 96 6970 = block6970n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7066n97 := eval% (catRows 24300 (row 12 45 45 P) 97 7066)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7066n97eq : catRows 24300 (row 12 45 45 P) 97 7066 = block7066n97 := by decide +kernel
def block6970n193 := block6970n96 + (block7066n97 <<< 2332800)
theorem block6970n193eq : catRows 24300 (row 12 45 45 P) 193 6970 = block6970n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 6970 block6970n96 block7066n97 block6970n96eq block7066n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7163n97 := eval% (catRows 24300 (row 12 45 45 P) 97 7163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7163n97eq : catRows 24300 (row 12 45 45 P) 97 7163 = block7163n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7260n97 := eval% (catRows 24300 (row 12 45 45 P) 97 7260)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7260n97eq : catRows 24300 (row 12 45 45 P) 97 7260 = block7260n97 := by decide +kernel
def block7163n194 := block7163n97 + (block7260n97 <<< 2357100)
theorem block7163n194eq : catRows 24300 (row 12 45 45 P) 194 7163 = block7163n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 7163 block7163n97 block7260n97 block7163n97eq block7260n97eq
def block6970n387 := block6970n193 + (block7163n194 <<< 4689900)
theorem block6970n387eq : catRows 24300 (row 12 45 45 P) 387 6970 = block6970n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 6970 block6970n193 block7163n194 block6970n193eq block7163n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7357n97 := eval% (catRows 24300 (row 12 45 45 P) 97 7357)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7357n97eq : catRows 24300 (row 12 45 45 P) 97 7357 = block7357n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7454n97 := eval% (catRows 24300 (row 12 45 45 P) 97 7454)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7454n97eq : catRows 24300 (row 12 45 45 P) 97 7454 = block7454n97 := by decide +kernel
def block7357n194 := block7357n97 + (block7454n97 <<< 2357100)
theorem block7357n194eq : catRows 24300 (row 12 45 45 P) 194 7357 = block7357n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 7357 block7357n97 block7454n97 block7357n97eq block7454n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7551n97 := eval% (catRows 24300 (row 12 45 45 P) 97 7551)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7551n97eq : catRows 24300 (row 12 45 45 P) 97 7551 = block7551n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7648n97 := eval% (catRows 24300 (row 12 45 45 P) 97 7648)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7648n97eq : catRows 24300 (row 12 45 45 P) 97 7648 = block7648n97 := by decide +kernel
def block7551n194 := block7551n97 + (block7648n97 <<< 2357100)
theorem block7551n194eq : catRows 24300 (row 12 45 45 P) 194 7551 = block7551n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 7551 block7551n97 block7648n97 block7551n97eq block7648n97eq
def block7357n388 := block7357n194 + (block7551n194 <<< 4714200)
theorem block7357n388eq : catRows 24300 (row 12 45 45 P) 388 7357 = block7357n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 7357 block7357n194 block7551n194 block7357n194eq block7551n194eq
def block6970n775 := block6970n387 + (block7357n388 <<< 9404100)
theorem block6970n775eq : catRows 24300 (row 12 45 45 P) 775 6970 = block6970n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 6970 block6970n387 block7357n388 block6970n387eq block7357n388eq
def block6196n1549 := block6196n774 + (block6970n775 <<< 18808200)
theorem block6196n1549eq : catRows 24300 (row 12 45 45 P) 1549 6196 = block6196n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 6196 block6196n774 block6970n775 block6196n774eq block6970n775eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7745n96 := eval% (catRows 24300 (row 12 45 45 P) 96 7745)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7745n96eq : catRows 24300 (row 12 45 45 P) 96 7745 = block7745n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7841n97 := eval% (catRows 24300 (row 12 45 45 P) 97 7841)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7841n97eq : catRows 24300 (row 12 45 45 P) 97 7841 = block7841n97 := by decide +kernel
def block7745n193 := block7745n96 + (block7841n97 <<< 2332800)
theorem block7745n193eq : catRows 24300 (row 12 45 45 P) 193 7745 = block7745n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 7745 block7745n96 block7841n97 block7745n96eq block7841n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7938n97 := eval% (catRows 24300 (row 12 45 45 P) 97 7938)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7938n97eq : catRows 24300 (row 12 45 45 P) 97 7938 = block7938n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8035n97 := eval% (catRows 24300 (row 12 45 45 P) 97 8035)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8035n97eq : catRows 24300 (row 12 45 45 P) 97 8035 = block8035n97 := by decide +kernel
def block7938n194 := block7938n97 + (block8035n97 <<< 2357100)
theorem block7938n194eq : catRows 24300 (row 12 45 45 P) 194 7938 = block7938n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 7938 block7938n97 block8035n97 block7938n97eq block8035n97eq
def block7745n387 := block7745n193 + (block7938n194 <<< 4689900)
theorem block7745n387eq : catRows 24300 (row 12 45 45 P) 387 7745 = block7745n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 7745 block7745n193 block7938n194 block7745n193eq block7938n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8132n96 := eval% (catRows 24300 (row 12 45 45 P) 96 8132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8132n96eq : catRows 24300 (row 12 45 45 P) 96 8132 = block8132n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8228n97 := eval% (catRows 24300 (row 12 45 45 P) 97 8228)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8228n97eq : catRows 24300 (row 12 45 45 P) 97 8228 = block8228n97 := by decide +kernel
def block8132n193 := block8132n96 + (block8228n97 <<< 2332800)
theorem block8132n193eq : catRows 24300 (row 12 45 45 P) 193 8132 = block8132n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 8132 block8132n96 block8228n97 block8132n96eq block8228n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8325n97 := eval% (catRows 24300 (row 12 45 45 P) 97 8325)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8325n97eq : catRows 24300 (row 12 45 45 P) 97 8325 = block8325n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8422n97 := eval% (catRows 24300 (row 12 45 45 P) 97 8422)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8422n97eq : catRows 24300 (row 12 45 45 P) 97 8422 = block8422n97 := by decide +kernel
def block8325n194 := block8325n97 + (block8422n97 <<< 2357100)
theorem block8325n194eq : catRows 24300 (row 12 45 45 P) 194 8325 = block8325n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 8325 block8325n97 block8422n97 block8325n97eq block8422n97eq
def block8132n387 := block8132n193 + (block8325n194 <<< 4689900)
theorem block8132n387eq : catRows 24300 (row 12 45 45 P) 387 8132 = block8132n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 8132 block8132n193 block8325n194 block8132n193eq block8325n194eq
def block7745n774 := block7745n387 + (block8132n387 <<< 9404100)
theorem block7745n774eq : catRows 24300 (row 12 45 45 P) 774 7745 = block7745n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 7745 block7745n387 block8132n387 block7745n387eq block8132n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8519n96 := eval% (catRows 24300 (row 12 45 45 P) 96 8519)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8519n96eq : catRows 24300 (row 12 45 45 P) 96 8519 = block8519n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8615n97 := eval% (catRows 24300 (row 12 45 45 P) 97 8615)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8615n97eq : catRows 24300 (row 12 45 45 P) 97 8615 = block8615n97 := by decide +kernel
def block8519n193 := block8519n96 + (block8615n97 <<< 2332800)
theorem block8519n193eq : catRows 24300 (row 12 45 45 P) 193 8519 = block8519n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 8519 block8519n96 block8615n97 block8519n96eq block8615n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8712n97 := eval% (catRows 24300 (row 12 45 45 P) 97 8712)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8712n97eq : catRows 24300 (row 12 45 45 P) 97 8712 = block8712n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8809n97 := eval% (catRows 24300 (row 12 45 45 P) 97 8809)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8809n97eq : catRows 24300 (row 12 45 45 P) 97 8809 = block8809n97 := by decide +kernel
def block8712n194 := block8712n97 + (block8809n97 <<< 2357100)
theorem block8712n194eq : catRows 24300 (row 12 45 45 P) 194 8712 = block8712n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 8712 block8712n97 block8809n97 block8712n97eq block8809n97eq
def block8519n387 := block8519n193 + (block8712n194 <<< 4689900)
theorem block8519n387eq : catRows 24300 (row 12 45 45 P) 387 8519 = block8519n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 8519 block8519n193 block8712n194 block8519n193eq block8712n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8906n97 := eval% (catRows 24300 (row 12 45 45 P) 97 8906)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8906n97eq : catRows 24300 (row 12 45 45 P) 97 8906 = block8906n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9003n97 := eval% (catRows 24300 (row 12 45 45 P) 97 9003)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9003n97eq : catRows 24300 (row 12 45 45 P) 97 9003 = block9003n97 := by decide +kernel
def block8906n194 := block8906n97 + (block9003n97 <<< 2357100)
theorem block8906n194eq : catRows 24300 (row 12 45 45 P) 194 8906 = block8906n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 8906 block8906n97 block9003n97 block8906n97eq block9003n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9100n97 := eval% (catRows 24300 (row 12 45 45 P) 97 9100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9100n97eq : catRows 24300 (row 12 45 45 P) 97 9100 = block9100n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9197n97 := eval% (catRows 24300 (row 12 45 45 P) 97 9197)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9197n97eq : catRows 24300 (row 12 45 45 P) 97 9197 = block9197n97 := by decide +kernel
def block9100n194 := block9100n97 + (block9197n97 <<< 2357100)
theorem block9100n194eq : catRows 24300 (row 12 45 45 P) 194 9100 = block9100n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 9100 block9100n97 block9197n97 block9100n97eq block9197n97eq
def block8906n388 := block8906n194 + (block9100n194 <<< 4714200)
theorem block8906n388eq : catRows 24300 (row 12 45 45 P) 388 8906 = block8906n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 8906 block8906n194 block9100n194 block8906n194eq block9100n194eq
def block8519n775 := block8519n387 + (block8906n388 <<< 9404100)
theorem block8519n775eq : catRows 24300 (row 12 45 45 P) 775 8519 = block8519n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 8519 block8519n387 block8906n388 block8519n387eq block8906n388eq
def block7745n1549 := block7745n774 + (block8519n775 <<< 18808200)
theorem block7745n1549eq : catRows 24300 (row 12 45 45 P) 1549 7745 = block7745n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 7745 block7745n774 block8519n775 block7745n774eq block8519n775eq
def block6196n3098 := block6196n1549 + (block7745n1549 <<< 37640700)
theorem block6196n3098eq : catRows 24300 (row 12 45 45 P) 3098 6196 = block6196n3098 :=
  PivotSteps.join 24300 (row 12 45 45 P) 1549 1549 6196 block6196n1549 block7745n1549 block6196n1549eq block7745n1549eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9294n96 := eval% (catRows 24300 (row 12 45 45 P) 96 9294)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9294n96eq : catRows 24300 (row 12 45 45 P) 96 9294 = block9294n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9390n97 := eval% (catRows 24300 (row 12 45 45 P) 97 9390)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9390n97eq : catRows 24300 (row 12 45 45 P) 97 9390 = block9390n97 := by decide +kernel
def block9294n193 := block9294n96 + (block9390n97 <<< 2332800)
theorem block9294n193eq : catRows 24300 (row 12 45 45 P) 193 9294 = block9294n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 9294 block9294n96 block9390n97 block9294n96eq block9390n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9487n97 := eval% (catRows 24300 (row 12 45 45 P) 97 9487)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9487n97eq : catRows 24300 (row 12 45 45 P) 97 9487 = block9487n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9584n97 := eval% (catRows 24300 (row 12 45 45 P) 97 9584)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9584n97eq : catRows 24300 (row 12 45 45 P) 97 9584 = block9584n97 := by decide +kernel
def block9487n194 := block9487n97 + (block9584n97 <<< 2357100)
theorem block9487n194eq : catRows 24300 (row 12 45 45 P) 194 9487 = block9487n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 9487 block9487n97 block9584n97 block9487n97eq block9584n97eq
def block9294n387 := block9294n193 + (block9487n194 <<< 4689900)
theorem block9294n387eq : catRows 24300 (row 12 45 45 P) 387 9294 = block9294n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 9294 block9294n193 block9487n194 block9294n193eq block9487n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9681n96 := eval% (catRows 24300 (row 12 45 45 P) 96 9681)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9681n96eq : catRows 24300 (row 12 45 45 P) 96 9681 = block9681n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9777n97 := eval% (catRows 24300 (row 12 45 45 P) 97 9777)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9777n97eq : catRows 24300 (row 12 45 45 P) 97 9777 = block9777n97 := by decide +kernel
def block9681n193 := block9681n96 + (block9777n97 <<< 2332800)
theorem block9681n193eq : catRows 24300 (row 12 45 45 P) 193 9681 = block9681n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 9681 block9681n96 block9777n97 block9681n96eq block9777n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9874n97 := eval% (catRows 24300 (row 12 45 45 P) 97 9874)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9874n97eq : catRows 24300 (row 12 45 45 P) 97 9874 = block9874n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9971n97 := eval% (catRows 24300 (row 12 45 45 P) 97 9971)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9971n97eq : catRows 24300 (row 12 45 45 P) 97 9971 = block9971n97 := by decide +kernel
def block9874n194 := block9874n97 + (block9971n97 <<< 2357100)
theorem block9874n194eq : catRows 24300 (row 12 45 45 P) 194 9874 = block9874n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 9874 block9874n97 block9971n97 block9874n97eq block9971n97eq
def block9681n387 := block9681n193 + (block9874n194 <<< 4689900)
theorem block9681n387eq : catRows 24300 (row 12 45 45 P) 387 9681 = block9681n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 9681 block9681n193 block9874n194 block9681n193eq block9874n194eq
def block9294n774 := block9294n387 + (block9681n387 <<< 9404100)
theorem block9294n774eq : catRows 24300 (row 12 45 45 P) 774 9294 = block9294n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 9294 block9294n387 block9681n387 block9294n387eq block9681n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10068n96 := eval% (catRows 24300 (row 12 45 45 P) 96 10068)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10068n96eq : catRows 24300 (row 12 45 45 P) 96 10068 = block10068n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10164n97 := eval% (catRows 24300 (row 12 45 45 P) 97 10164)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10164n97eq : catRows 24300 (row 12 45 45 P) 97 10164 = block10164n97 := by decide +kernel
def block10068n193 := block10068n96 + (block10164n97 <<< 2332800)
theorem block10068n193eq : catRows 24300 (row 12 45 45 P) 193 10068 = block10068n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 10068 block10068n96 block10164n97 block10068n96eq block10164n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10261n97 := eval% (catRows 24300 (row 12 45 45 P) 97 10261)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10261n97eq : catRows 24300 (row 12 45 45 P) 97 10261 = block10261n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10358n97 := eval% (catRows 24300 (row 12 45 45 P) 97 10358)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10358n97eq : catRows 24300 (row 12 45 45 P) 97 10358 = block10358n97 := by decide +kernel
def block10261n194 := block10261n97 + (block10358n97 <<< 2357100)
theorem block10261n194eq : catRows 24300 (row 12 45 45 P) 194 10261 = block10261n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 10261 block10261n97 block10358n97 block10261n97eq block10358n97eq
def block10068n387 := block10068n193 + (block10261n194 <<< 4689900)
theorem block10068n387eq : catRows 24300 (row 12 45 45 P) 387 10068 = block10068n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 10068 block10068n193 block10261n194 block10068n193eq block10261n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10455n97 := eval% (catRows 24300 (row 12 45 45 P) 97 10455)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10455n97eq : catRows 24300 (row 12 45 45 P) 97 10455 = block10455n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10552n97 := eval% (catRows 24300 (row 12 45 45 P) 97 10552)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10552n97eq : catRows 24300 (row 12 45 45 P) 97 10552 = block10552n97 := by decide +kernel
def block10455n194 := block10455n97 + (block10552n97 <<< 2357100)
theorem block10455n194eq : catRows 24300 (row 12 45 45 P) 194 10455 = block10455n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 10455 block10455n97 block10552n97 block10455n97eq block10552n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10649n97 := eval% (catRows 24300 (row 12 45 45 P) 97 10649)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10649n97eq : catRows 24300 (row 12 45 45 P) 97 10649 = block10649n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10746n97 := eval% (catRows 24300 (row 12 45 45 P) 97 10746)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10746n97eq : catRows 24300 (row 12 45 45 P) 97 10746 = block10746n97 := by decide +kernel
def block10649n194 := block10649n97 + (block10746n97 <<< 2357100)
theorem block10649n194eq : catRows 24300 (row 12 45 45 P) 194 10649 = block10649n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 10649 block10649n97 block10746n97 block10649n97eq block10746n97eq
def block10455n388 := block10455n194 + (block10649n194 <<< 4714200)
theorem block10455n388eq : catRows 24300 (row 12 45 45 P) 388 10455 = block10455n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 10455 block10455n194 block10649n194 block10455n194eq block10649n194eq
def block10068n775 := block10068n387 + (block10455n388 <<< 9404100)
theorem block10068n775eq : catRows 24300 (row 12 45 45 P) 775 10068 = block10068n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 10068 block10068n387 block10455n388 block10068n387eq block10455n388eq
def block9294n1549 := block9294n774 + (block10068n775 <<< 18808200)
theorem block9294n1549eq : catRows 24300 (row 12 45 45 P) 1549 9294 = block9294n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 9294 block9294n774 block10068n775 block9294n774eq block10068n775eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10843n96 := eval% (catRows 24300 (row 12 45 45 P) 96 10843)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10843n96eq : catRows 24300 (row 12 45 45 P) 96 10843 = block10843n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10939n97 := eval% (catRows 24300 (row 12 45 45 P) 97 10939)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10939n97eq : catRows 24300 (row 12 45 45 P) 97 10939 = block10939n97 := by decide +kernel
def block10843n193 := block10843n96 + (block10939n97 <<< 2332800)
theorem block10843n193eq : catRows 24300 (row 12 45 45 P) 193 10843 = block10843n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 10843 block10843n96 block10939n97 block10843n96eq block10939n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11036n97 := eval% (catRows 24300 (row 12 45 45 P) 97 11036)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11036n97eq : catRows 24300 (row 12 45 45 P) 97 11036 = block11036n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11133n97 := eval% (catRows 24300 (row 12 45 45 P) 97 11133)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11133n97eq : catRows 24300 (row 12 45 45 P) 97 11133 = block11133n97 := by decide +kernel
def block11036n194 := block11036n97 + (block11133n97 <<< 2357100)
theorem block11036n194eq : catRows 24300 (row 12 45 45 P) 194 11036 = block11036n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 11036 block11036n97 block11133n97 block11036n97eq block11133n97eq
def block10843n387 := block10843n193 + (block11036n194 <<< 4689900)
theorem block10843n387eq : catRows 24300 (row 12 45 45 P) 387 10843 = block10843n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 10843 block10843n193 block11036n194 block10843n193eq block11036n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11230n97 := eval% (catRows 24300 (row 12 45 45 P) 97 11230)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11230n97eq : catRows 24300 (row 12 45 45 P) 97 11230 = block11230n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11327n97 := eval% (catRows 24300 (row 12 45 45 P) 97 11327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11327n97eq : catRows 24300 (row 12 45 45 P) 97 11327 = block11327n97 := by decide +kernel
def block11230n194 := block11230n97 + (block11327n97 <<< 2357100)
theorem block11230n194eq : catRows 24300 (row 12 45 45 P) 194 11230 = block11230n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 11230 block11230n97 block11327n97 block11230n97eq block11327n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11424n97 := eval% (catRows 24300 (row 12 45 45 P) 97 11424)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11424n97eq : catRows 24300 (row 12 45 45 P) 97 11424 = block11424n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11521n97 := eval% (catRows 24300 (row 12 45 45 P) 97 11521)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11521n97eq : catRows 24300 (row 12 45 45 P) 97 11521 = block11521n97 := by decide +kernel
def block11424n194 := block11424n97 + (block11521n97 <<< 2357100)
theorem block11424n194eq : catRows 24300 (row 12 45 45 P) 194 11424 = block11424n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 11424 block11424n97 block11521n97 block11424n97eq block11521n97eq
def block11230n388 := block11230n194 + (block11424n194 <<< 4714200)
theorem block11230n388eq : catRows 24300 (row 12 45 45 P) 388 11230 = block11230n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 11230 block11230n194 block11424n194 block11230n194eq block11424n194eq
def block10843n775 := block10843n387 + (block11230n388 <<< 9404100)
theorem block10843n775eq : catRows 24300 (row 12 45 45 P) 775 10843 = block10843n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 10843 block10843n387 block11230n388 block10843n387eq block11230n388eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11618n96 := eval% (catRows 24300 (row 12 45 45 P) 96 11618)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11618n96eq : catRows 24300 (row 12 45 45 P) 96 11618 = block11618n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11714n97 := eval% (catRows 24300 (row 12 45 45 P) 97 11714)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11714n97eq : catRows 24300 (row 12 45 45 P) 97 11714 = block11714n97 := by decide +kernel
def block11618n193 := block11618n96 + (block11714n97 <<< 2332800)
theorem block11618n193eq : catRows 24300 (row 12 45 45 P) 193 11618 = block11618n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 11618 block11618n96 block11714n97 block11618n96eq block11714n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11811n97 := eval% (catRows 24300 (row 12 45 45 P) 97 11811)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11811n97eq : catRows 24300 (row 12 45 45 P) 97 11811 = block11811n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11908n97 := eval% (catRows 24300 (row 12 45 45 P) 97 11908)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11908n97eq : catRows 24300 (row 12 45 45 P) 97 11908 = block11908n97 := by decide +kernel
def block11811n194 := block11811n97 + (block11908n97 <<< 2357100)
theorem block11811n194eq : catRows 24300 (row 12 45 45 P) 194 11811 = block11811n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 11811 block11811n97 block11908n97 block11811n97eq block11908n97eq
def block11618n387 := block11618n193 + (block11811n194 <<< 4689900)
theorem block11618n387eq : catRows 24300 (row 12 45 45 P) 387 11618 = block11618n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 11618 block11618n193 block11811n194 block11618n193eq block11811n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12005n97 := eval% (catRows 24300 (row 12 45 45 P) 97 12005)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12005n97eq : catRows 24300 (row 12 45 45 P) 97 12005 = block12005n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12102n97 := eval% (catRows 24300 (row 12 45 45 P) 97 12102)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12102n97eq : catRows 24300 (row 12 45 45 P) 97 12102 = block12102n97 := by decide +kernel
def block12005n194 := block12005n97 + (block12102n97 <<< 2357100)
theorem block12005n194eq : catRows 24300 (row 12 45 45 P) 194 12005 = block12005n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 12005 block12005n97 block12102n97 block12005n97eq block12102n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12199n97 := eval% (catRows 24300 (row 12 45 45 P) 97 12199)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12199n97eq : catRows 24300 (row 12 45 45 P) 97 12199 = block12199n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12296n97 := eval% (catRows 24300 (row 12 45 45 P) 97 12296)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12296n97eq : catRows 24300 (row 12 45 45 P) 97 12296 = block12296n97 := by decide +kernel
def block12199n194 := block12199n97 + (block12296n97 <<< 2357100)
theorem block12199n194eq : catRows 24300 (row 12 45 45 P) 194 12199 = block12199n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 12199 block12199n97 block12296n97 block12199n97eq block12296n97eq
def block12005n388 := block12005n194 + (block12199n194 <<< 4714200)
theorem block12005n388eq : catRows 24300 (row 12 45 45 P) 388 12005 = block12005n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 12005 block12005n194 block12199n194 block12005n194eq block12199n194eq
def block11618n775 := block11618n387 + (block12005n388 <<< 9404100)
theorem block11618n775eq : catRows 24300 (row 12 45 45 P) 775 11618 = block11618n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 11618 block11618n387 block12005n388 block11618n387eq block12005n388eq
def block10843n1550 := block10843n775 + (block11618n775 <<< 18832500)
theorem block10843n1550eq : catRows 24300 (row 12 45 45 P) 1550 10843 = block10843n1550 :=
  PivotSteps.join 24300 (row 12 45 45 P) 775 775 10843 block10843n775 block11618n775 block10843n775eq block11618n775eq
def block9294n3099 := block9294n1549 + (block10843n1550 <<< 37640700)
theorem block9294n3099eq : catRows 24300 (row 12 45 45 P) 3099 9294 = block9294n3099 :=
  PivotSteps.join 24300 (row 12 45 45 P) 1549 1550 9294 block9294n1549 block10843n1550 block9294n1549eq block10843n1550eq
def block6196n6197 := block6196n3098 + (block9294n3099 <<< 75281400)
theorem block6196n6197eq : catRows 24300 (row 12 45 45 P) 6197 6196 = block6196n6197 :=
  PivotSteps.join 24300 (row 12 45 45 P) 3098 3099 6196 block6196n3098 block9294n3099 block6196n3098eq block9294n3099eq
def block0n12393 := block0n6196 + (block6196n6197 <<< 150562800)
theorem block0n12393eq : catRows 24300 (row 12 45 45 P) 12393 0 = block0n12393 :=
  PivotSteps.join 24300 (row 12 45 45 P) 6196 6197 0 block0n6196 block6196n6197 block0n6196eq block6196n6197eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12393n96 := eval% (catRows 24300 (row 12 45 45 P) 96 12393)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12393n96eq : catRows 24300 (row 12 45 45 P) 96 12393 = block12393n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12489n97 := eval% (catRows 24300 (row 12 45 45 P) 97 12489)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12489n97eq : catRows 24300 (row 12 45 45 P) 97 12489 = block12489n97 := by decide +kernel
def block12393n193 := block12393n96 + (block12489n97 <<< 2332800)
theorem block12393n193eq : catRows 24300 (row 12 45 45 P) 193 12393 = block12393n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 12393 block12393n96 block12489n97 block12393n96eq block12489n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12586n97 := eval% (catRows 24300 (row 12 45 45 P) 97 12586)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12586n97eq : catRows 24300 (row 12 45 45 P) 97 12586 = block12586n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12683n97 := eval% (catRows 24300 (row 12 45 45 P) 97 12683)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12683n97eq : catRows 24300 (row 12 45 45 P) 97 12683 = block12683n97 := by decide +kernel
def block12586n194 := block12586n97 + (block12683n97 <<< 2357100)
theorem block12586n194eq : catRows 24300 (row 12 45 45 P) 194 12586 = block12586n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 12586 block12586n97 block12683n97 block12586n97eq block12683n97eq
def block12393n387 := block12393n193 + (block12586n194 <<< 4689900)
theorem block12393n387eq : catRows 24300 (row 12 45 45 P) 387 12393 = block12393n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 12393 block12393n193 block12586n194 block12393n193eq block12586n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12780n96 := eval% (catRows 24300 (row 12 45 45 P) 96 12780)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12780n96eq : catRows 24300 (row 12 45 45 P) 96 12780 = block12780n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12876n97 := eval% (catRows 24300 (row 12 45 45 P) 97 12876)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12876n97eq : catRows 24300 (row 12 45 45 P) 97 12876 = block12876n97 := by decide +kernel
def block12780n193 := block12780n96 + (block12876n97 <<< 2332800)
theorem block12780n193eq : catRows 24300 (row 12 45 45 P) 193 12780 = block12780n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 12780 block12780n96 block12876n97 block12780n96eq block12876n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12973n97 := eval% (catRows 24300 (row 12 45 45 P) 97 12973)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12973n97eq : catRows 24300 (row 12 45 45 P) 97 12973 = block12973n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13070n97 := eval% (catRows 24300 (row 12 45 45 P) 97 13070)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13070n97eq : catRows 24300 (row 12 45 45 P) 97 13070 = block13070n97 := by decide +kernel
def block12973n194 := block12973n97 + (block13070n97 <<< 2357100)
theorem block12973n194eq : catRows 24300 (row 12 45 45 P) 194 12973 = block12973n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 12973 block12973n97 block13070n97 block12973n97eq block13070n97eq
def block12780n387 := block12780n193 + (block12973n194 <<< 4689900)
theorem block12780n387eq : catRows 24300 (row 12 45 45 P) 387 12780 = block12780n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 12780 block12780n193 block12973n194 block12780n193eq block12973n194eq
def block12393n774 := block12393n387 + (block12780n387 <<< 9404100)
theorem block12393n774eq : catRows 24300 (row 12 45 45 P) 774 12393 = block12393n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 12393 block12393n387 block12780n387 block12393n387eq block12780n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13167n96 := eval% (catRows 24300 (row 12 45 45 P) 96 13167)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13167n96eq : catRows 24300 (row 12 45 45 P) 96 13167 = block13167n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13263n97 := eval% (catRows 24300 (row 12 45 45 P) 97 13263)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13263n97eq : catRows 24300 (row 12 45 45 P) 97 13263 = block13263n97 := by decide +kernel
def block13167n193 := block13167n96 + (block13263n97 <<< 2332800)
theorem block13167n193eq : catRows 24300 (row 12 45 45 P) 193 13167 = block13167n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 13167 block13167n96 block13263n97 block13167n96eq block13263n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13360n97 := eval% (catRows 24300 (row 12 45 45 P) 97 13360)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13360n97eq : catRows 24300 (row 12 45 45 P) 97 13360 = block13360n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13457n97 := eval% (catRows 24300 (row 12 45 45 P) 97 13457)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13457n97eq : catRows 24300 (row 12 45 45 P) 97 13457 = block13457n97 := by decide +kernel
def block13360n194 := block13360n97 + (block13457n97 <<< 2357100)
theorem block13360n194eq : catRows 24300 (row 12 45 45 P) 194 13360 = block13360n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 13360 block13360n97 block13457n97 block13360n97eq block13457n97eq
def block13167n387 := block13167n193 + (block13360n194 <<< 4689900)
theorem block13167n387eq : catRows 24300 (row 12 45 45 P) 387 13167 = block13167n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 13167 block13167n193 block13360n194 block13167n193eq block13360n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13554n97 := eval% (catRows 24300 (row 12 45 45 P) 97 13554)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13554n97eq : catRows 24300 (row 12 45 45 P) 97 13554 = block13554n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13651n97 := eval% (catRows 24300 (row 12 45 45 P) 97 13651)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13651n97eq : catRows 24300 (row 12 45 45 P) 97 13651 = block13651n97 := by decide +kernel
def block13554n194 := block13554n97 + (block13651n97 <<< 2357100)
theorem block13554n194eq : catRows 24300 (row 12 45 45 P) 194 13554 = block13554n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 13554 block13554n97 block13651n97 block13554n97eq block13651n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13748n97 := eval% (catRows 24300 (row 12 45 45 P) 97 13748)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13748n97eq : catRows 24300 (row 12 45 45 P) 97 13748 = block13748n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13845n97 := eval% (catRows 24300 (row 12 45 45 P) 97 13845)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13845n97eq : catRows 24300 (row 12 45 45 P) 97 13845 = block13845n97 := by decide +kernel
def block13748n194 := block13748n97 + (block13845n97 <<< 2357100)
theorem block13748n194eq : catRows 24300 (row 12 45 45 P) 194 13748 = block13748n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 13748 block13748n97 block13845n97 block13748n97eq block13845n97eq
def block13554n388 := block13554n194 + (block13748n194 <<< 4714200)
theorem block13554n388eq : catRows 24300 (row 12 45 45 P) 388 13554 = block13554n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 13554 block13554n194 block13748n194 block13554n194eq block13748n194eq
def block13167n775 := block13167n387 + (block13554n388 <<< 9404100)
theorem block13167n775eq : catRows 24300 (row 12 45 45 P) 775 13167 = block13167n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 13167 block13167n387 block13554n388 block13167n387eq block13554n388eq
def block12393n1549 := block12393n774 + (block13167n775 <<< 18808200)
theorem block12393n1549eq : catRows 24300 (row 12 45 45 P) 1549 12393 = block12393n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 12393 block12393n774 block13167n775 block12393n774eq block13167n775eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13942n96 := eval% (catRows 24300 (row 12 45 45 P) 96 13942)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13942n96eq : catRows 24300 (row 12 45 45 P) 96 13942 = block13942n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14038n97 := eval% (catRows 24300 (row 12 45 45 P) 97 14038)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14038n97eq : catRows 24300 (row 12 45 45 P) 97 14038 = block14038n97 := by decide +kernel
def block13942n193 := block13942n96 + (block14038n97 <<< 2332800)
theorem block13942n193eq : catRows 24300 (row 12 45 45 P) 193 13942 = block13942n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 13942 block13942n96 block14038n97 block13942n96eq block14038n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14135n97 := eval% (catRows 24300 (row 12 45 45 P) 97 14135)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14135n97eq : catRows 24300 (row 12 45 45 P) 97 14135 = block14135n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14232n97 := eval% (catRows 24300 (row 12 45 45 P) 97 14232)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14232n97eq : catRows 24300 (row 12 45 45 P) 97 14232 = block14232n97 := by decide +kernel
def block14135n194 := block14135n97 + (block14232n97 <<< 2357100)
theorem block14135n194eq : catRows 24300 (row 12 45 45 P) 194 14135 = block14135n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 14135 block14135n97 block14232n97 block14135n97eq block14232n97eq
def block13942n387 := block13942n193 + (block14135n194 <<< 4689900)
theorem block13942n387eq : catRows 24300 (row 12 45 45 P) 387 13942 = block13942n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 13942 block13942n193 block14135n194 block13942n193eq block14135n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14329n96 := eval% (catRows 24300 (row 12 45 45 P) 96 14329)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14329n96eq : catRows 24300 (row 12 45 45 P) 96 14329 = block14329n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14425n97 := eval% (catRows 24300 (row 12 45 45 P) 97 14425)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14425n97eq : catRows 24300 (row 12 45 45 P) 97 14425 = block14425n97 := by decide +kernel
def block14329n193 := block14329n96 + (block14425n97 <<< 2332800)
theorem block14329n193eq : catRows 24300 (row 12 45 45 P) 193 14329 = block14329n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 14329 block14329n96 block14425n97 block14329n96eq block14425n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14522n97 := eval% (catRows 24300 (row 12 45 45 P) 97 14522)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14522n97eq : catRows 24300 (row 12 45 45 P) 97 14522 = block14522n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14619n97 := eval% (catRows 24300 (row 12 45 45 P) 97 14619)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14619n97eq : catRows 24300 (row 12 45 45 P) 97 14619 = block14619n97 := by decide +kernel
def block14522n194 := block14522n97 + (block14619n97 <<< 2357100)
theorem block14522n194eq : catRows 24300 (row 12 45 45 P) 194 14522 = block14522n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 14522 block14522n97 block14619n97 block14522n97eq block14619n97eq
def block14329n387 := block14329n193 + (block14522n194 <<< 4689900)
theorem block14329n387eq : catRows 24300 (row 12 45 45 P) 387 14329 = block14329n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 14329 block14329n193 block14522n194 block14329n193eq block14522n194eq
def block13942n774 := block13942n387 + (block14329n387 <<< 9404100)
theorem block13942n774eq : catRows 24300 (row 12 45 45 P) 774 13942 = block13942n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 13942 block13942n387 block14329n387 block13942n387eq block14329n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14716n96 := eval% (catRows 24300 (row 12 45 45 P) 96 14716)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14716n96eq : catRows 24300 (row 12 45 45 P) 96 14716 = block14716n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14812n97 := eval% (catRows 24300 (row 12 45 45 P) 97 14812)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14812n97eq : catRows 24300 (row 12 45 45 P) 97 14812 = block14812n97 := by decide +kernel
def block14716n193 := block14716n96 + (block14812n97 <<< 2332800)
theorem block14716n193eq : catRows 24300 (row 12 45 45 P) 193 14716 = block14716n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 14716 block14716n96 block14812n97 block14716n96eq block14812n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14909n97 := eval% (catRows 24300 (row 12 45 45 P) 97 14909)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14909n97eq : catRows 24300 (row 12 45 45 P) 97 14909 = block14909n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15006n97 := eval% (catRows 24300 (row 12 45 45 P) 97 15006)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15006n97eq : catRows 24300 (row 12 45 45 P) 97 15006 = block15006n97 := by decide +kernel
def block14909n194 := block14909n97 + (block15006n97 <<< 2357100)
theorem block14909n194eq : catRows 24300 (row 12 45 45 P) 194 14909 = block14909n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 14909 block14909n97 block15006n97 block14909n97eq block15006n97eq
def block14716n387 := block14716n193 + (block14909n194 <<< 4689900)
theorem block14716n387eq : catRows 24300 (row 12 45 45 P) 387 14716 = block14716n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 14716 block14716n193 block14909n194 block14716n193eq block14909n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15103n97 := eval% (catRows 24300 (row 12 45 45 P) 97 15103)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15103n97eq : catRows 24300 (row 12 45 45 P) 97 15103 = block15103n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15200n97 := eval% (catRows 24300 (row 12 45 45 P) 97 15200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15200n97eq : catRows 24300 (row 12 45 45 P) 97 15200 = block15200n97 := by decide +kernel
def block15103n194 := block15103n97 + (block15200n97 <<< 2357100)
theorem block15103n194eq : catRows 24300 (row 12 45 45 P) 194 15103 = block15103n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 15103 block15103n97 block15200n97 block15103n97eq block15200n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15297n97 := eval% (catRows 24300 (row 12 45 45 P) 97 15297)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15297n97eq : catRows 24300 (row 12 45 45 P) 97 15297 = block15297n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15394n97 := eval% (catRows 24300 (row 12 45 45 P) 97 15394)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15394n97eq : catRows 24300 (row 12 45 45 P) 97 15394 = block15394n97 := by decide +kernel
def block15297n194 := block15297n97 + (block15394n97 <<< 2357100)
theorem block15297n194eq : catRows 24300 (row 12 45 45 P) 194 15297 = block15297n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 15297 block15297n97 block15394n97 block15297n97eq block15394n97eq
def block15103n388 := block15103n194 + (block15297n194 <<< 4714200)
theorem block15103n388eq : catRows 24300 (row 12 45 45 P) 388 15103 = block15103n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 15103 block15103n194 block15297n194 block15103n194eq block15297n194eq
def block14716n775 := block14716n387 + (block15103n388 <<< 9404100)
theorem block14716n775eq : catRows 24300 (row 12 45 45 P) 775 14716 = block14716n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 14716 block14716n387 block15103n388 block14716n387eq block15103n388eq
def block13942n1549 := block13942n774 + (block14716n775 <<< 18808200)
theorem block13942n1549eq : catRows 24300 (row 12 45 45 P) 1549 13942 = block13942n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 13942 block13942n774 block14716n775 block13942n774eq block14716n775eq
def block12393n3098 := block12393n1549 + (block13942n1549 <<< 37640700)
theorem block12393n3098eq : catRows 24300 (row 12 45 45 P) 3098 12393 = block12393n3098 :=
  PivotSteps.join 24300 (row 12 45 45 P) 1549 1549 12393 block12393n1549 block13942n1549 block12393n1549eq block13942n1549eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15491n96 := eval% (catRows 24300 (row 12 45 45 P) 96 15491)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15491n96eq : catRows 24300 (row 12 45 45 P) 96 15491 = block15491n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15587n97 := eval% (catRows 24300 (row 12 45 45 P) 97 15587)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15587n97eq : catRows 24300 (row 12 45 45 P) 97 15587 = block15587n97 := by decide +kernel
def block15491n193 := block15491n96 + (block15587n97 <<< 2332800)
theorem block15491n193eq : catRows 24300 (row 12 45 45 P) 193 15491 = block15491n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 15491 block15491n96 block15587n97 block15491n96eq block15587n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15684n97 := eval% (catRows 24300 (row 12 45 45 P) 97 15684)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15684n97eq : catRows 24300 (row 12 45 45 P) 97 15684 = block15684n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15781n97 := eval% (catRows 24300 (row 12 45 45 P) 97 15781)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15781n97eq : catRows 24300 (row 12 45 45 P) 97 15781 = block15781n97 := by decide +kernel
def block15684n194 := block15684n97 + (block15781n97 <<< 2357100)
theorem block15684n194eq : catRows 24300 (row 12 45 45 P) 194 15684 = block15684n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 15684 block15684n97 block15781n97 block15684n97eq block15781n97eq
def block15491n387 := block15491n193 + (block15684n194 <<< 4689900)
theorem block15491n387eq : catRows 24300 (row 12 45 45 P) 387 15491 = block15491n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 15491 block15491n193 block15684n194 block15491n193eq block15684n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15878n96 := eval% (catRows 24300 (row 12 45 45 P) 96 15878)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15878n96eq : catRows 24300 (row 12 45 45 P) 96 15878 = block15878n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15974n97 := eval% (catRows 24300 (row 12 45 45 P) 97 15974)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15974n97eq : catRows 24300 (row 12 45 45 P) 97 15974 = block15974n97 := by decide +kernel
def block15878n193 := block15878n96 + (block15974n97 <<< 2332800)
theorem block15878n193eq : catRows 24300 (row 12 45 45 P) 193 15878 = block15878n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 15878 block15878n96 block15974n97 block15878n96eq block15974n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16071n97 := eval% (catRows 24300 (row 12 45 45 P) 97 16071)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16071n97eq : catRows 24300 (row 12 45 45 P) 97 16071 = block16071n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16168n97 := eval% (catRows 24300 (row 12 45 45 P) 97 16168)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16168n97eq : catRows 24300 (row 12 45 45 P) 97 16168 = block16168n97 := by decide +kernel
def block16071n194 := block16071n97 + (block16168n97 <<< 2357100)
theorem block16071n194eq : catRows 24300 (row 12 45 45 P) 194 16071 = block16071n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 16071 block16071n97 block16168n97 block16071n97eq block16168n97eq
def block15878n387 := block15878n193 + (block16071n194 <<< 4689900)
theorem block15878n387eq : catRows 24300 (row 12 45 45 P) 387 15878 = block15878n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 15878 block15878n193 block16071n194 block15878n193eq block16071n194eq
def block15491n774 := block15491n387 + (block15878n387 <<< 9404100)
theorem block15491n774eq : catRows 24300 (row 12 45 45 P) 774 15491 = block15491n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 15491 block15491n387 block15878n387 block15491n387eq block15878n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16265n96 := eval% (catRows 24300 (row 12 45 45 P) 96 16265)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16265n96eq : catRows 24300 (row 12 45 45 P) 96 16265 = block16265n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16361n97 := eval% (catRows 24300 (row 12 45 45 P) 97 16361)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16361n97eq : catRows 24300 (row 12 45 45 P) 97 16361 = block16361n97 := by decide +kernel
def block16265n193 := block16265n96 + (block16361n97 <<< 2332800)
theorem block16265n193eq : catRows 24300 (row 12 45 45 P) 193 16265 = block16265n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 16265 block16265n96 block16361n97 block16265n96eq block16361n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16458n97 := eval% (catRows 24300 (row 12 45 45 P) 97 16458)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16458n97eq : catRows 24300 (row 12 45 45 P) 97 16458 = block16458n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16555n97 := eval% (catRows 24300 (row 12 45 45 P) 97 16555)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16555n97eq : catRows 24300 (row 12 45 45 P) 97 16555 = block16555n97 := by decide +kernel
def block16458n194 := block16458n97 + (block16555n97 <<< 2357100)
theorem block16458n194eq : catRows 24300 (row 12 45 45 P) 194 16458 = block16458n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 16458 block16458n97 block16555n97 block16458n97eq block16555n97eq
def block16265n387 := block16265n193 + (block16458n194 <<< 4689900)
theorem block16265n387eq : catRows 24300 (row 12 45 45 P) 387 16265 = block16265n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 16265 block16265n193 block16458n194 block16265n193eq block16458n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16652n97 := eval% (catRows 24300 (row 12 45 45 P) 97 16652)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16652n97eq : catRows 24300 (row 12 45 45 P) 97 16652 = block16652n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16749n97 := eval% (catRows 24300 (row 12 45 45 P) 97 16749)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16749n97eq : catRows 24300 (row 12 45 45 P) 97 16749 = block16749n97 := by decide +kernel
def block16652n194 := block16652n97 + (block16749n97 <<< 2357100)
theorem block16652n194eq : catRows 24300 (row 12 45 45 P) 194 16652 = block16652n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 16652 block16652n97 block16749n97 block16652n97eq block16749n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16846n97 := eval% (catRows 24300 (row 12 45 45 P) 97 16846)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16846n97eq : catRows 24300 (row 12 45 45 P) 97 16846 = block16846n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16943n97 := eval% (catRows 24300 (row 12 45 45 P) 97 16943)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16943n97eq : catRows 24300 (row 12 45 45 P) 97 16943 = block16943n97 := by decide +kernel
def block16846n194 := block16846n97 + (block16943n97 <<< 2357100)
theorem block16846n194eq : catRows 24300 (row 12 45 45 P) 194 16846 = block16846n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 16846 block16846n97 block16943n97 block16846n97eq block16943n97eq
def block16652n388 := block16652n194 + (block16846n194 <<< 4714200)
theorem block16652n388eq : catRows 24300 (row 12 45 45 P) 388 16652 = block16652n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 16652 block16652n194 block16846n194 block16652n194eq block16846n194eq
def block16265n775 := block16265n387 + (block16652n388 <<< 9404100)
theorem block16265n775eq : catRows 24300 (row 12 45 45 P) 775 16265 = block16265n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 16265 block16265n387 block16652n388 block16265n387eq block16652n388eq
def block15491n1549 := block15491n774 + (block16265n775 <<< 18808200)
theorem block15491n1549eq : catRows 24300 (row 12 45 45 P) 1549 15491 = block15491n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 15491 block15491n774 block16265n775 block15491n774eq block16265n775eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17040n96 := eval% (catRows 24300 (row 12 45 45 P) 96 17040)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17040n96eq : catRows 24300 (row 12 45 45 P) 96 17040 = block17040n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17136n97 := eval% (catRows 24300 (row 12 45 45 P) 97 17136)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17136n97eq : catRows 24300 (row 12 45 45 P) 97 17136 = block17136n97 := by decide +kernel
def block17040n193 := block17040n96 + (block17136n97 <<< 2332800)
theorem block17040n193eq : catRows 24300 (row 12 45 45 P) 193 17040 = block17040n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 17040 block17040n96 block17136n97 block17040n96eq block17136n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17233n97 := eval% (catRows 24300 (row 12 45 45 P) 97 17233)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17233n97eq : catRows 24300 (row 12 45 45 P) 97 17233 = block17233n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17330n97 := eval% (catRows 24300 (row 12 45 45 P) 97 17330)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17330n97eq : catRows 24300 (row 12 45 45 P) 97 17330 = block17330n97 := by decide +kernel
def block17233n194 := block17233n97 + (block17330n97 <<< 2357100)
theorem block17233n194eq : catRows 24300 (row 12 45 45 P) 194 17233 = block17233n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 17233 block17233n97 block17330n97 block17233n97eq block17330n97eq
def block17040n387 := block17040n193 + (block17233n194 <<< 4689900)
theorem block17040n387eq : catRows 24300 (row 12 45 45 P) 387 17040 = block17040n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 17040 block17040n193 block17233n194 block17040n193eq block17233n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17427n96 := eval% (catRows 24300 (row 12 45 45 P) 96 17427)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17427n96eq : catRows 24300 (row 12 45 45 P) 96 17427 = block17427n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17523n97 := eval% (catRows 24300 (row 12 45 45 P) 97 17523)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17523n97eq : catRows 24300 (row 12 45 45 P) 97 17523 = block17523n97 := by decide +kernel
def block17427n193 := block17427n96 + (block17523n97 <<< 2332800)
theorem block17427n193eq : catRows 24300 (row 12 45 45 P) 193 17427 = block17427n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 17427 block17427n96 block17523n97 block17427n96eq block17523n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17620n97 := eval% (catRows 24300 (row 12 45 45 P) 97 17620)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17620n97eq : catRows 24300 (row 12 45 45 P) 97 17620 = block17620n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17717n97 := eval% (catRows 24300 (row 12 45 45 P) 97 17717)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17717n97eq : catRows 24300 (row 12 45 45 P) 97 17717 = block17717n97 := by decide +kernel
def block17620n194 := block17620n97 + (block17717n97 <<< 2357100)
theorem block17620n194eq : catRows 24300 (row 12 45 45 P) 194 17620 = block17620n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 17620 block17620n97 block17717n97 block17620n97eq block17717n97eq
def block17427n387 := block17427n193 + (block17620n194 <<< 4689900)
theorem block17427n387eq : catRows 24300 (row 12 45 45 P) 387 17427 = block17427n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 17427 block17427n193 block17620n194 block17427n193eq block17620n194eq
def block17040n774 := block17040n387 + (block17427n387 <<< 9404100)
theorem block17040n774eq : catRows 24300 (row 12 45 45 P) 774 17040 = block17040n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 17040 block17040n387 block17427n387 block17040n387eq block17427n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17814n96 := eval% (catRows 24300 (row 12 45 45 P) 96 17814)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17814n96eq : catRows 24300 (row 12 45 45 P) 96 17814 = block17814n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17910n97 := eval% (catRows 24300 (row 12 45 45 P) 97 17910)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17910n97eq : catRows 24300 (row 12 45 45 P) 97 17910 = block17910n97 := by decide +kernel
def block17814n193 := block17814n96 + (block17910n97 <<< 2332800)
theorem block17814n193eq : catRows 24300 (row 12 45 45 P) 193 17814 = block17814n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 17814 block17814n96 block17910n97 block17814n96eq block17910n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18007n97 := eval% (catRows 24300 (row 12 45 45 P) 97 18007)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18007n97eq : catRows 24300 (row 12 45 45 P) 97 18007 = block18007n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18104n97 := eval% (catRows 24300 (row 12 45 45 P) 97 18104)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18104n97eq : catRows 24300 (row 12 45 45 P) 97 18104 = block18104n97 := by decide +kernel
def block18007n194 := block18007n97 + (block18104n97 <<< 2357100)
theorem block18007n194eq : catRows 24300 (row 12 45 45 P) 194 18007 = block18007n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 18007 block18007n97 block18104n97 block18007n97eq block18104n97eq
def block17814n387 := block17814n193 + (block18007n194 <<< 4689900)
theorem block17814n387eq : catRows 24300 (row 12 45 45 P) 387 17814 = block17814n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 17814 block17814n193 block18007n194 block17814n193eq block18007n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18201n97 := eval% (catRows 24300 (row 12 45 45 P) 97 18201)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18201n97eq : catRows 24300 (row 12 45 45 P) 97 18201 = block18201n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18298n97 := eval% (catRows 24300 (row 12 45 45 P) 97 18298)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18298n97eq : catRows 24300 (row 12 45 45 P) 97 18298 = block18298n97 := by decide +kernel
def block18201n194 := block18201n97 + (block18298n97 <<< 2357100)
theorem block18201n194eq : catRows 24300 (row 12 45 45 P) 194 18201 = block18201n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 18201 block18201n97 block18298n97 block18201n97eq block18298n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18395n97 := eval% (catRows 24300 (row 12 45 45 P) 97 18395)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18395n97eq : catRows 24300 (row 12 45 45 P) 97 18395 = block18395n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18492n97 := eval% (catRows 24300 (row 12 45 45 P) 97 18492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18492n97eq : catRows 24300 (row 12 45 45 P) 97 18492 = block18492n97 := by decide +kernel
def block18395n194 := block18395n97 + (block18492n97 <<< 2357100)
theorem block18395n194eq : catRows 24300 (row 12 45 45 P) 194 18395 = block18395n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 18395 block18395n97 block18492n97 block18395n97eq block18492n97eq
def block18201n388 := block18201n194 + (block18395n194 <<< 4714200)
theorem block18201n388eq : catRows 24300 (row 12 45 45 P) 388 18201 = block18201n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 18201 block18201n194 block18395n194 block18201n194eq block18395n194eq
def block17814n775 := block17814n387 + (block18201n388 <<< 9404100)
theorem block17814n775eq : catRows 24300 (row 12 45 45 P) 775 17814 = block17814n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 17814 block17814n387 block18201n388 block17814n387eq block18201n388eq
def block17040n1549 := block17040n774 + (block17814n775 <<< 18808200)
theorem block17040n1549eq : catRows 24300 (row 12 45 45 P) 1549 17040 = block17040n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 17040 block17040n774 block17814n775 block17040n774eq block17814n775eq
def block15491n3098 := block15491n1549 + (block17040n1549 <<< 37640700)
theorem block15491n3098eq : catRows 24300 (row 12 45 45 P) 3098 15491 = block15491n3098 :=
  PivotSteps.join 24300 (row 12 45 45 P) 1549 1549 15491 block15491n1549 block17040n1549 block15491n1549eq block17040n1549eq
def block12393n6196 := block12393n3098 + (block15491n3098 <<< 75281400)
theorem block12393n6196eq : catRows 24300 (row 12 45 45 P) 6196 12393 = block12393n6196 :=
  PivotSteps.join 24300 (row 12 45 45 P) 3098 3098 12393 block12393n3098 block15491n3098 block12393n3098eq block15491n3098eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18589n96 := eval% (catRows 24300 (row 12 45 45 P) 96 18589)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18589n96eq : catRows 24300 (row 12 45 45 P) 96 18589 = block18589n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18685n97 := eval% (catRows 24300 (row 12 45 45 P) 97 18685)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18685n97eq : catRows 24300 (row 12 45 45 P) 97 18685 = block18685n97 := by decide +kernel
def block18589n193 := block18589n96 + (block18685n97 <<< 2332800)
theorem block18589n193eq : catRows 24300 (row 12 45 45 P) 193 18589 = block18589n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 18589 block18589n96 block18685n97 block18589n96eq block18685n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18782n97 := eval% (catRows 24300 (row 12 45 45 P) 97 18782)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18782n97eq : catRows 24300 (row 12 45 45 P) 97 18782 = block18782n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18879n97 := eval% (catRows 24300 (row 12 45 45 P) 97 18879)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18879n97eq : catRows 24300 (row 12 45 45 P) 97 18879 = block18879n97 := by decide +kernel
def block18782n194 := block18782n97 + (block18879n97 <<< 2357100)
theorem block18782n194eq : catRows 24300 (row 12 45 45 P) 194 18782 = block18782n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 18782 block18782n97 block18879n97 block18782n97eq block18879n97eq
def block18589n387 := block18589n193 + (block18782n194 <<< 4689900)
theorem block18589n387eq : catRows 24300 (row 12 45 45 P) 387 18589 = block18589n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 18589 block18589n193 block18782n194 block18589n193eq block18782n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block18976n96 := eval% (catRows 24300 (row 12 45 45 P) 96 18976)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18976n96eq : catRows 24300 (row 12 45 45 P) 96 18976 = block18976n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19072n97 := eval% (catRows 24300 (row 12 45 45 P) 97 19072)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19072n97eq : catRows 24300 (row 12 45 45 P) 97 19072 = block19072n97 := by decide +kernel
def block18976n193 := block18976n96 + (block19072n97 <<< 2332800)
theorem block18976n193eq : catRows 24300 (row 12 45 45 P) 193 18976 = block18976n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 18976 block18976n96 block19072n97 block18976n96eq block19072n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19169n97 := eval% (catRows 24300 (row 12 45 45 P) 97 19169)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19169n97eq : catRows 24300 (row 12 45 45 P) 97 19169 = block19169n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19266n97 := eval% (catRows 24300 (row 12 45 45 P) 97 19266)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19266n97eq : catRows 24300 (row 12 45 45 P) 97 19266 = block19266n97 := by decide +kernel
def block19169n194 := block19169n97 + (block19266n97 <<< 2357100)
theorem block19169n194eq : catRows 24300 (row 12 45 45 P) 194 19169 = block19169n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 19169 block19169n97 block19266n97 block19169n97eq block19266n97eq
def block18976n387 := block18976n193 + (block19169n194 <<< 4689900)
theorem block18976n387eq : catRows 24300 (row 12 45 45 P) 387 18976 = block18976n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 18976 block18976n193 block19169n194 block18976n193eq block19169n194eq
def block18589n774 := block18589n387 + (block18976n387 <<< 9404100)
theorem block18589n774eq : catRows 24300 (row 12 45 45 P) 774 18589 = block18589n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 18589 block18589n387 block18976n387 block18589n387eq block18976n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19363n96 := eval% (catRows 24300 (row 12 45 45 P) 96 19363)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19363n96eq : catRows 24300 (row 12 45 45 P) 96 19363 = block19363n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19459n97 := eval% (catRows 24300 (row 12 45 45 P) 97 19459)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19459n97eq : catRows 24300 (row 12 45 45 P) 97 19459 = block19459n97 := by decide +kernel
def block19363n193 := block19363n96 + (block19459n97 <<< 2332800)
theorem block19363n193eq : catRows 24300 (row 12 45 45 P) 193 19363 = block19363n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 19363 block19363n96 block19459n97 block19363n96eq block19459n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19556n97 := eval% (catRows 24300 (row 12 45 45 P) 97 19556)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19556n97eq : catRows 24300 (row 12 45 45 P) 97 19556 = block19556n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19653n97 := eval% (catRows 24300 (row 12 45 45 P) 97 19653)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19653n97eq : catRows 24300 (row 12 45 45 P) 97 19653 = block19653n97 := by decide +kernel
def block19556n194 := block19556n97 + (block19653n97 <<< 2357100)
theorem block19556n194eq : catRows 24300 (row 12 45 45 P) 194 19556 = block19556n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 19556 block19556n97 block19653n97 block19556n97eq block19653n97eq
def block19363n387 := block19363n193 + (block19556n194 <<< 4689900)
theorem block19363n387eq : catRows 24300 (row 12 45 45 P) 387 19363 = block19363n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 19363 block19363n193 block19556n194 block19363n193eq block19556n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19750n97 := eval% (catRows 24300 (row 12 45 45 P) 97 19750)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19750n97eq : catRows 24300 (row 12 45 45 P) 97 19750 = block19750n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19847n97 := eval% (catRows 24300 (row 12 45 45 P) 97 19847)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19847n97eq : catRows 24300 (row 12 45 45 P) 97 19847 = block19847n97 := by decide +kernel
def block19750n194 := block19750n97 + (block19847n97 <<< 2357100)
theorem block19750n194eq : catRows 24300 (row 12 45 45 P) 194 19750 = block19750n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 19750 block19750n97 block19847n97 block19750n97eq block19847n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block19944n97 := eval% (catRows 24300 (row 12 45 45 P) 97 19944)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19944n97eq : catRows 24300 (row 12 45 45 P) 97 19944 = block19944n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20041n97 := eval% (catRows 24300 (row 12 45 45 P) 97 20041)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20041n97eq : catRows 24300 (row 12 45 45 P) 97 20041 = block20041n97 := by decide +kernel
def block19944n194 := block19944n97 + (block20041n97 <<< 2357100)
theorem block19944n194eq : catRows 24300 (row 12 45 45 P) 194 19944 = block19944n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 19944 block19944n97 block20041n97 block19944n97eq block20041n97eq
def block19750n388 := block19750n194 + (block19944n194 <<< 4714200)
theorem block19750n388eq : catRows 24300 (row 12 45 45 P) 388 19750 = block19750n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 19750 block19750n194 block19944n194 block19750n194eq block19944n194eq
def block19363n775 := block19363n387 + (block19750n388 <<< 9404100)
theorem block19363n775eq : catRows 24300 (row 12 45 45 P) 775 19363 = block19363n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 19363 block19363n387 block19750n388 block19363n387eq block19750n388eq
def block18589n1549 := block18589n774 + (block19363n775 <<< 18808200)
theorem block18589n1549eq : catRows 24300 (row 12 45 45 P) 1549 18589 = block18589n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 18589 block18589n774 block19363n775 block18589n774eq block19363n775eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20138n96 := eval% (catRows 24300 (row 12 45 45 P) 96 20138)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20138n96eq : catRows 24300 (row 12 45 45 P) 96 20138 = block20138n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20234n97 := eval% (catRows 24300 (row 12 45 45 P) 97 20234)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20234n97eq : catRows 24300 (row 12 45 45 P) 97 20234 = block20234n97 := by decide +kernel
def block20138n193 := block20138n96 + (block20234n97 <<< 2332800)
theorem block20138n193eq : catRows 24300 (row 12 45 45 P) 193 20138 = block20138n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 20138 block20138n96 block20234n97 block20138n96eq block20234n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20331n97 := eval% (catRows 24300 (row 12 45 45 P) 97 20331)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20331n97eq : catRows 24300 (row 12 45 45 P) 97 20331 = block20331n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20428n97 := eval% (catRows 24300 (row 12 45 45 P) 97 20428)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20428n97eq : catRows 24300 (row 12 45 45 P) 97 20428 = block20428n97 := by decide +kernel
def block20331n194 := block20331n97 + (block20428n97 <<< 2357100)
theorem block20331n194eq : catRows 24300 (row 12 45 45 P) 194 20331 = block20331n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 20331 block20331n97 block20428n97 block20331n97eq block20428n97eq
def block20138n387 := block20138n193 + (block20331n194 <<< 4689900)
theorem block20138n387eq : catRows 24300 (row 12 45 45 P) 387 20138 = block20138n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 20138 block20138n193 block20331n194 block20138n193eq block20331n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20525n96 := eval% (catRows 24300 (row 12 45 45 P) 96 20525)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20525n96eq : catRows 24300 (row 12 45 45 P) 96 20525 = block20525n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20621n97 := eval% (catRows 24300 (row 12 45 45 P) 97 20621)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20621n97eq : catRows 24300 (row 12 45 45 P) 97 20621 = block20621n97 := by decide +kernel
def block20525n193 := block20525n96 + (block20621n97 <<< 2332800)
theorem block20525n193eq : catRows 24300 (row 12 45 45 P) 193 20525 = block20525n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 20525 block20525n96 block20621n97 block20525n96eq block20621n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20718n97 := eval% (catRows 24300 (row 12 45 45 P) 97 20718)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20718n97eq : catRows 24300 (row 12 45 45 P) 97 20718 = block20718n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20815n97 := eval% (catRows 24300 (row 12 45 45 P) 97 20815)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20815n97eq : catRows 24300 (row 12 45 45 P) 97 20815 = block20815n97 := by decide +kernel
def block20718n194 := block20718n97 + (block20815n97 <<< 2357100)
theorem block20718n194eq : catRows 24300 (row 12 45 45 P) 194 20718 = block20718n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 20718 block20718n97 block20815n97 block20718n97eq block20815n97eq
def block20525n387 := block20525n193 + (block20718n194 <<< 4689900)
theorem block20525n387eq : catRows 24300 (row 12 45 45 P) 387 20525 = block20525n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 20525 block20525n193 block20718n194 block20525n193eq block20718n194eq
def block20138n774 := block20138n387 + (block20525n387 <<< 9404100)
theorem block20138n774eq : catRows 24300 (row 12 45 45 P) 774 20138 = block20138n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 20138 block20138n387 block20525n387 block20138n387eq block20525n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block20912n96 := eval% (catRows 24300 (row 12 45 45 P) 96 20912)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20912n96eq : catRows 24300 (row 12 45 45 P) 96 20912 = block20912n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21008n97 := eval% (catRows 24300 (row 12 45 45 P) 97 21008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21008n97eq : catRows 24300 (row 12 45 45 P) 97 21008 = block21008n97 := by decide +kernel
def block20912n193 := block20912n96 + (block21008n97 <<< 2332800)
theorem block20912n193eq : catRows 24300 (row 12 45 45 P) 193 20912 = block20912n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 20912 block20912n96 block21008n97 block20912n96eq block21008n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21105n97 := eval% (catRows 24300 (row 12 45 45 P) 97 21105)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21105n97eq : catRows 24300 (row 12 45 45 P) 97 21105 = block21105n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21202n97 := eval% (catRows 24300 (row 12 45 45 P) 97 21202)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21202n97eq : catRows 24300 (row 12 45 45 P) 97 21202 = block21202n97 := by decide +kernel
def block21105n194 := block21105n97 + (block21202n97 <<< 2357100)
theorem block21105n194eq : catRows 24300 (row 12 45 45 P) 194 21105 = block21105n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 21105 block21105n97 block21202n97 block21105n97eq block21202n97eq
def block20912n387 := block20912n193 + (block21105n194 <<< 4689900)
theorem block20912n387eq : catRows 24300 (row 12 45 45 P) 387 20912 = block20912n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 20912 block20912n193 block21105n194 block20912n193eq block21105n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21299n97 := eval% (catRows 24300 (row 12 45 45 P) 97 21299)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21299n97eq : catRows 24300 (row 12 45 45 P) 97 21299 = block21299n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21396n97 := eval% (catRows 24300 (row 12 45 45 P) 97 21396)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21396n97eq : catRows 24300 (row 12 45 45 P) 97 21396 = block21396n97 := by decide +kernel
def block21299n194 := block21299n97 + (block21396n97 <<< 2357100)
theorem block21299n194eq : catRows 24300 (row 12 45 45 P) 194 21299 = block21299n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 21299 block21299n97 block21396n97 block21299n97eq block21396n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21493n97 := eval% (catRows 24300 (row 12 45 45 P) 97 21493)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21493n97eq : catRows 24300 (row 12 45 45 P) 97 21493 = block21493n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21590n97 := eval% (catRows 24300 (row 12 45 45 P) 97 21590)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21590n97eq : catRows 24300 (row 12 45 45 P) 97 21590 = block21590n97 := by decide +kernel
def block21493n194 := block21493n97 + (block21590n97 <<< 2357100)
theorem block21493n194eq : catRows 24300 (row 12 45 45 P) 194 21493 = block21493n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 21493 block21493n97 block21590n97 block21493n97eq block21590n97eq
def block21299n388 := block21299n194 + (block21493n194 <<< 4714200)
theorem block21299n388eq : catRows 24300 (row 12 45 45 P) 388 21299 = block21299n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 21299 block21299n194 block21493n194 block21299n194eq block21493n194eq
def block20912n775 := block20912n387 + (block21299n388 <<< 9404100)
theorem block20912n775eq : catRows 24300 (row 12 45 45 P) 775 20912 = block20912n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 20912 block20912n387 block21299n388 block20912n387eq block21299n388eq
def block20138n1549 := block20138n774 + (block20912n775 <<< 18808200)
theorem block20138n1549eq : catRows 24300 (row 12 45 45 P) 1549 20138 = block20138n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 20138 block20138n774 block20912n775 block20138n774eq block20912n775eq
def block18589n3098 := block18589n1549 + (block20138n1549 <<< 37640700)
theorem block18589n3098eq : catRows 24300 (row 12 45 45 P) 3098 18589 = block18589n3098 :=
  PivotSteps.join 24300 (row 12 45 45 P) 1549 1549 18589 block18589n1549 block20138n1549 block18589n1549eq block20138n1549eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21687n96 := eval% (catRows 24300 (row 12 45 45 P) 96 21687)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21687n96eq : catRows 24300 (row 12 45 45 P) 96 21687 = block21687n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21783n97 := eval% (catRows 24300 (row 12 45 45 P) 97 21783)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21783n97eq : catRows 24300 (row 12 45 45 P) 97 21783 = block21783n97 := by decide +kernel
def block21687n193 := block21687n96 + (block21783n97 <<< 2332800)
theorem block21687n193eq : catRows 24300 (row 12 45 45 P) 193 21687 = block21687n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 21687 block21687n96 block21783n97 block21687n96eq block21783n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21880n97 := eval% (catRows 24300 (row 12 45 45 P) 97 21880)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21880n97eq : catRows 24300 (row 12 45 45 P) 97 21880 = block21880n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block21977n97 := eval% (catRows 24300 (row 12 45 45 P) 97 21977)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21977n97eq : catRows 24300 (row 12 45 45 P) 97 21977 = block21977n97 := by decide +kernel
def block21880n194 := block21880n97 + (block21977n97 <<< 2357100)
theorem block21880n194eq : catRows 24300 (row 12 45 45 P) 194 21880 = block21880n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 21880 block21880n97 block21977n97 block21880n97eq block21977n97eq
def block21687n387 := block21687n193 + (block21880n194 <<< 4689900)
theorem block21687n387eq : catRows 24300 (row 12 45 45 P) 387 21687 = block21687n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 21687 block21687n193 block21880n194 block21687n193eq block21880n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22074n96 := eval% (catRows 24300 (row 12 45 45 P) 96 22074)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22074n96eq : catRows 24300 (row 12 45 45 P) 96 22074 = block22074n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22170n97 := eval% (catRows 24300 (row 12 45 45 P) 97 22170)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22170n97eq : catRows 24300 (row 12 45 45 P) 97 22170 = block22170n97 := by decide +kernel
def block22074n193 := block22074n96 + (block22170n97 <<< 2332800)
theorem block22074n193eq : catRows 24300 (row 12 45 45 P) 193 22074 = block22074n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 22074 block22074n96 block22170n97 block22074n96eq block22170n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22267n97 := eval% (catRows 24300 (row 12 45 45 P) 97 22267)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22267n97eq : catRows 24300 (row 12 45 45 P) 97 22267 = block22267n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22364n97 := eval% (catRows 24300 (row 12 45 45 P) 97 22364)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22364n97eq : catRows 24300 (row 12 45 45 P) 97 22364 = block22364n97 := by decide +kernel
def block22267n194 := block22267n97 + (block22364n97 <<< 2357100)
theorem block22267n194eq : catRows 24300 (row 12 45 45 P) 194 22267 = block22267n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 22267 block22267n97 block22364n97 block22267n97eq block22364n97eq
def block22074n387 := block22074n193 + (block22267n194 <<< 4689900)
theorem block22074n387eq : catRows 24300 (row 12 45 45 P) 387 22074 = block22074n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 22074 block22074n193 block22267n194 block22074n193eq block22267n194eq
def block21687n774 := block21687n387 + (block22074n387 <<< 9404100)
theorem block21687n774eq : catRows 24300 (row 12 45 45 P) 774 21687 = block21687n774 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 387 21687 block21687n387 block22074n387 block21687n387eq block22074n387eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22461n96 := eval% (catRows 24300 (row 12 45 45 P) 96 22461)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22461n96eq : catRows 24300 (row 12 45 45 P) 96 22461 = block22461n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22557n97 := eval% (catRows 24300 (row 12 45 45 P) 97 22557)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22557n97eq : catRows 24300 (row 12 45 45 P) 97 22557 = block22557n97 := by decide +kernel
def block22461n193 := block22461n96 + (block22557n97 <<< 2332800)
theorem block22461n193eq : catRows 24300 (row 12 45 45 P) 193 22461 = block22461n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 22461 block22461n96 block22557n97 block22461n96eq block22557n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22654n97 := eval% (catRows 24300 (row 12 45 45 P) 97 22654)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22654n97eq : catRows 24300 (row 12 45 45 P) 97 22654 = block22654n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22751n97 := eval% (catRows 24300 (row 12 45 45 P) 97 22751)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22751n97eq : catRows 24300 (row 12 45 45 P) 97 22751 = block22751n97 := by decide +kernel
def block22654n194 := block22654n97 + (block22751n97 <<< 2357100)
theorem block22654n194eq : catRows 24300 (row 12 45 45 P) 194 22654 = block22654n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 22654 block22654n97 block22751n97 block22654n97eq block22751n97eq
def block22461n387 := block22461n193 + (block22654n194 <<< 4689900)
theorem block22461n387eq : catRows 24300 (row 12 45 45 P) 387 22461 = block22461n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 22461 block22461n193 block22654n194 block22461n193eq block22654n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22848n97 := eval% (catRows 24300 (row 12 45 45 P) 97 22848)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22848n97eq : catRows 24300 (row 12 45 45 P) 97 22848 = block22848n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block22945n97 := eval% (catRows 24300 (row 12 45 45 P) 97 22945)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22945n97eq : catRows 24300 (row 12 45 45 P) 97 22945 = block22945n97 := by decide +kernel
def block22848n194 := block22848n97 + (block22945n97 <<< 2357100)
theorem block22848n194eq : catRows 24300 (row 12 45 45 P) 194 22848 = block22848n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 22848 block22848n97 block22945n97 block22848n97eq block22945n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23042n97 := eval% (catRows 24300 (row 12 45 45 P) 97 23042)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23042n97eq : catRows 24300 (row 12 45 45 P) 97 23042 = block23042n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23139n97 := eval% (catRows 24300 (row 12 45 45 P) 97 23139)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23139n97eq : catRows 24300 (row 12 45 45 P) 97 23139 = block23139n97 := by decide +kernel
def block23042n194 := block23042n97 + (block23139n97 <<< 2357100)
theorem block23042n194eq : catRows 24300 (row 12 45 45 P) 194 23042 = block23042n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 23042 block23042n97 block23139n97 block23042n97eq block23139n97eq
def block22848n388 := block22848n194 + (block23042n194 <<< 4714200)
theorem block22848n388eq : catRows 24300 (row 12 45 45 P) 388 22848 = block22848n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 22848 block22848n194 block23042n194 block22848n194eq block23042n194eq
def block22461n775 := block22461n387 + (block22848n388 <<< 9404100)
theorem block22461n775eq : catRows 24300 (row 12 45 45 P) 775 22461 = block22461n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 22461 block22461n387 block22848n388 block22461n387eq block22848n388eq
def block21687n1549 := block21687n774 + (block22461n775 <<< 18808200)
theorem block21687n1549eq : catRows 24300 (row 12 45 45 P) 1549 21687 = block21687n1549 :=
  PivotSteps.join 24300 (row 12 45 45 P) 774 775 21687 block21687n774 block22461n775 block21687n774eq block22461n775eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23236n96 := eval% (catRows 24300 (row 12 45 45 P) 96 23236)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23236n96eq : catRows 24300 (row 12 45 45 P) 96 23236 = block23236n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23332n97 := eval% (catRows 24300 (row 12 45 45 P) 97 23332)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23332n97eq : catRows 24300 (row 12 45 45 P) 97 23332 = block23332n97 := by decide +kernel
def block23236n193 := block23236n96 + (block23332n97 <<< 2332800)
theorem block23236n193eq : catRows 24300 (row 12 45 45 P) 193 23236 = block23236n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 23236 block23236n96 block23332n97 block23236n96eq block23332n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23429n97 := eval% (catRows 24300 (row 12 45 45 P) 97 23429)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23429n97eq : catRows 24300 (row 12 45 45 P) 97 23429 = block23429n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23526n97 := eval% (catRows 24300 (row 12 45 45 P) 97 23526)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23526n97eq : catRows 24300 (row 12 45 45 P) 97 23526 = block23526n97 := by decide +kernel
def block23429n194 := block23429n97 + (block23526n97 <<< 2357100)
theorem block23429n194eq : catRows 24300 (row 12 45 45 P) 194 23429 = block23429n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 23429 block23429n97 block23526n97 block23429n97eq block23526n97eq
def block23236n387 := block23236n193 + (block23429n194 <<< 4689900)
theorem block23236n387eq : catRows 24300 (row 12 45 45 P) 387 23236 = block23236n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 23236 block23236n193 block23429n194 block23236n193eq block23429n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23623n97 := eval% (catRows 24300 (row 12 45 45 P) 97 23623)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23623n97eq : catRows 24300 (row 12 45 45 P) 97 23623 = block23623n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23720n97 := eval% (catRows 24300 (row 12 45 45 P) 97 23720)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23720n97eq : catRows 24300 (row 12 45 45 P) 97 23720 = block23720n97 := by decide +kernel
def block23623n194 := block23623n97 + (block23720n97 <<< 2357100)
theorem block23623n194eq : catRows 24300 (row 12 45 45 P) 194 23623 = block23623n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 23623 block23623n97 block23720n97 block23623n97eq block23720n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23817n97 := eval% (catRows 24300 (row 12 45 45 P) 97 23817)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23817n97eq : catRows 24300 (row 12 45 45 P) 97 23817 = block23817n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block23914n97 := eval% (catRows 24300 (row 12 45 45 P) 97 23914)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23914n97eq : catRows 24300 (row 12 45 45 P) 97 23914 = block23914n97 := by decide +kernel
def block23817n194 := block23817n97 + (block23914n97 <<< 2357100)
theorem block23817n194eq : catRows 24300 (row 12 45 45 P) 194 23817 = block23817n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 23817 block23817n97 block23914n97 block23817n97eq block23914n97eq
def block23623n388 := block23623n194 + (block23817n194 <<< 4714200)
theorem block23623n388eq : catRows 24300 (row 12 45 45 P) 388 23623 = block23623n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 23623 block23623n194 block23817n194 block23623n194eq block23817n194eq
def block23236n775 := block23236n387 + (block23623n388 <<< 9404100)
theorem block23236n775eq : catRows 24300 (row 12 45 45 P) 775 23236 = block23236n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 23236 block23236n387 block23623n388 block23236n387eq block23623n388eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24011n96 := eval% (catRows 24300 (row 12 45 45 P) 96 24011)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24011n96eq : catRows 24300 (row 12 45 45 P) 96 24011 = block24011n96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24107n97 := eval% (catRows 24300 (row 12 45 45 P) 97 24107)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24107n97eq : catRows 24300 (row 12 45 45 P) 97 24107 = block24107n97 := by decide +kernel
def block24011n193 := block24011n96 + (block24107n97 <<< 2332800)
theorem block24011n193eq : catRows 24300 (row 12 45 45 P) 193 24011 = block24011n193 :=
  PivotSteps.join 24300 (row 12 45 45 P) 96 97 24011 block24011n96 block24107n97 block24011n96eq block24107n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24204n97 := eval% (catRows 24300 (row 12 45 45 P) 97 24204)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24204n97eq : catRows 24300 (row 12 45 45 P) 97 24204 = block24204n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24301n97 := eval% (catRows 24300 (row 12 45 45 P) 97 24301)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24301n97eq : catRows 24300 (row 12 45 45 P) 97 24301 = block24301n97 := by decide +kernel
def block24204n194 := block24204n97 + (block24301n97 <<< 2357100)
theorem block24204n194eq : catRows 24300 (row 12 45 45 P) 194 24204 = block24204n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 24204 block24204n97 block24301n97 block24204n97eq block24301n97eq
def block24011n387 := block24011n193 + (block24204n194 <<< 4689900)
theorem block24011n387eq : catRows 24300 (row 12 45 45 P) 387 24011 = block24011n387 :=
  PivotSteps.join 24300 (row 12 45 45 P) 193 194 24011 block24011n193 block24204n194 block24011n193eq block24204n194eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24398n97 := eval% (catRows 24300 (row 12 45 45 P) 97 24398)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24398n97eq : catRows 24300 (row 12 45 45 P) 97 24398 = block24398n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24495n97 := eval% (catRows 24300 (row 12 45 45 P) 97 24495)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24495n97eq : catRows 24300 (row 12 45 45 P) 97 24495 = block24495n97 := by decide +kernel
def block24398n194 := block24398n97 + (block24495n97 <<< 2357100)
theorem block24398n194eq : catRows 24300 (row 12 45 45 P) 194 24398 = block24398n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 24398 block24398n97 block24495n97 block24398n97eq block24495n97eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24592n97 := eval% (catRows 24300 (row 12 45 45 P) 97 24592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24592n97eq : catRows 24300 (row 12 45 45 P) 97 24592 = block24592n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block24689n97 := eval% (catRows 24300 (row 12 45 45 P) 97 24689)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24689n97eq : catRows 24300 (row 12 45 45 P) 97 24689 = block24689n97 := by decide +kernel
def block24592n194 := block24592n97 + (block24689n97 <<< 2357100)
theorem block24592n194eq : catRows 24300 (row 12 45 45 P) 194 24592 = block24592n194 :=
  PivotSteps.join 24300 (row 12 45 45 P) 97 97 24592 block24592n97 block24689n97 block24592n97eq block24689n97eq
def block24398n388 := block24398n194 + (block24592n194 <<< 4714200)
theorem block24398n388eq : catRows 24300 (row 12 45 45 P) 388 24398 = block24398n388 :=
  PivotSteps.join 24300 (row 12 45 45 P) 194 194 24398 block24398n194 block24592n194 block24398n194eq block24592n194eq
def block24011n775 := block24011n387 + (block24398n388 <<< 9404100)
theorem block24011n775eq : catRows 24300 (row 12 45 45 P) 775 24011 = block24011n775 :=
  PivotSteps.join 24300 (row 12 45 45 P) 387 388 24011 block24011n387 block24398n388 block24011n387eq block24398n388eq
def block23236n1550 := block23236n775 + (block24011n775 <<< 18832500)
theorem block23236n1550eq : catRows 24300 (row 12 45 45 P) 1550 23236 = block23236n1550 :=
  PivotSteps.join 24300 (row 12 45 45 P) 775 775 23236 block23236n775 block24011n775 block23236n775eq block24011n775eq
def block21687n3099 := block21687n1549 + (block23236n1550 <<< 37640700)
theorem block21687n3099eq : catRows 24300 (row 12 45 45 P) 3099 21687 = block21687n3099 :=
  PivotSteps.join 24300 (row 12 45 45 P) 1549 1550 21687 block21687n1549 block23236n1550 block21687n1549eq block23236n1550eq
def block18589n6197 := block18589n3098 + (block21687n3099 <<< 75281400)
theorem block18589n6197eq : catRows 24300 (row 12 45 45 P) 6197 18589 = block18589n6197 :=
  PivotSteps.join 24300 (row 12 45 45 P) 3098 3099 18589 block18589n3098 block21687n3099 block18589n3098eq block21687n3099eq
def block12393n12393 := block12393n6196 + (block18589n6197 <<< 150562800)
theorem block12393n12393eq : catRows 24300 (row 12 45 45 P) 12393 12393 = block12393n12393 :=
  PivotSteps.join 24300 (row 12 45 45 P) 6196 6197 12393 block12393n6196 block18589n6197 block12393n6196eq block18589n6197eq
def block0n24786 := block0n12393 + (block12393n12393 <<< 301149900)
theorem block0n24786eq : catRows 24300 (row 12 45 45 P) 24786 0 = block0n24786 :=
  PivotSteps.join 24300 (row 12 45 45 P) 12393 12393 0 block0n12393 block12393n12393 block0n12393eq block12393n12393eq
def initialWord := block0n24786
theorem initialEq : catRows 24300 (row 12 45 45 P) 24786 0 = initialWord := block0n24786eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 24300 mask 47 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 24300 mask 47 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 24300 mask 47 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 24300 mask 47 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 24300 mask 47 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 24300 mask 47 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 24300 mask 47 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 24300 mask 47 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 24300 mask 47 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 24300 mask 47 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 24300 mask 47 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 24300 mask 47 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 24300 mask 47 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 24300 mask 47 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 24300 mask 47 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 24300 mask 47 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 24300 mask 47 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 24300 mask 47 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 24300 mask 47 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 24300 mask 47 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 24300 mask 47 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 24300 mask 47 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 24300 mask 48 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 24300 mask 48 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 24300 mask 48 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 24300 mask 48 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 24300 mask 48 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 24300 mask 48 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 24300 mask 48 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 24300 mask 48 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 24300 mask 48 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 24300 mask 48 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 24300 mask 48 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 24300 mask 48 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 24300 mask 48 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 24300 mask 48 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 24300 mask 48 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 24300 mask 48 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 24300 mask 48 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 24300 mask 48 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 24300 mask 48 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 24300 mask 48 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 24300 mask 49 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 24300 mask 49 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 24300 mask 49 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 24300 mask 49 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 24300 mask 49 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 24300 mask 49 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 24300 mask 49 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 24300 mask 49 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 24300 mask 49 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 24300 mask 49 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 24300 mask 49 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 24300 mask 49 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 24300 mask 49 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 24300 mask 49 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 24300 mask 49 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 24300 mask 49 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 24300 mask 49 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 24300 mask 49 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 24300 mask 49 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 24300 mask 49 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 24300 mask 50 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 24300 mask 50 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 24300 mask 50 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 24300 mask 50 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 24300 mask 50 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 24300 mask 50 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 24300 mask 50 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 24300 mask 50 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 24300 mask 50 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 24300 mask 50 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 24300 mask 50 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 24300 mask 50 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 24300 mask 50 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 24300 mask 50 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 24300 mask 50 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 24300 mask 50 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 24300 mask 50 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 24300 mask 50 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 24300 mask 51 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 24300 mask 51 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 24300 mask 51 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 24300 mask 51 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 24300 mask 51 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 24300 mask 51 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 24300 mask 51 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 24300 mask 51 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 24300 mask 51 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 24300 mask 51 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 24300 mask 51 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 24300 mask 51 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 24300 mask 51 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 24300 mask 51 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 24300 mask 51 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 24300 mask 51 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 24300 mask 51 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 24300 mask 51 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 24300 mask 52 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 24300 mask 52 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 24300 mask 52 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 24300 mask 52 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 24300 mask 52 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 24300 mask 52 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 24300 mask 52 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 24300 mask 52 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 24300 mask 52 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 24300 mask 52 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 24300 mask 52 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 24300 mask 52 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 24300 mask 52 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 24300 mask 52 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 24300 mask 52 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 24300 mask 52 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 24300 mask 53 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 24300 mask 53 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 24300 mask 53 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 24300 mask 53 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 24300 mask 53 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 24300 mask 53 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 24300 mask 53 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 24300 mask 53 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 24300 mask 53 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 24300 mask 53 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 24300 mask 53 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 24300 mask 53 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 24300 mask 53 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 24300 mask 53 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 24300 mask 53 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 24300 mask 53 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 24300 mask 54 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 24300 mask 54 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 24300 mask 54 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 24300 mask 54 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 24300 mask 54 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 24300 mask 54 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 24300 mask 54 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 24300 mask 54 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 24300 mask 54 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 24300 mask 54 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 24300 mask 54 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 24300 mask 54 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 24300 mask 54 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 24300 mask 54 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 24300 mask 55 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 24300 mask 55 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 24300 mask 55 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 24300 mask 55 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 24300 mask 55 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 24300 mask 55 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 24300 mask 55 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 24300 mask 55 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 24300 mask 55 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 24300 mask 55 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 24300 mask 55 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 24300 mask 55 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 24300 mask 55 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 24300 mask 55 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 24300 mask 56 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 24300 mask 56 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 24300 mask 56 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 24300 mask 56 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 24300 mask 56 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 24300 mask 56 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 24300 mask 56 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 24300 mask 56 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 24300 mask 56 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 24300 mask 56 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 24300 mask 56 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 24300 mask 56 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 24300 mask 57 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 24300 mask 57 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 24300 mask 57 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 24300 mask 57 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 24300 mask 57 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 24300 mask 57 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 24300 mask 57 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 24300 mask 57 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 24300 mask 57 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 24300 mask 57 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 24300 mask 57 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 24300 mask 57 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 24300 mask 58 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 24300 mask 58 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 24300 mask 58 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 24300 mask 58 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 24300 mask 58 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 24300 mask 58 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 24300 mask 58 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 24300 mask 58 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 24300 mask 58 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 24300 mask 58 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 24300 mask 58 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 24300 mask 58 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 24300 mask 59 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 24300 mask 59 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 24300 mask 59 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 24300 mask 59 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 24300 mask 59 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 24300 mask 59 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 24300 mask 59 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 24300 mask 59 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 24300 mask 59 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 24300 mask 59 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 24300 mask 59 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 24300 mask 59 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 24300 mask 60 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 24300 mask 60 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 24300 mask 60 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 24300 mask 60 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 24300 mask 60 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 24300 mask 60 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 24300 mask 60 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 24300 mask 60 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 24300 mask 60 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 24300 mask 60 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 24300 mask 61 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 24300 mask 61 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 24300 mask 61 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 24300 mask 61 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 24300 mask 61 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 24300 mask 61 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 24300 mask 61 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 24300 mask 61 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 24300 mask 61 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 24300 mask 61 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 24300 mask 62 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 24300 mask 62 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 24300 mask 62 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 24300 mask 62 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 24300 mask 62 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 24300 mask 62 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 24300 mask 62 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 24300 mask 62 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 24300 mask 62 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 24300 mask 62 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 24300 mask 63 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 24300 mask 63 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 24300 mask 63 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 24300 mask 63 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 24300 mask 63 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 24300 mask 63 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 24300 mask 63 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 24300 mask 63 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 24300 mask 63 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 24300 mask 63 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 24300 mask 64 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 24300 mask 64 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 24300 mask 64 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 24300 mask 64 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 24300 mask 64 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 24300 mask 64 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 24300 mask 64 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 24300 mask 64 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 24300 mask 65 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 24300 mask 65 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 24300 mask 65 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 24300 mask 65 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 24300 mask 65 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 24300 mask 65 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 24300 mask 65 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 24300 mask 65 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 24300 mask 66 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 24300 mask 66 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 24300 mask 66 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 24300 mask 66 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 24300 mask 66 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 24300 mask 66 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 24300 mask 66 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 24300 mask 66 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 24300 mask 67 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 24300 mask 67 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 24300 mask 67 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 24300 mask 67 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 24300 mask 67 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 24300 mask 67 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 24300 mask 67 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 24300 mask 67 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 24300 mask 68 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 24300 mask 68 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 24300 mask 68 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 24300 mask 68 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 24300 mask 68 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 24300 mask 68 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 24300 mask 68 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 24300 mask 68 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 24300 mask 69 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 24300 mask 69 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 24300 mask 69 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 24300 mask 69 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 24300 mask 69 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 24300 mask 69 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 24300 mask 70 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 24300 mask 70 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 24300 mask 70 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 24300 mask 70 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 24300 mask 70 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 24300 mask 70 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 24300 mask 70 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 24300 mask 70 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 24300 mask 71 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 24300 mask 71 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 24300 mask 71 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 24300 mask 71 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 24300 mask 71 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 24300 mask 71 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 24300 mask 72 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 24300 mask 72 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 24300 mask 72 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 24300 mask 72 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 24300 mask 72 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 24300 mask 72 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 24300 mask 73 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 24300 mask 73 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 24300 mask 73 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 24300 mask 73 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 24300 mask 73 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 24300 mask 73 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 24300 mask 74 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 24300 mask 74 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 24300 mask 74 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 24300 mask 74 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 24300 mask 74 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 24300 mask 74 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 24300 mask 75 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 24300 mask 75 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 24300 mask 75 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 24300 mask 75 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 24300 mask 75 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 24300 mask 75 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 24300 mask 76 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 24300 mask 76 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 24300 mask 76 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 24300 mask 76 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 24300 mask 77 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 24300 mask 77 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 24300 mask 77 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 24300 mask 77 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 24300 mask 77 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 24300 mask 77 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 24300 mask 78 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 24300 mask 78 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 24300 mask 78 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 24300 mask 78 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 24300 mask 79 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 24300 mask 79 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 24300 mask 79 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 24300 mask 79 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 24300 mask 80 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 24300 mask 80 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 24300 mask 80 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 24300 mask 80 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 24300 mask 80 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 24300 mask 80 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 24300 mask 81 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 24300 mask 81 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 24300 mask 81 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 24300 mask 81 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 24300 mask 82 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 24300 mask 82 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 24300 mask 82 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 24300 mask 82 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 24300 mask 83 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 24300 mask 83 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 24300 mask 83 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 24300 mask 83 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 24300 mask 84 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 24300 mask 84 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 24300 mask 84 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 24300 mask 84 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 24300 mask 85 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 24300 mask 85 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 24300 mask 85 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 24300 mask 85 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 24300 mask 86 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 24300 mask 86 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 24300 mask 86 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 24300 mask 86 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 24300 mask 87 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 24300 mask 87 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 24300 mask 88 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 24300 mask 88 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 24300 mask 88 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 24300 mask 88 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 24300 mask 89 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 24300 mask 89 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 24300 mask 89 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 24300 mask 89 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 24300 mask 90 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 24300 mask 90 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 24300 mask 91 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 24300 mask 91 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 24300 mask 91 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 24300 mask 91 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 24300 mask 92 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 24300 mask 92 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 24300 mask 93 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 24300 mask 93 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 24300 mask 93 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 24300 mask 93 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 24300 mask 94 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 24300 mask 94 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 24300 mask 95 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 24300 mask 95 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 24300 mask 95 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 24300 mask 95 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 24300 mask 96 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 24300 mask 96 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 24300 mask 97 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 24300 mask 97 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 24300 mask 98 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 24300 mask 98 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 24300 mask 99 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 24300 mask 99 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 24300 mask 99 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 24300 mask 99 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 24300 mask 100 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 24300 mask 100 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 24300 mask 101 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 24300 mask 101 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 24300 mask 102 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 24300 mask 102 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 24300 mask 103 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 24300 mask 103 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 24300 mask 104 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 24300 mask 104 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 24300 mask 105 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 24300 mask 105 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 24300 mask 106 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 24300 mask 106 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 24300 mask 107 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 24300 mask 107 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 24300 mask 108 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 24300 mask 108 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 24300 mask 109 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 24300 mask 109 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 24300 mask 110 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 24300 mask 110 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 24300 mask 111 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 24300 mask 111 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 24300 mask 113 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 24300 mask 113 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 24300 mask 114 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 24300 mask 114 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 24300 mask 115 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 24300 mask 115 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 24300 mask 117 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 24300 mask 117 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 24300 mask 118 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 24300 mask 118 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 24300 mask 119 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 24300 mask 119 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 24300 mask 121 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 24300 mask 121 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 24300 mask 122 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 24300 mask 122 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 24300 mask 124 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 24300 mask 124 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 24300 mask 126 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 24300 mask 126 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 24300 mask 127 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 24300 mask 127 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 24300 mask 129 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 24300 mask 129 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 24300 mask 131 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 24300 mask 131 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 24300 mask 133 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 24300 mask 133 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 24300 mask 135 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 24300 mask 135 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 24300 mask 137 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 24300 mask 137 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 24300 mask 140 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 24300 mask 140 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 24300 mask 142 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 24300 mask 142 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 24300 mask 145 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 24300 mask 145 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 24300 mask 147 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 24300 mask 147 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 24300 mask 150 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 24300 mask 150 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 24300 mask 153 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 24300 mask 153 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 24300 mask 156 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 24300 mask 156 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 24300 mask 159 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 24300 mask 159 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 24300 mask 163 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 24300 mask 163 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 24300 mask 167 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 24300 mask 167 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 24300 mask 171 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 24300 mask 171 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 24300 mask 175 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 24300 mask 175 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 24300 mask 180 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 24300 mask 180 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 24300 mask 185 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 24300 mask 185 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 24300 mask 191 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 24300 mask 191 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 24300 mask 197 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 24300 mask 197 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 24300 mask 204 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 24300 mask 204 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 24300 mask 212 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 24300 mask 212 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 24300 mask 220 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 24300 mask 220 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 24300 mask 230 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 24300 mask 230 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 24300 mask 241 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 24300 mask 241 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 24300 mask 253 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 24300 mask 253 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 24300 mask 268 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 24300 mask 268 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 24300 mask 286 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 24300 mask 286 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 24300 mask 307 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 24300 mask 307 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 24300 mask 334 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 24300 mask 334 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 24300 mask 370 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 24300 mask 370 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 24300 mask 419 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 24300 mask 419 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 24300 mask 494 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 24300 mask 494 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 24300 mask 625 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 24300 mask 625 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 24300 mask 940 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 24300 mask 940 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 24300 mask 299 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 24300 mask 299 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 24300 mask 1 z268 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 45 45 243 P 24785 ops=true :=
  PivotSteps.verify_of_pass 12 45 45 243 P 24785 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 24300 mask 47 24738 z0 z1 step0 (PivotSteps.append 24300 mask 47 24691 z1 z2 step1 (PivotSteps.append 24300 mask 47 24644 z2 z3 step2 (PivotSteps.append 24300 mask 47 24597 z3 z4 step3 (PivotSteps.append 24300 mask 47 24550 z4 z5 step4 (PivotSteps.append 24300 mask 47 24503 z5 z6 step5 (PivotSteps.append 24300 mask 47 24456 z6 z7 step6 (PivotSteps.append 24300 mask 47 24409 z7 z8 step7 (PivotSteps.append 24300 mask 47 24362 z8 z9 step8 (PivotSteps.append 24300 mask 47 24315 z9 z10 step9 (PivotSteps.append 24300 mask 47 24268 z10 z11 step10 (PivotSteps.append 24300 mask 48 24220 z11 z12 step11 (PivotSteps.append 24300 mask 48 24172 z12 z13 step12 (PivotSteps.append 24300 mask 48 24124 z13 z14 step13 (PivotSteps.append 24300 mask 48 24076 z14 z15 step14 (PivotSteps.append 24300 mask 48 24028 z15 z16 step15 (PivotSteps.append 24300 mask 48 23980 z16 z17 step16 (PivotSteps.append 24300 mask 48 23932 z17 z18 step17 (PivotSteps.append 24300 mask 48 23884 z18 z19 step18 (PivotSteps.append 24300 mask 48 23836 z19 z20 step19 (PivotSteps.append 24300 mask 48 23788 z20 z21 step20 (PivotSteps.append 24300 mask 49 23739 z21 z22 step21 (PivotSteps.append 24300 mask 49 23690 z22 z23 step22 (PivotSteps.append 24300 mask 49 23641 z23 z24 step23 (PivotSteps.append 24300 mask 49 23592 z24 z25 step24 (PivotSteps.append 24300 mask 49 23543 z25 z26 step25 (PivotSteps.append 24300 mask 49 23494 z26 z27 step26 (PivotSteps.append 24300 mask 49 23445 z27 z28 step27 (PivotSteps.append 24300 mask 49 23396 z28 z29 step28 (PivotSteps.append 24300 mask 49 23347 z29 z30 step29 (PivotSteps.append 24300 mask 49 23298 z30 z31 step30 (PivotSteps.append 24300 mask 50 23248 z31 z32 step31 (PivotSteps.append 24300 mask 50 23198 z32 z33 step32 (PivotSteps.append 24300 mask 50 23148 z33 z34 step33 (PivotSteps.append 24300 mask 50 23098 z34 z35 step34 (PivotSteps.append 24300 mask 50 23048 z35 z36 step35 (PivotSteps.append 24300 mask 50 22998 z36 z37 step36 (PivotSteps.append 24300 mask 50 22948 z37 z38 step37 (PivotSteps.append 24300 mask 50 22898 z38 z39 step38 (PivotSteps.append 24300 mask 50 22848 z39 z40 step39 (PivotSteps.append 24300 mask 51 22797 z40 z41 step40 (PivotSteps.append 24300 mask 51 22746 z41 z42 step41 (PivotSteps.append 24300 mask 51 22695 z42 z43 step42 (PivotSteps.append 24300 mask 51 22644 z43 z44 step43 (PivotSteps.append 24300 mask 51 22593 z44 z45 step44 (PivotSteps.append 24300 mask 51 22542 z45 z46 step45 (PivotSteps.append 24300 mask 51 22491 z46 z47 step46 (PivotSteps.append 24300 mask 51 22440 z47 z48 step47 (PivotSteps.append 24300 mask 51 22389 z48 z49 step48 (PivotSteps.append 24300 mask 52 22337 z49 z50 step49 (PivotSteps.append 24300 mask 52 22285 z50 z51 step50 (PivotSteps.append 24300 mask 52 22233 z51 z52 step51 (PivotSteps.append 24300 mask 52 22181 z52 z53 step52 (PivotSteps.append 24300 mask 52 22129 z53 z54 step53 (PivotSteps.append 24300 mask 52 22077 z54 z55 step54 (PivotSteps.append 24300 mask 52 22025 z55 z56 step55 (PivotSteps.append 24300 mask 52 21973 z56 z57 step56 (PivotSteps.append 24300 mask 53 21920 z57 z58 step57 (PivotSteps.append 24300 mask 53 21867 z58 z59 step58 (PivotSteps.append 24300 mask 53 21814 z59 z60 step59 (PivotSteps.append 24300 mask 53 21761 z60 z61 step60 (PivotSteps.append 24300 mask 53 21708 z61 z62 step61 (PivotSteps.append 24300 mask 53 21655 z62 z63 step62 (PivotSteps.append 24300 mask 53 21602 z63 z64 step63 (PivotSteps.append 24300 mask 53 21549 z64 z65 step64 (PivotSteps.append 24300 mask 54 21495 z65 z66 step65 (PivotSteps.append 24300 mask 54 21441 z66 z67 step66 (PivotSteps.append 24300 mask 54 21387 z67 z68 step67 (PivotSteps.append 24300 mask 54 21333 z68 z69 step68 (PivotSteps.append 24300 mask 54 21279 z69 z70 step69 (PivotSteps.append 24300 mask 54 21225 z70 z71 step70 (PivotSteps.append 24300 mask 54 21171 z71 z72 step71 (PivotSteps.append 24300 mask 55 21116 z72 z73 step72 (PivotSteps.append 24300 mask 55 21061 z73 z74 step73 (PivotSteps.append 24300 mask 55 21006 z74 z75 step74 (PivotSteps.append 24300 mask 55 20951 z75 z76 step75 (PivotSteps.append 24300 mask 55 20896 z76 z77 step76 (PivotSteps.append 24300 mask 55 20841 z77 z78 step77 (PivotSteps.append 24300 mask 55 20786 z78 z79 step78 (PivotSteps.append 24300 mask 56 20730 z79 z80 step79 (PivotSteps.append 24300 mask 56 20674 z80 z81 step80 (PivotSteps.append 24300 mask 56 20618 z81 z82 step81 (PivotSteps.append 24300 mask 56 20562 z82 z83 step82 (PivotSteps.append 24300 mask 56 20506 z83 z84 step83 (PivotSteps.append 24300 mask 56 20450 z84 z85 step84 (PivotSteps.append 24300 mask 57 20393 z85 z86 step85 (PivotSteps.append 24300 mask 57 20336 z86 z87 step86 (PivotSteps.append 24300 mask 57 20279 z87 z88 step87 (PivotSteps.append 24300 mask 57 20222 z88 z89 step88 (PivotSteps.append 24300 mask 57 20165 z89 z90 step89 (PivotSteps.append 24300 mask 57 20108 z90 z91 step90 (PivotSteps.append 24300 mask 58 20050 z91 z92 step91 (PivotSteps.append 24300 mask 58 19992 z92 z93 step92 (PivotSteps.append 24300 mask 58 19934 z93 z94 step93 (PivotSteps.append 24300 mask 58 19876 z94 z95 step94 (PivotSteps.append 24300 mask 58 19818 z95 z96 step95 (PivotSteps.append 24300 mask 58 19760 z96 z97 step96 (PivotSteps.append 24300 mask 59 19701 z97 z98 step97 (PivotSteps.append 24300 mask 59 19642 z98 z99 step98 (PivotSteps.append 24300 mask 59 19583 z99 z100 step99 (PivotSteps.append 24300 mask 59 19524 z100 z101 step100 (PivotSteps.append 24300 mask 59 19465 z101 z102 step101 (PivotSteps.append 24300 mask 59 19406 z102 z103 step102 (PivotSteps.append 24300 mask 60 19346 z103 z104 step103 (PivotSteps.append 24300 mask 60 19286 z104 z105 step104 (PivotSteps.append 24300 mask 60 19226 z105 z106 step105 (PivotSteps.append 24300 mask 60 19166 z106 z107 step106 (PivotSteps.append 24300 mask 60 19106 z107 z108 step107 (PivotSteps.append 24300 mask 61 19045 z108 z109 step108 (PivotSteps.append 24300 mask 61 18984 z109 z110 step109 (PivotSteps.append 24300 mask 61 18923 z110 z111 step110 (PivotSteps.append 24300 mask 61 18862 z111 z112 step111 (PivotSteps.append 24300 mask 61 18801 z112 z113 step112 (PivotSteps.append 24300 mask 62 18739 z113 z114 step113 (PivotSteps.append 24300 mask 62 18677 z114 z115 step114 (PivotSteps.append 24300 mask 62 18615 z115 z116 step115 (PivotSteps.append 24300 mask 62 18553 z116 z117 step116 (PivotSteps.append 24300 mask 62 18491 z117 z118 step117 (PivotSteps.append 24300 mask 63 18428 z118 z119 step118 (PivotSteps.append 24300 mask 63 18365 z119 z120 step119 (PivotSteps.append 24300 mask 63 18302 z120 z121 step120 (PivotSteps.append 24300 mask 63 18239 z121 z122 step121 (PivotSteps.append 24300 mask 63 18176 z122 z123 step122 (PivotSteps.append 24300 mask 64 18112 z123 z124 step123 (PivotSteps.append 24300 mask 64 18048 z124 z125 step124 (PivotSteps.append 24300 mask 64 17984 z125 z126 step125 (PivotSteps.append 24300 mask 64 17920 z126 z127 step126 (PivotSteps.append 24300 mask 65 17855 z127 z128 step127 (PivotSteps.append 24300 mask 65 17790 z128 z129 step128 (PivotSteps.append 24300 mask 65 17725 z129 z130 step129 (PivotSteps.append 24300 mask 65 17660 z130 z131 step130 (PivotSteps.append 24300 mask 66 17594 z131 z132 step131 (PivotSteps.append 24300 mask 66 17528 z132 z133 step132 (PivotSteps.append 24300 mask 66 17462 z133 z134 step133 (PivotSteps.append 24300 mask 66 17396 z134 z135 step134 (PivotSteps.append 24300 mask 67 17329 z135 z136 step135 (PivotSteps.append 24300 mask 67 17262 z136 z137 step136 (PivotSteps.append 24300 mask 67 17195 z137 z138 step137 (PivotSteps.append 24300 mask 67 17128 z138 z139 step138 (PivotSteps.append 24300 mask 68 17060 z139 z140 step139 (PivotSteps.append 24300 mask 68 16992 z140 z141 step140 (PivotSteps.append 24300 mask 68 16924 z141 z142 step141 (PivotSteps.append 24300 mask 68 16856 z142 z143 step142 (PivotSteps.append 24300 mask 69 16787 z143 z144 step143 (PivotSteps.append 24300 mask 69 16718 z144 z145 step144 (PivotSteps.append 24300 mask 69 16649 z145 z146 step145 (PivotSteps.append 24300 mask 70 16579 z146 z147 step146 (PivotSteps.append 24300 mask 70 16509 z147 z148 step147 (PivotSteps.append 24300 mask 70 16439 z148 z149 step148 (PivotSteps.append 24300 mask 70 16369 z149 z150 step149 (PivotSteps.append 24300 mask 71 16298 z150 z151 step150 (PivotSteps.append 24300 mask 71 16227 z151 z152 step151 (PivotSteps.append 24300 mask 71 16156 z152 z153 step152 (PivotSteps.append 24300 mask 72 16084 z153 z154 step153 (PivotSteps.append 24300 mask 72 16012 z154 z155 step154 (PivotSteps.append 24300 mask 72 15940 z155 z156 step155 (PivotSteps.append 24300 mask 73 15867 z156 z157 step156 (PivotSteps.append 24300 mask 73 15794 z157 z158 step157 (PivotSteps.append 24300 mask 73 15721 z158 z159 step158 (PivotSteps.append 24300 mask 74 15647 z159 z160 step159 (PivotSteps.append 24300 mask 74 15573 z160 z161 step160 (PivotSteps.append 24300 mask 74 15499 z161 z162 step161 (PivotSteps.append 24300 mask 75 15424 z162 z163 step162 (PivotSteps.append 24300 mask 75 15349 z163 z164 step163 (PivotSteps.append 24300 mask 75 15274 z164 z165 step164 (PivotSteps.append 24300 mask 76 15198 z165 z166 step165 (PivotSteps.append 24300 mask 76 15122 z166 z167 step166 (PivotSteps.append 24300 mask 77 15045 z167 z168 step167 (PivotSteps.append 24300 mask 77 14968 z168 z169 step168 (PivotSteps.append 24300 mask 77 14891 z169 z170 step169 (PivotSteps.append 24300 mask 78 14813 z170 z171 step170 (PivotSteps.append 24300 mask 78 14735 z171 z172 step171 (PivotSteps.append 24300 mask 79 14656 z172 z173 step172 (PivotSteps.append 24300 mask 79 14577 z173 z174 step173 (PivotSteps.append 24300 mask 80 14497 z174 z175 step174 (PivotSteps.append 24300 mask 80 14417 z175 z176 step175 (PivotSteps.append 24300 mask 80 14337 z176 z177 step176 (PivotSteps.append 24300 mask 81 14256 z177 z178 step177 (PivotSteps.append 24300 mask 81 14175 z178 z179 step178 (PivotSteps.append 24300 mask 82 14093 z179 z180 step179 (PivotSteps.append 24300 mask 82 14011 z180 z181 step180 (PivotSteps.append 24300 mask 83 13928 z181 z182 step181 (PivotSteps.append 24300 mask 83 13845 z182 z183 step182 (PivotSteps.append 24300 mask 84 13761 z183 z184 step183 (PivotSteps.append 24300 mask 84 13677 z184 z185 step184 (PivotSteps.append 24300 mask 85 13592 z185 z186 step185 (PivotSteps.append 24300 mask 85 13507 z186 z187 step186 (PivotSteps.append 24300 mask 86 13421 z187 z188 step187 (PivotSteps.append 24300 mask 86 13335 z188 z189 step188 (PivotSteps.append 24300 mask 87 13248 z189 z190 step189 (PivotSteps.append 24300 mask 88 13160 z190 z191 step190 (PivotSteps.append 24300 mask 88 13072 z191 z192 step191 (PivotSteps.append 24300 mask 89 12983 z192 z193 step192 (PivotSteps.append 24300 mask 89 12894 z193 z194 step193 (PivotSteps.append 24300 mask 90 12804 z194 z195 step194 (PivotSteps.append 24300 mask 91 12713 z195 z196 step195 (PivotSteps.append 24300 mask 91 12622 z196 z197 step196 (PivotSteps.append 24300 mask 92 12530 z197 z198 step197 (PivotSteps.append 24300 mask 93 12437 z198 z199 step198 (PivotSteps.append 24300 mask 93 12344 z199 z200 step199 (PivotSteps.append 24300 mask 94 12250 z200 z201 step200 (PivotSteps.append 24300 mask 95 12155 z201 z202 step201 (PivotSteps.append 24300 mask 95 12060 z202 z203 step202 (PivotSteps.append 24300 mask 96 11964 z203 z204 step203 (PivotSteps.append 24300 mask 97 11867 z204 z205 step204 (PivotSteps.append 24300 mask 98 11769 z205 z206 step205 (PivotSteps.append 24300 mask 99 11670 z206 z207 step206 (PivotSteps.append 24300 mask 99 11571 z207 z208 step207 (PivotSteps.append 24300 mask 100 11471 z208 z209 step208 (PivotSteps.append 24300 mask 101 11370 z209 z210 step209 (PivotSteps.append 24300 mask 102 11268 z210 z211 step210 (PivotSteps.append 24300 mask 103 11165 z211 z212 step211 (PivotSteps.append 24300 mask 104 11061 z212 z213 step212 (PivotSteps.append 24300 mask 105 10956 z213 z214 step213 (PivotSteps.append 24300 mask 106 10850 z214 z215 step214 (PivotSteps.append 24300 mask 107 10743 z215 z216 step215 (PivotSteps.append 24300 mask 108 10635 z216 z217 step216 (PivotSteps.append 24300 mask 109 10526 z217 z218 step217 (PivotSteps.append 24300 mask 110 10416 z218 z219 step218 (PivotSteps.append 24300 mask 111 10305 z219 z220 step219 (PivotSteps.append 24300 mask 113 10192 z220 z221 step220 (PivotSteps.append 24300 mask 114 10078 z221 z222 step221 (PivotSteps.append 24300 mask 115 9963 z222 z223 step222 (PivotSteps.append 24300 mask 117 9846 z223 z224 step223 (PivotSteps.append 24300 mask 118 9728 z224 z225 step224 (PivotSteps.append 24300 mask 119 9609 z225 z226 step225 (PivotSteps.append 24300 mask 121 9488 z226 z227 step226 (PivotSteps.append 24300 mask 122 9366 z227 z228 step227 (PivotSteps.append 24300 mask 124 9242 z228 z229 step228 (PivotSteps.append 24300 mask 126 9116 z229 z230 step229 (PivotSteps.append 24300 mask 127 8989 z230 z231 step230 (PivotSteps.append 24300 mask 129 8860 z231 z232 step231 (PivotSteps.append 24300 mask 131 8729 z232 z233 step232 (PivotSteps.append 24300 mask 133 8596 z233 z234 step233 (PivotSteps.append 24300 mask 135 8461 z234 z235 step234 (PivotSteps.append 24300 mask 137 8324 z235 z236 step235 (PivotSteps.append 24300 mask 140 8184 z236 z237 step236 (PivotSteps.append 24300 mask 142 8042 z237 z238 step237 (PivotSteps.append 24300 mask 145 7897 z238 z239 step238 (PivotSteps.append 24300 mask 147 7750 z239 z240 step239 (PivotSteps.append 24300 mask 150 7600 z240 z241 step240 (PivotSteps.append 24300 mask 153 7447 z241 z242 step241 (PivotSteps.append 24300 mask 156 7291 z242 z243 step242 (PivotSteps.append 24300 mask 159 7132 z243 z244 step243 (PivotSteps.append 24300 mask 163 6969 z244 z245 step244 (PivotSteps.append 24300 mask 167 6802 z245 z246 step245 (PivotSteps.append 24300 mask 171 6631 z246 z247 step246 (PivotSteps.append 24300 mask 175 6456 z247 z248 step247 (PivotSteps.append 24300 mask 180 6276 z248 z249 step248 (PivotSteps.append 24300 mask 185 6091 z249 z250 step249 (PivotSteps.append 24300 mask 191 5900 z250 z251 step250 (PivotSteps.append 24300 mask 197 5703 z251 z252 step251 (PivotSteps.append 24300 mask 204 5499 z252 z253 step252 (PivotSteps.append 24300 mask 212 5287 z253 z254 step253 (PivotSteps.append 24300 mask 220 5067 z254 z255 step254 (PivotSteps.append 24300 mask 230 4837 z255 z256 step255 (PivotSteps.append 24300 mask 241 4596 z256 z257 step256 (PivotSteps.append 24300 mask 253 4343 z257 z258 step257 (PivotSteps.append 24300 mask 268 4075 z258 z259 step258 (PivotSteps.append 24300 mask 286 3789 z259 z260 step259 (PivotSteps.append 24300 mask 307 3482 z260 z261 step260 (PivotSteps.append 24300 mask 334 3148 z261 z262 step261 (PivotSteps.append 24300 mask 370 2778 z262 z263 step262 (PivotSteps.append 24300 mask 419 2359 z263 z264 step263 (PivotSteps.append 24300 mask 494 1865 z264 z265 step264 (PivotSteps.append 24300 mask 625 1240 z265 z266 step265 (PivotSteps.append 24300 mask 940 300 z266 z267 step266 (PivotSteps.append 24300 mask 299 1 z267 z268 step267 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex24300

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness24300 : BoundedSquare 12 45 :=
  LiftTwo.bounded 12 45 Ex24300.P 24785 Ex24300.ops (by decide) (by decide) Ex24300.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness24300
