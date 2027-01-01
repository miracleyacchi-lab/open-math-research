import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
namespace Friedland.Binary.Ex16848
def P : Array Point := #[(6918,47314257503,4668293482),(3156,5459066496,7764324068),(6210,15914284553,48095216787),(7293,53137593913,949439990),(3446,22207050113,1652754538),(332,57664794137,26191039200),(2122,4562081862,36749778616),(7910,11953402980,31309541956),(4189,50918222944,34016796759),(3981,939625288,42040380154),(3318,42164210629,46018024951),(7523,62853437950,26702900642),(6421,38382059935,21834167385),(6799,45535975513,65369994340),(2485,317814272,21470999510),(7929,43484154675,54053142610),(3905,39464395558,26485264207),(2934,42219898464,22299234047),(4780,26283891927,4788941798),(7305,21867962802,59364955031),(7440,68005843990,50907640424),(1790,498414389,60248164626),(4135,2600620613,32323132371),(1141,65260271205,46181371280),(2309,12759024638,5161210307),(1145,7379240572,27904778222),(6192,14943194762,13986473698),(777,54662715474,2753062336),(5066,60391899751,68706765730),(6549,2917774005,16309851481),(2053,28107277086,11267481993),(8088,6960423899,13334282991),(7453,20770043755,27738651330),(4363,13185568074,35912979330),(8051,43258789008,12141814961),(5777,22767885952,64874391283),(6638,10462835178,66985342775),(4931,34621913664,10685455177),(7391,2006313351,28191753532),(1204,6856850543,45691423490),(2541,67428079361,61947339287),(810,14565420361,32303431062),(5979,22592100294,63047192308),(605,51129002808,25287830643),(7364,57854137859,33644770183),(6968,64004909289,34351934595),(5604,11037071856,45677255484),(2705,45946259070,16641705508),(3868,65298168851,40986052868),(4586,3295736040,16884862512),(825,46336891571,21516517696),(2899,56514075742,67455011450),(3557,22170423930,63338049724),(2591,19453943660,57201488721),(5005,39158130997,1382227386),(5247,34022232937,10845253635),(7480,11448689836,20935746178),(1676,30121480781,54127697787),(7919,28695881995,56504183267),(4527,42520597359,40282520205),(3908,38116995916,48509002807),(3627,21120549471,54573457357),(7089,24261984580,6315454704),(4271,57503780573,7730708472),(2134,20004309261,58053044862),(511,35018641187,3932103863),(6595,2967061163,13169893103),(7525,49211538586,560468098),(4495,21814455813,1290415601),(7504,3174050075,59094020055),(116,19517703627,23401511969),(765,13464024997,12291781460),(5896,67697990296,12028680620),(6883,23544268060,46680691776),(3268,19800381875,66403351585),(5819,24367082317,35954553633),(6758,66959732782,61771218490),(6432,46780541309,36635244944),(5474,42321638709,38799093921),(5123,47813054613,43338998381),(10,27102521734,54950435031),(5013,28984526150,53764393541),(4044,46509783260,67002100914),(6784,346703133,47572595809),(7108,15438590346,61960773081),(2730,24475226288,16125962681),(1999,13572439301,35603836379),(5983,43907870791,42525066979),(2665,27694530362,57629186771),(5765,63180472056,34241835122),(7131,41548548100,55170967949),(516,29525914376,29945516167),(1566,25905290585,41263597275),(7513,50988512536,56837755060),(4650,28207078918,55253795363),(1817,46266185346,43037641539),(1955,3045157749,3802141494),(6582,30776339656,11771411875),(7927,17454258796,35658717059),(1168,11602923608,19629145737),(6580,36276860215,5723841995),(4449,33865583104,57954184254),(3670,38259739860,65549823203),(748,54133670673,20723304560),(660,60129839181,29087580771),(8137,30231889040,53189561012),(2622,18579787608,1647890593),(7169,33662823416,43653168958),(4162,51753741709,12607981037),(8176,63663097312,18206158915),(7642,55723665392,58967541574),(4009,14667903515,1434624958),(894,66780565560,4045266936),(2470,47085888678,27837102172),(4516,8497900965,30669952926),(2385,50841453726,59656930313),(5789,64985096067,49830067568),(1023,25833065586,43300226637),(4485,47027948557,11590812802),(2726,23267921235,67904672029),(6673,12899473910,27284947270),(7556,47306020986,38805801711),(4427,3241642982,27772456644),(1665,60044693532,1970884635),(7896,37262113612,30500626543),(4942,6923753410,11932056326),(4483,5112986475,86878932),(4814,45562557710,41224385698),(2357,56687196188,43519623511),(3646,18478736208,5686155974),(751,67381766219,37366557759),(4885,5077601178,24262237018),(6537,57877284808,26607209089),(3154,29733069589,54904357815),(2598,6990656714,33403940602),(4716,17273694903,60606270303),(1984,33989860545,38913094446),(2379,54974827858,33074758996),(1507,56331843555,45588203839),(1552,9691545489,25485973108),(6730,37166787202,7088724056),(1530,46459834705,47113581130),(271,24244835572,41719666867),(5020,56328965697,52812577406),(8039,17843184522,12236926854),(5380,3656046887,64246135459),(2131,181666838,53204533114),(3904,43833301246,61391418694),(566,35475009870,59037693163),(736,65776192477,47062305440),(5561,66000306283,55763270113),(6207,62566797743,34881801962),(1067,3648307527,55235135630),(7183,50879728433,17162006988),(1226,51372975311,51703608344),(7565,45559280034,31748511607),(317,49368440052,53135538557),(6902,62896117194,30882865956),(658,44919621398,53070994500),(7358,23345039706,7009444227),(5729,38102418963,4108125654),(7562,13650644386,64003291360),(6795,40267804847,30236486768),(4429,1249987924,61226418067),(5600,9184602669,64538996093),(3206,22640376500,45183327311),(6864,52989206552,41099644801),(5778,48821758574,16646766184),(4298,21877307191,5281329027),(2258,42002275836,59168941107),(4275,153182032,63929239786),(6649,9747952887,54234389230),(1930,65066246431,49402487050),(6959,19685772920,28019127684),(1763,27319885879,19357875975),(7333,38608762520,8355796830),(5567,17736672781,26395539375),(4832,30558247421,42485138346),(6761,16022468844,61942261085),(7781,4010443246,60490457071),(3436,9912268116,26219764395),(4749,38040682459,4565218811),(2255,7424541406,53322712387),(3692,27069764360,47915329321),(4036,25063538240,4099777543),(5409,27054967522,33463562725),(5253,4761621577,44801174561),(8162,62538288582,1791085174),(5737,32131390339,62262529299),(7512,57282324746,68135608882),(8049,67851353725,48638353406),(6499,24963761516,5379815616),(2928,30598742040,5808956264),(675,47742891091,21996151018),(2657,27907557268,2971151652),(945,17342323665,22958511906),(3985,48683806110,764107586),(4810,63080659211,67990492148),(5163,60798114340,56824537036),(2747,43665026296,5866076985),(6923,28194258651,62691872527),(1560,67886761992,13500332666),(1991,47208131963,12898783664)]
def ops : ℕ := 0x17fff000a00000020003000c00040038008001a002c004800a00180038008000f0026004400a0012002c005400b80180034006400d801d0040007000f801e0047fffc0110027004a00900108029004c00a8016002b005a00a00170033006000c40178034006e00d801c0032006a00e401e803b007800e801f0041007e0108020004300880114024804e008c0120023804b00940130026805000a4013c02a8051fffe0150029805700b0015802c805a00ba017c02f005c00b6018c030006200c20190034806700ca0198037006800d601a8036006f00e201c8038007300ea01b7fff807600e801dc03c807e00f601e003e007a00fa020003f8082010802040418088010a0224045008e010c021c04600900122022c0478092011a025004b0093012a025c04c809f0130026804f00a001380274051009b0142028c0527fff014c029405380a8015202ac05700aa015802b405800af016a02c405900b4016602d805b80bc017402e005c80bd0176030005f00bf0182030806200c50198031c06300c3fffe032806480cd0190032c06700d0019e034806980d401aa035806880d701bc036006d00e001b2037006d80dd01be039407080e301c4039007300e901ce03b807500eb01d003bc07600ed01e003c407980f201e803d807c00f501f603dc07cffff01fa03e807e00ff020003f80808103020804080838105021604200850109020c0444086811302180448087010f022a045008b0110022e046408c011bfffe046808e011d0242048008f811e024a048c09101290248049c094012a025804ac0968126025c04c009b012f026204c80998137026a04d009c8138027804f809d013b027a050009f8141028805080a18145028c051c0a481480295fffc0a6014b029c05340a9014f02a005500a8815802a605580aa815d02b2056c0ad015702bc05700b0016102c605900b2815f02ce05a00b3016202d205ac0b5016e02e3fffc0b8016d02d805c80b7817302ee05d40ba017f02ec05ec0bc017a02f805e40be818202fc06000c08183030806180c28189030e06300c5018b032006440c4018d032406380ca018f032a064c0cb0197033206600ce019d0334066ffff819f035006800d4819e034206880d181a60348069c0d281ac035406b40d701ab036006bc0d881b2036606d40db01ba037006d00db81be037206fc0de01bb0380071bfff81bd038207080e181c40392071c0e281c8039e07280e581cc039a07380e801d103a807480e981d903ac075c0ed01d503b0076c0ee81de03b807800ef81e103c607880f281e603c8079c0f401ea03d207b00f681f003d607cc0f701f103de07c80fa01f503effffc0fb01fe03f407e40fc01fd03f608080fe01ff040808001030201040608201050207040a0824105820d0420083c1060213041c08441097fff0428085810c021a042a086410f821b0438085c10f0222043a08801118227044208901130225045008a8115822c045208b4117022f046208c01190233047008d411b0234046e08e411d023d047608fc11e0240047c090412182450489fffc124024704980908124824a049a0918127024b04a0093c129025104a6095012b025804b2095412b825c04c0096c12d025e04ba099812f826104c40990131826504cffffc135026b04d809a0139026e04da09a4137827104e009cc13a827704e809d813c027904f409ec13e027d04fc09fc140828005080a141410283050c0a1c144028a05160a24146028d051e0a381490290052c0a50148829305300a5414c829a0537fffc14f029c053a0a7c14b82a305400a9415082a905480a8815302a705500aa815602af05560ad015682b8056a0ab815802b105640acc15b82b9056c0aebfff82bc05800af815f82bd05760b0c16102c105880b1816482c505980b1c16502c8059a0b2c16782ce05a00b4416902d305aa0b5016b02d705b20b6816d82dc05ba0b6017102e005c20b7817182df05c80b9817382e505d20ba8175ffff05d00bb817602ef05da0bc417a82f005e40bcc17a02fd05ee0be017b02f905fc0bec17e02fa05fe0c04180030606040c0c184830a060a0c34182030b060e0c23fff830c061c0c3c188831206260c4018a0315062c0c5c18c031a06360c6418f031c063a0c7c1908324064a0c801910323064c0c9c194032c06520cac197032d06540cc4198032f06640ccc19c833406700cd419b033b067a0ce819b833c067c0cfffff834006840d101a3034306820d141a5834a068e0d341a4834806980d381a7835006a40d441aa835306ac0d5c1aa035a06b20d601ad835c06be0d781ae8361fffe0d801b1836206d20d901b4036606ce0d941b5036c06d60db41b9837106dc0dc81bb836f06e00dd81ba838206f00de81bc837b06f80df41ba037e07060dfc1c2038007120e041c38386070a0e201c6038a071a0e2c1c70391071e0e401cb7fff07240e681ca039707260e541cc8398073a0e6c1ce039e073e0e801d083a3074a0e9c1d103a4074c0ea41d583aa07500eb41d703ac075e0ec41d803b20769fffc1da83b3076c0ee81db83bb07700ee41de03be077a0f001e103c1077e0f0c1e283c607880f1c1e483c807940f2c1e603cf079c0f401e683d107a60f481eb83da07aa0f581ea03d807b60f641ee83df07b80f881f183e007bdfffc1f083e407ce0f941f303e807d40fa41f583ec07dc0fc41f803f407ec0fc81f983f507f00fdc1fc83fc07f40fec1fe840407fc0ffc2000403080a1018200840a080ffffc201040908181020207040d081e102c20b84160830104420c8415083a107c20a042108361068211841c08441080212041e084e10942148426085410b02158428085a10b82180431086410d82178433087210d021c043b086a10ebfff843e087810f421f844008821108221844408981118222844908901128226844708961138228844f0a28115022904500a20144822a85110a26145428b05190a361463fff84530a2e147028d051d0a3c148c28f85240a40148429285260a44149c29485280a5a14a8295852e0a6214b029785300a6614d029905350a6c14dc29c053a0a7614e429f053c0a8014f42a105470a8214fc2a305430a8a151022cffff0a9415302a4854b0a9a15202a7854e0aa015502a905510aa615582aa85590abc15602ab855a0ab8156c2af85620ac215902ae85660ad0158c2b005650ad2159c2b5056bfffe15b02b7056d0ae415c02b785710ae615d02bb05750af215fc2bb857b0af415e02be05810b0415f42bf05880b0a16002c185840b0e16182c4858c0b1c16282c6858b0b20163c2c985910b2816482ca85970b3416602cc84570b2c16782cd859c0b3bfffc2cf85a00b4216882d205a30b5016942d485a70b5416982d685ac0b5c16bc2d585b00b6216c82d985b40b6a16d82dd05bb0b6e16f02df05bdfffe16e42df85b80b8017042e205c20b8c170c2e285c90b8e17202e505cb0b9817342e785d30baa17382e905d00bac175c2ea05d80bb417442ef85d90bb617802f105dd0bbc17842ee05e30bcc17942f205e90bd417b42f405e708bbfffc2f585f00be417b02f785ee0be817c42f985f80bea17dc2fb05f90bf417ec2fe85fe0bf8180430186020bfe180030306080c0e1810305060b0c0a183430886090c18183c3070614fffe184030986120c2a185830c06190c36185c30e061a0c3a187c30f06200c46188431206220c4e189831486280c5418b0312862b0c5a18bc31706300c6618c831886360c6e18e031a06390c6a18f031d863a0c7c115831effff0c7e190032106410c86191432206480c921918323864a0c961930326864f0ca6193832806510cac194832a06550cb4195c32c065c0cb2197432f86600cbc196c3317fff0cc6199c33086650ccc19a033606690cd419ac332066d0cdc19bc33806710ce619c833b06740cea19dc33d067c0cf019ec33e867e0cf219fc34086820d061a1034006850d101a1c34506890d161a34343068c0d1c1a3c22c06910d2e1a403497fff0d281a4c34b069c0d2a1a6034c869a0d361a7c34e86a40d3c1a8435386a50d501a8835186a00d521a9835586aa0d601ab835606af0d5a1ac435a06b7fffe1ac835986b80d6a1ae435d06b60d761af035e86be0d801b0c35f86c10d8a1b0836206c80d8c1b1c36486ca0d981b2c36706cd0d9e1b4036886d40da41b5c36a86d30dac1b6036c86da0dba1b6c37006df0db81b98371045cfffe1b7837186e80dc81b8437286ea0dd61b9c37486ed0dde1bd037606f00ddc1bc837886f50de61bdc37c06f90dec1be837d86fe0df81c0037f86fd0e021c0c38207060e11fffc38107050e121c1c385070f0e161c3038687140e241c3838807130e2c1c4438c87150e2e1c6838c071c0e361c7838e87210e501c8039187220e5a1c9c392871f0e481c98395072b0e5e1ca4396072e0e601cc439a873208bdfffc39987360e681cdc39c07390e741cec39e07400e7a1cfc3a1073e0e881d143a1874a0e8c1d1c3a087480e921d2c3a6074e0e9a1d403a787520eaa1d4c3a887570eac1d503ac0759fffe1d683ad875c0eba1d803b107610ebc1d903b2875f0ec61da03b307690ece1da83b6076b0edc1dc03b687710ede1dcc3b907760ef01dd43ba077a0ef81de43bd877d0efc1ddc3bf87800f061e043c107840f0e11803c407850f0dfffc3c5078b0f181e343c4878e0f1e1e443c987920f281e403ca87960f2e1e603cc879a0f421e6c3cf079d0f381e883cf87a00f4a1e8c3d487aa0f481e9ffff87a60f501eb03d687ab0f5c1ebc3d807b10f641ed83d987b40f6e1ed43dc07ba0f781ef43df07b90f8a1eec3e187c20f801f043df87c80f8c1f1c3e207ca0f961f303e687c90f9c1f3c3e807d10fac1f483ea07d30faa1f5c23287d9fffe1f603ee07da0fb61f803f107dd0fbc1f7c3f307e10fc61f943f487e40fce1fa03f507eb0fd81fb43f807f20fe61fb83f787f50fec1fc43fc87f70fe81fe03fd87fc0ffbfffc3ff07fa0ffe200440008021008200c403080510122020405080d1016201c406080e101e204040888121026205840a8814103a207040f08191034206040b8821103e206c413882a104a2090414082910442080413045ffffe20ac416082d104620c0417882e106420d04188837107020cc41b083b107420d441c883c107a210041f0841108621084220846109021144248847107e212c426084a109a21384278851fffe2140429085610a8214c42a885910b8215c42d085810ba216c42f086310c0217c430886210ca2198432086710d021a4437086a10d621c0438886c10da21bc439087410e621e843c087b10ea21dc43b087908c3fffc43e0880110221f443f0883110421fc4420886110a2220443888a1120222c447888c111a2224448888e1128224844b08951134225c44f08991138224c44e8898113e226c4517fff1142228045188a6114e229445688a4115222a045508ac116222b845588af116022c845b08b4116622d445b88ba117022f845c88bd117622f046108bf1182231846188c01188231446408c9118e232c46508cc119c1193fff88d011a4233446788d511a2234c46a08d611ae236046d88dc11b2236846f88dd11c4237847008e711c6239047288e111cc23a047508e911d623b047708ef11e023cc478ffff11ec23d447688f711e423e047a08fc11f623f847c88fa1200241048089061204241448189081212241c485090b12182434488090e121e24444898914122a245848b89191224246848c091f1236247448e091e124c24842330925fffe2490493892c125024ac494892a125c24b44978930126224d04990933126c24dc49a8938127224ec49d093d127825004a0893f128424f84a28943128c25104a4094afffe252c4a6094d129c25244a7895012a625504a8895212b025584ac895512ae256c4ae095d12b4257c4af096112ca25804b1896212c825984b3896912dc25a04b6096d12de28805108a23144425c45120a25144c289c4b80462145e28a45157fff145a28a05160a2e145628cc5188a32146028d851a0a37147028d451e0a3b147428f451f0a40147228fc5210a45148829045218a47149029185250a49fffe29305258a4d149e29385280a5114a429505298a5714aa296452b0a5c14b6296852c0a5f14bc29745310a6114c0298c5320a6514cc29a05360a6a14d229c45358a6d14e8299c5378a7314dc29c053a8a7214ee29d853c097308c629fbfff8a7a14fa29e453f8a7c150029ec5410a8115082a145430a8315102a245450a8715162a345460a8e151e2a405490a9315222a5c54c0a9515282a6454b0a9a15362a73fff8aa0153a2a7854f8aa615422a885560aa8154e2a905548aae154a2aa85518aaf155a2acc5580aab156c2ad05588ab2156e2ae855c8abc15762ad455c0ac015882af455f0abf15862b045610ac5158e2b185640ac912ec11a45657fff15982b2c5688ace15a82b3c5698acd15a02b545690ad615ae2b6056d8ad915b42b705700add15bc2b7c5728ae615c82b845710ae315ce2bb05740ae915dc2ba8576ffff15e02bac5778af315ea2bc857c0af115ec2be457f0af415f62bdc57f8afa15f82c0857e8b0116062c005830b0416102c145838b0a16122c305870b0b161a2c4c5888b1416242c3c58a8b10162c2c6458b8b1d163425c82357fff16302c7058d8b1e163e2c805918b2116442c905940b29164a2c985950b27165c2cac5978b2c165a2cc459c8b3016682cd45990b3316762cfc59b0b3716782ce85a07fff16702cf459f0b4116842d0c5a30b44168e2d145a40b4a16982d2c5a70b53169e2d245a90b5016a22d505ac0b4d16ae2d545ad0b5616ba2d645ae0b5b16bc2d7c5b00b6116cc2d8c5b10b6416ce2da85b40b6516d22db44ba0468fffe2dac5b60b6f16dc2dc05b98b7516e42dc45bb0b7416ee2de45c10b7a16f62df45bc0b7e16f82e005bf8b8117062e1c5c30b8517082e2c5c40b8917142e305c68b8f172c2e4bfff8b8e17202e445ca8b93172e2e505cc0b9917402e7c5d08b9b17342e705d18b9d17442e785d20ba5174c2ea45d50ba717502eac5d60bad17602eb85d78bb217622ed85d98bb5176e2ed05dc8bba17702ef05dd897708d7fffc5df0bbf177a2f045e10bc517802f205e18bc717882f245e30bcd17942f405e58bd2179c2f3c5e60bd317a22f585eb8bd517a82f605ee8bda17bc2f645ee0bdf17b62f805f20be317c22f945f30be217cffffc5f40be917da2fb85f60beb17d42fc05f88bf217e82fe45f78bfa17ee2fcc5ff0bf517ec2fe05fe0bfb17fe2ff46000c01180c301c6010c08180830246050c0b180630146060c0f11fa0fb7fff8c0e1822304c6080c12181a305060a8c161836306460d0c171830307860e0c1f183a30846118c22184030a06120c26184e30a86128c2c185230ac6168c2f186230bbfff8c30186430d06198c36186a30e461c0c3e187430ec61b8c3c187a30fc6200c41188c31106248c42188a310c6240c47189631386260c4a189a31406278c5418a4314c62a8c5118ac315c62c8c5a18b0317062d8c5d18be25d42338c6018c2318ffff8c6518bc31886330c6418ce31a46370c6818d431b06358c6f18da31c46380c7318e831c863a8c7718ec31e463e8c7b18f431f063f8c781904320463f0c80fffe320c6420c85191032186438c89191a32306470c8b191e32406450c921926324464a0c951930325864b8c991934327064d8ca0193a32786508c9f194632906510ca9194c32a06570ca51956329c6550cac195e32c04bc846c12f032b7fff8cb2196632d065b0cb5196232e465c0cba196e330c65e0cbb197a33006620cbf198232f86610cc7198a33206630cc9199433306658ccf19a633386668cd1fffe25e86680cd419ae334866b0cd519b0336466d0cdd19b833806708cde19b6338c66f8ce519ce33886720ce819d433986748cec19d633b46778cee19e033c46790cf519e633d067b8cf619f033e467d0cfc19f633fc67e897d08dbfffc6800cfe1a0634046820d051a1234286810d081a0c342c6878d0e1a1834346880d131a0e344468a0d151a2c34686890d171a32347868c0d1c1a36347c6908d221a3bfffc6918d241a4a349c6930d2c1a5034806978d2b1a5434c46948d2e1a6034d46990d2d1a6634dc69b0d391a6834ec69f8d381a7c34f069d0d3d1a8035086a18d491a8235186a28d441a8e352c6a68d481a9835286a80d4e12f811bffff8d521a9e354c6aa0d571aa235546ac0d5a1ab235586ae0d5e1ab635746b28d5f1ac035846b18d641ac435986b38d6b1ad035a86b60d691adc35b46b78d701ae635c46baffff1ae435d06bd0d761af235dc6bd8d7e1af035f06bf8d7d1b0236006c10d891b08362c6c60d881b0c36346c28d871b1c36286c18d8f1b22364c6c80d921b2836546cb8d981b3236586ce0d9f1b3636686d00d9d1b4225ec2387fff1b4436786d38da31b4836946d58da61b5036a86d80da91b5836b46d70daf1b6636c46da0db61b6436d46dc0db71b7236f86dd0dbc1b7636fc6e00dc21b7a37106e08dc31b8dfffc6e38dc51b9437386e48dc81b9637346e78dcc1ba4374c6e80dd11baa37506eb0dd71bb037646ed0ddd1bb637786f08ddc1bc4377c6f18de01bc837946f58de61bd8379c6f48dea1bd037b46f88dee1be037bc4c00473fffe37c86f98df41bea37dc6fb0df81bf437e46ff0dfc1bf637f47008e001bfe38107018e051c0c38087048e081c14382c7080e071c1c383470a0e111c24384c70b0e171c2a386070c8e1a1c37fffc70e0e1e1c3a387c7100e221c4238907118e261c5038a47128e2c1c4e38a87158e2d1c5e38b87188e341c6a38d871d0e381c6e38ec71e8e3e1c7e38f071c8e401c8439107228e431c82391c723096b08b63927fff8e4d1c9639207270e551c98393c7250e531cac39507290e581ca039647288e5d1cb4397872e0e5b1cc4397c7308e601cc6399c7320e6b1cca39a07330e691cd9fffc7350e6d1cdc39bc7380e731ce839c47390e781cea39e473b0e771cf639f47400e7c1d023a0c7988f301e683cc873f0f331e6a3cd879b8f381e783cec79d0f391e7a3cf87a08f3f1e863d007a10f461e983d147a40e7f12fe11cbfff8e821e923d2c7a38f441e943d387a78f501ea43d547a68f541eb63d647ab0f571eb43d447ae0f581eba3d807b10f611ebe3d8c7b48f641ed63d987af0f651ece3da07420f6dfffe3da87b80f6c1ee23db87b90f731eec3dbc7ba0f781efc3dd47bc8f7b1ef43df07be8f811f083e087c00f7f1f063e1c7c28f881f0c3e287c48f8b1f1a3e307c78f901f223e507c70f921f263e5c7ca8f981d0c25f82370f961f323e687ce7fff1f3c3e747d00fa11f483e7c7d58fa31f4a3e887d48faa1f583e987d38fad1f5c3ebc7d40fb01f683ec47d90fb51f703eec7d98fb61f6e3f007dcffff1f743ef47df0fc31f823f147e10fbc1f8c3f107e38fc81f923f2c7e50fcf1f983f347e98fce1fac3f407ea8fd11fa83f607eb8fda1fb23f6c7ee8fd21fb83f7c7f00fde1fc23f887f38fe41fca3fa07f30fee1fd23a144c084711fd43fc07f67fff1fd63fb47f78ff21fe63fc47fa0ff51ff03fd87fd0ff71ff23ff87fe0fff1ff63ff480110002002400c803100420104028802900920224038805900d201ffffc808100c2024404c80a1016202e405480c10192036407480d101e2038407c8111023204a40808109026204e40908151028205840cc814902e205e40c4818102d206840c881a903b206e40d881c1039207440f074409820901fffc7439040207c40f48219041208a40fc8239042208c412482410442098412c825104d209c4148828905320a8414082b105720aa416082f106020b2416882e105b20bbfffc744906320c2417c832106220ce4198832906820d241a8835906c20da41bc838907020dc41c883b907420ea41d883c107a210241ec83c907c20fa41fc83f1080210442148431089210e42108459088210642288470e8a131411d48487fff211a423084a908f2122424884990962134425084c909d2136427084c109e2140427c85090a22148429885390a3214a42b885410a9215642a885c90ad215842c3fff90af216442c485b90b4216642d485c10b6217a42f085d10c1217e430c86010c2218842f886390c5218c433086590c82192433886510cf21a0433486890d221a6435486c90d421ac436086d10d721b8436c87210de1d1626142437fff21ba438487010e321ca438887310e721d043a487510ed21de43c487610eb21e643b887810f421ea43c887b10f721f043e487d90fa21f843f487f110621fe44088807fff22024414882110722124428884110c22164434887110f2220444488911132228445488b11172230446488f911a2238448088d9123223a448888f1121224a44908931128225444a4895912e225a44bc898912c22603a304c1847a2265fffc8999135226844d889b913d227044ec89e113a227244f88a011422286450489f9144228c45148a3914a229845208a6914e229245488a7915022a8454c8ab1151fffe45548ab915822b245688ad915c22bc457c8b1916022ba45848b2116522c445988b3916822d445ac8b6116e22d245b48b8117122e445d88ba117322f045dc8bd917922ea45e88be117e22fe46048c011822306461074689840907fffc8c3118522fa46208c39189231646308c5118e231a463c8c81191232446508cb1199232a466c8cb9198233a46708cd119f234846788d091a0234446988d391af2347fffc8d491ad235646948d411aa235c46b08d811b2236246d48d991b9236846d88de91b8237446ec8de11be237e47088e011c1238e470c8e211c5238c47208e591c9239847288e811cd239c474c8ea91d123a447588e78e8e1326121c8ea11d8fffe47688ec91d723b8477c8ee91de23c247808f191e223d047948f211e623ce47a88f491eb23d847b48f711ef23e047c48f911f323ec47d08fa91f723f24803fff91fc23f447e08fd91fe23fa48049011203240a481c90312042410482c906120924224828906920f241c484890812152428486090992162434487890b92192436487490e121f244248809121222244a489c91312281d202654242ffff245248c0915922a245848b8916922f246a48c49199234246448d891b9238247448e491d923c247a490091f1241247e490892192492488491492512482498492c923124d24a2493c9277fff24a6494892a125024aa495c92d125624b0497092d925d24bc4964930126224be4984932126524c6499c933126824d849a4936926e24d449c0937927124e449dc939927424ea49e493c127a24f83a484c38477fffe49fc93b127b24fa49f89401283250a4a049421282250c4a1c9459288251a4a30944928a251c4a44949129025264a5894d929d252e4a5494c129c25284a64950129efffe4a8494d12a4253e4a8895292a3254c4a9c95412a925564ac095712aa25584ac895692b4255e4adc95892b9256a4ad895c12ba25784af896012bd25844aec96492bf25824b0c96292c425944b1896412cb258e4b3c74789900903fffc96612ce259a4b4096912d325aa4b5096b12d125b44b7096c12db25b24b7496f12df25c24b8c97012e225ca4b9097312e825d64ba497512ec25ce4bc097712ed25dffffc97a12f225e24bcc97b12f525f04be497b92fd25f84bfc97d130126084bf8981930726044c009859308260c4c14985130926184c34987130f26224c489881319262e4c4c98a931626344c7098c131d263c4c509900e97132c1223fff932326424c989911328264a4c90994932726544cb0995932d265e4cc49991330265c4cd099b933626764cd499d133926704cf4999934526884cf099f134726924d1bfff934a26904d2c9a6134e26a24d349a7935026a64d489aa935426ac4d5c9ac135926b44d709ae935e26be4d6c9b0136126c64d889b5144026d0510ca211444288a511ca24144128965124a251446289a5130a27936d1d2226442417fff28a05138a29145428a2514ca2a945628b25160a2b945d28b4516ca2e145e28c45180a2f946128c85194a33946828cc51a4a31946a28da51aca37146f28d851c0a3d7fff28ea51c4a39947628e851e0a39147728f65208a3e947928f85204a3f94872900520ca42948628fc5210a44148c29145224a45948d291e5238a49149329205244a4a1497292a5258a4c149929365268a5014a126e03a4c4c90474fffe123c74a149d293c5270a52949f2944528ca5394a8294c52a8a5494a4295652b4a5714af297252b0a5814b1296452dca5994b5296852d8a5c14ba297652f0a5e94c0fffe530c2460ea0297e52f8a6094c529845310a6414c7298c5328a6494cb299e5334a6894cc29a45350a6b14d0299c534ca6a94d929b45360a7094d729bc5370a6e94e929c8536ca6f94e029ca5398a7394e229d44d9474d09980913fffca7194e81c1853b4a7a14f229d653b0a7814ee29e253bca7994f529ee53d8a7c94f829fa53e8a7d94fe29fe5400a7e15022a065414a8095062a105424a8715042a0e542874a950c2a165440a8695132a1ffffca8895142a2c5448a8a95182a2e5474a8d151b2a325488a8e151f2a3c548ca9015212a505494a9495242a5454aca93152d2a5854b8a9815272a6254bca9915332a6c54e098d8e0f11fe0fbffff95342a6a54dca9c953b2a7454f4a9e15432a7c54fcaa015422a885504aa295462a90551caa4954c2a9a5538aa9154a2a9e552caa995512aa05558aaa15552ab25568aac155b2aae5573fff95612abe5578aae95602ac45590ab195662aca559cab415692ad455b0ab7156b2ade55ccab695712ae055c8abb15742aee55d4abf95782af255ecabd157c2afc5610abe95812b00560cac293691d2c261823b15822b0ffffcac415862b145624ac6958b2b185640ac995912b1c563cac915942b2c5664aca95982b2e566cacd15a02b385678acf95a32b3a5684ad115a42b4a56a0ad315a7fffe56a8ad495ab2b5856b8ad915af2b6856c0adb95b32b5a56e4ada95b82b6c56c4add15c02b7656f8ade15bd2b8656fcae115c62b8e5728ae215c12b8a5720ae595cf2b925730ae695d02b9c5744ae915d326dc3a8c4cd048afffe5754aeb15d726d85760aea15d92bbc5768aef95db2bb85784af115dd2bc85780af195e52bce57a4af315e82bd457acaf615ed2be057bcaf895ee2be457d0af995f7fffe4dacafa95f62bf057e4aff15fb2c045800afd15fd2bf857fcb0096042c0a581cb0316092c065820b05160b2c1c5834b06160f2c205844b0a16122c265858b0c16152c34585cb0e96192c3e5870b0d961e2c404dbc75089940909fffcb1096222c4a588cb1316272c4858a0b14962b2c5a58b0b1796302c5458b8b1896322c6658d8b1a96342c7658dcb1c163f2c7858e4b1d163e2c7a5900b2116412c865913fff96472c8a592cb2416462c985934b2516492c9e5938b2816522ca25954b2b96542ca65964b2b165a2cbc5970b2c165b2cba5984b3116602cc65994b3416692cbe5998b33966a2cd659b0b32166d2cdc59bc9b90ea4132e122ffff96702ce259c8b3996752cec59dcb3c16792ce859f0b3d167b2cfa59fcb40167e2d085a08b4396812d0a5a0cb4416862d165a24b45168d2d1e5a50b4c168e2d185a47fff96902d245a64b4996962d3a5a68b4b969e2d2a5a6cb4e169f2d405a84b5216a52d445abcb5196a62d505aa4b5396aa2d5a5ab0b5716b02d565ac8b5896b52d665ad0b5b16b92d705ae8b5b96bc2d765af4b5f13731d44266424816c22d825b23fff96bf2d805b0cb6216c52d8c5b1cb6496ca2d9e5b30b6596ce2da45b34b6816d32da25b54b6a16dd2db45b58b6b96de2db05b64b7016e22db85b7cb6dffff2dc65b98b7396e12dc85b94b7416e92dd65bb0b7516ee2dda5bc0b7896f32dde5bd8b7a16f22dee5bd4b7d16f82df85bfcb7c97002df65bf4b7f17032e025c10b8297082e045c24b8397062e185c28b85970d26e23a944cd849126ebfffcb8797112e1c5c40b8a17122e265c54b8b17172e305c64b8e17202e345c74b8f17242e3e5c6cb9117212e4a5ca0b9397232e4c5cb0b94972a2e565cbcb9717322e684ddffff97302e625cb4b9b17332e705cdcb9a973a2e725cf8b9e173b2e7a5d00ba097442e8a5cfcba117432e8c5d24ba417472e9a5d28ba5974c2e9e5d44ba817522e9c5d4cbaa17552eae5d58bac17592eb84dd0753099c091dfffcbad975d2eb45d7cbb017612ebc5d8cbb117662ed05d94bb3976a2ec85da4bb5976c2edc5db4bb797732ee85dd4bbb17712ee05ddcbbc17722ef45de4bbd977c2efdfffcbc017812efa5e10bc1177f2f065e1cbc717862f0a5e28bc597882f125e30bc8978d2f1e5e40bc997942f245e54bcb17972f325e68bce179d2f305e6cbcf179f2f405e84bd117a72f465e94bd217a62f505eb09bc8ea8133c1250bd57fff2f525eb4bd597af2f5c5ec4bd917b02f665ed4bda17b62f725edcbdf17b82f745ef4bde17c02f765f0cbdf97c12f845f10be297c62f965f24be417ca2f8e5f3ffff97cc2f9c5f34be897d22fa05f54be997d42fae5f58bec17d92fb45f70bee97db2fbc5f80bef97e12fc45f8cbf297e62fd25f90bf397e82fd45facbf617ed2fdc5fbcbf817f12fe65fdcbf917f52fe85fe4bfe13781d4e267c2497fff2ff05fd89bd17fd2ff65fe8bff97fe3004600cc00980030086014c031808300e6028c06180d301c6024c08180b3022603cc09981730246058c0a98183028606cc0d1819fffe4decc0e981c30406078c119822303e6090c109826304a60a4c15182c305c609cc189828306860bcc159830306660d4c191837307860e0c1c9836307460fcc1d9840307a6110c1f18413084610cc22984b26ec3aa84ce848dfffe6118c24184730926138c25184c309e6134c2a185a30aa6164c2c185630b6615cc2e985c30c06178c30986430be6194c34986630ce618cc31186b30d861b8c35186f30d1fffcc36987030e261c8c39987630e861e8c3a9879310461e0c3d987d30f861fcc3f18803102620cc421887310a6218c44988d31106238c45988f31146230c48189431266244c4a9892312c6278c4c989c312e4df075589a0092e6277fff98a23148627cc5018a131466294c5318a7315862a4c579952315a62acc5519503150654cca8995532a8655ccac195632ba6564cad195b32b86578caf996132c06588c581963fffe6590cb2996a32ce65a0cb3196b32de65b8cb4996c32e065b4cb9997132e465d0cbb197532ee65e4cbc198232f665f0cc0197d33026610cbd197e330665fccc299863310661ccc4998a331862b89be8eaf1342124ffff998d331c3ab0cc5999133246654cc8198f33266650ccb19973332666cccd199c333e6660ccf199d33406688cd099a333486694cd319a83354669ccd599a9335a66b0cda7fff33623ac0cd719af336066cccda99b2336c66dccdc99b8337466eccde19be337e66f4ce099c23380670cce219c633926714ce399c833986728ce699cb339c673cce819d133a66758cea19d233ae6760c58937f1d52269024b19dafffe62d4cea99d933be676ccf019dc33c26778cf119e533ba679ccf199e433cc67a4cf419ea33d867accf699ee33de67c0cf899f433e667dccf919f533f267d8cff7fff33f067e8cff98b4340867f4cfd9a0133f86800d049a0834066808d051a05340e6818d061a0b341e6838d069a1034226848d099a14342c6854d0b9a1834326870d0d1a1e34366890d0e9a203442689cd1118b226fc3ab84d30498343ffffcd129a2834466898d149a2a345868acd171a30345e68b4d191a33346868c4d1a9a37347468d8d1c1a39347668f4d1e1a40347c6904d211a44347e690cd249a45348e6920d257fff34966918d279a4c349c6934d281a5334a26948d2a1a5834aa6958d2b9a5934c26968d2e9a5b34b86978d311a6034c8697cd319a6734ca6998d341a6934d469acd361a6d34e269c0d371a7231664e0075689a2092bfffc4d1982d34ea69bcd3a1a7634f269f0d3c1a7734f469fcd3d9a7334fa6a10d3f1a8035026a0cd411a87350a6a28d431a8b35106a40d461a8d351c6a24d479a913527fffcd4909a735286a58d4a9a98352e62dcd4c9a9b35346a7cd4e1a9d353c6a84d501aa335446a94d521aa6354e6aa0d561aa935546aacd581aae355a6accd589ab5355e6adcd591ab435726ae0d5b1aba357c630c9c08eb1134a1294c5b1abb3579fffcd5e9abf35846b04d601ac535886b0cd639ac8358c6b24d651acb35986b44d681acd359e6b4cd691ace35ae6b54d6c9ad435b06b6cd6b1ada35bc6b70d6fffff35ba6b84c5d1ae235c06b90d739ae335d26b94d751ae835d66b98d761aed35dc6bc4d7a9aef35e06bc8d799af935e86bd8d7d1af735f66be0d7e1afe35fa6bfcd811b0036026c0cd821b05360e6c20c6093821d6626a02527fff36186c18d859b0e36126c34d851b1936206c3cd889b12362a6c4cd8b1b1736286c60d8d9b1e36346c70d909b20363a6c7cd919b2236486c9cd929b2636506ca4d95ffff36586cb4d951b2f36606cb8d9a1b3136666cc8d9a9b3636706cdcd9c9b3c36746cecd9f1b3d36806d08d9f9b4336886d04da31b4736946d24da29b4836966d30da79b4d369c6d40da89b5236a66d50dab18c2270a3ad44d48499fffe6d54dab9b5836c86d64dad9b5a36ba6d70daf1b6036c26d88daf9b6336d06d94db31b6a36ce6da4db59b6d36de6dc4db61b6e36e06dc8dba9b7736ec6dccdbc1b74fffe6dfcdbd9b7936f46df8dc01b8336f86e10dbe9b82370e6e14dc09b8637126e20dc51b8b37226e34dc71b8f37186e40dc91b9337286e58dca9b9737306e68dcc9b9c37366e7cdcf1b9d37406e8cdd09ba231804e1076309b4094c6e90dd30eb2374a6ebc9c19ba737526eabfff9bad37506eacdd71bac37666ec0ddc9bb637646ed4ddc1bb437626ef0ddb9bba37886eecddf1bc037906ef4de19bc5377e3ad89c39bc1fffe6f08de31bc737926f2cde51bce37986f34de89bcf37a06f48de99bd437aa6f5cdec1bd637b66f64ded1bdc37bc6f7cdf19be037c26f88df31bdd37c86f94df39be837d86fa8df49beb37da63149c60eb413541268df71beffffe6fc49c69bf237e86fccdf81bf537ee6fd8dfc1bf937f66fe8dfe1bfd38007004e021c0537fc7008e031c03380e7020dff9c0d3812702ce051c0c381c703c9c79c103823fffce0a1c153824705ce099c1638327060e0d9c1a383c7074e0e1c2038427088e119c2538487098e149c1f385870a0e139c2a385c70ace179c2d386270c0e191c33386870d8e1b9c39386a70e0c6513901d6e26b024e1c3afffe70ece1e1c3d387c70fce209c4038847114e221c43388c711ce241c493894712ce261c4f38a27134e271c5038a47150e299c5838aa7168e2c9c5b38ac7170e2bffff38ba7178e301c5f38d07188e319c6138cc7190e329c6738d471c0e359c6938d871b8e369c6f38e671c4e3a1c7838ea71c8e3b1c7938ee71e8e3e9c7e38f871ece3f9c813900720ce411c8539087228e4418c6271c3ae04d5849b2722722ce439c8c390dfffce449c8d391c723ce489c9039267254e4a1c92392c725ce4c1c993934726ce509c9c393a7278e501c9f394a7288e531ca33948729ce551ca8fffe4e50e549cab395872b4e571cb1395e72c0e591cb3396872dce5a9cb6397072e8e5d9cb9397872f4e601cbe397e7308e609cc3398a7318e621cc83992731ce651ccf39ac732ce661ccd39a07338e6a1cd5318e4e4875d09ad093a734bfff9cd739a27360e6c9cda39a6736ce6e1cdd39c47384e6f1ce539ce7398e6f9ce039c673a4e721ce839d473b0e759cf239da73b8e781cef39e273dce799cf639ea73e4e7e1cfd39e9fffce7d1cfb39fc73e0e7f9d033a007414e809d073a047418e851d043a10742ce869d0c3a1c7424e881d113a1e7448e899d173a287460e8b1d193a347470e8d9d153a3c747ce8e9d213a4062f09c98e9c131811f3fff9d243a4c7488e919d253a4e74a0e949d2d3a5674b8e961d2a3a5e74c8e989d303a6a74cce9b9d383a6c74e4e9a1d3a3a7674f8e9e1d3d3a7e7504ea01d423a86751ffff9d443a8c7520ea29d493a94752cea61d4e3a9e7548ea89d503aaa7534eab1d533aae7550eac1d593ab4756ceae1d5e3aca757ceb09d643ace7598eb41d6b3ad475b0eb49d6d3adc75d0eb81d6f3ae275c8c62139c1d7226d42539d73fffe75d4ebb1d783aee75f0ebc9d7a3af675f4ec31d7e3afe7614ec01d833b127604ec21d8a3b107630ec69d8b3b1e7648ec71d903b2e7644ecb1d933b2a7660ecc9d9a3b29fffcece1d9d3b40766cecf1d9f3b427688ed19da43b4e76a4ed31da53b5076aced69daf3b5c76b0ed99db13b6876c0eda9db23cc27988f319e643cca7980f331e673cd079a4f351e6b3cdc79b4edb98c9272c3aec4db04a9fffe79bc9cc9e6c3ce879c0f389db93ce479ccf3b9e753cf079d8f3c9e7a3cf679f8f3e1e7d3d0079fcf409e843d067a24f429e873d0c7a48f441e8a3d1a7a2cf461e8e3b71fffcf4a1e8f272e7a5cf4c1e913d207a4cf4a9e963d347a64f4e9e9f3d367a80f511e9c3d467a78f509ea43d4a7a9cf541ea93d547ab0f559eae3d5a7abcf581eb33d647ac4f5b1eb43d6a7adcf5c9db631904e5476389b7095076e8edeffff3d747ae09cc1ebb3d787b08f5e9ebe3d807b10f5f9ec63d8e7b0cf649ec13d8a7b34f641ecb3d987b3cf671ed13da47b40f6b1ed33dae7b60f6c9ed43db5fffc9cd1dbc3b7e7b78f6d9edc3daa7b74f701ee73dbe7b8cf709ee43dc47ba0f729ee63dd27ba8f759eec3dde7bc4f7b9ef03dda7bccf7a1ef53de47bd8f7d9efa3df07be4f7e1f003dfc7bf4f7f9f023b7c632c9cd8ec4137412abfff9f043e027c14f819f063e0e7c20f849f0b3e147c34f879f0c3e1c7c40f899f113e2a7c50f8b9f183e327c58f8d9f1a3e387c74f8f9f1e3e407c84f921f223e467ca8f937fff3e527cacf939f253e507cb0f969f2f3e5c7cc4f991f303e667d00f9a9f343e707cdcf9d9f393e747cf4f9e1f3f3e7c7d04fa11f433e887d18fa29f473e907d2cfa71f4a3e927d30fa79f503ea27740c6713861d9026e4255ffff273e6330fa69dd13ea47d50fab9f583ea67d54fab1f5b3eb87d74fac9f5e3ebe7d88fb01f643ed47d8cfb09f6b3eca7d98fb39f683ed27db4fb61f6f3edc7dc4fb9ffff273a7dc8c681dbb3eea7de4fb81f743eec7de0fbb9f7a3efa7decfbf9f803f047df0fc19f813f0a7e1cfc59f843f0c7e20fc81f8a3f127e34fc71f8c3f247e4cfc79f913f287e54fcb9f993f307e58ee918cd273c3b284dc04adfffe7e6cfce9f9c3f3c7e68fd09fa03f3e7e8cfd21fa53f4e7e98fd51fac3f527ebcfd69fa83f567ec4fd71fb03f647ee0fd99fbc3f6c7eecfda1fb53f727edcfde9fbafffe7f00fdf1fc13f867f10fdf9fc83f927f28fe11fcb3fa47f1cfe29fcc3fa27f4cfe71fcd3f9e7f50fea9fd03fac7f5cfee9fd83fb27f6cfed1fdc3fbe7f78ff09fe33fc07f88ff31fe43fd67f9cff69dd431a64e8476589bb09584ecbfff9fe83fca7fa4eea9fec3fde7fc4ff91fee3fe07fd4ff99ff63fe87fe8ffc1ff73ff67fe4fff1ffc3ffa8000fffa003400880090032001400a801d004200a40124e88eeba00bfffe803d0062011401a804900a20134020805500ba01640308065010201e4034808500da01d4044807d011a02b404a8071013202740548091014202c405280b5017202f406080cd018a0353ba663489d80ebc135c127901b7fff31a280d101c2037407280ed01e203d407c80fd01d204040828109021a047408a8119024204440968129024a04c409a8139027a05040a28149029a05440aa815ffffa05840b6817902d205940c0614502e205f40ba8185032206240ca819d031a06840cc81b5035206e40d281ad037a06c40e081cd038a07440ea81dd039207640f081e503fa07b40fa821d040208240fc7768c6a13b41d8a26f4257208140f88211041ffff410a8219044a08a411c8245044208d4118822d047a0904126825104ba092412c826904c209b412a827504e209941428289050209f414882950547fff414c828d053a0a9415882ad05520ad415e82c1058a0b5415c82c9059a0b6417682d105ba0ba417882f905ea0c4417282e105fa0c141808315061a0c6418e8321068a0c94196833906520cc419a8340ef018cf27623b304de04b03bb2833d06920d341a9fffd06d20d641aa835d06da0dd41b8836106f20d941c2837d07020e241c68395073a0eb41c883a107520ed41d883b9078a0f041e483bd079a0f441d283d7fffa0f641f083e8ec120f941ee83ed07e20fd41fe8401080a1054204840d083a0fe42108411083210b42128431086a10e4220843d08921114238844d08a2115422e845908c21194234847d08f1dd631aa4ed476489be0963fffd090211b4242848d08ea12242488495093a12942508499095212b425884bd098a12d426484c1099a138426884d509b2137427284e909e2140427684f509f213f4283fffd0a22142428e85150a1a149429885190a4214d4294852d0a7214f42a085450aaa15342a8855d0ab215c42b685610aca15a42ba85790b0216742c485850b1a16442ca85a50b3216a42d0857d0b5a16f3bb6635c9db0ece137e12bceec7fff42da85c10b7217242d885dd0b8a17342ea85d10be217b42f085e50bd217d430885f90bfa183430286010c12187430c86150c4a188431686290c6218e43248637fff9ddc431e86450ca2190432a86590c9a198433686750cca19c432e867d0d0219e434886850d1a1a2434a86990d3a1a9435486b10d7a1ab435086b50d721b1436686c90da21b0436c86d50dba1bb43727774c6c93b71da2270025921b831b5fffd0de21c2437486f50dfa1c0438887050e1a1c5438e87210e321c9439687290e621cd439c87410e921cf43a887450e9a1d643b0875d0eaa1da43b2876d0ef7fff31ac87710eea1e143c087910efa1e343ca87990f3a1e843d887b50f521ee43d687a50f9a1f043e287d10f7a1f243f287d50fb21f743f087e90fda1fd43f887fd0ff22004402881d1012204440a8820eef98d827703b344e204b4fffe8825105220344168849106a210441c8831107a2134428884510ba215442c887510ca21a4430886d10e221f443c8881110a22244468891113222844568895113a22c4453fffd116a230446288c9117a236446a88b911a2233446e88e911ca238447688f511f223f448488f1120224344828911122a24644948931123a24b449a8921128225744a28949129a25444aa896512d1dde31b84ecc76789c30966771d12b225844ba8973fffa25b44bc8989130226144be898d132226644ec899513a227544f689dd13c227944f889fd13ea27e45028a09140227a45088a151b92286450e8a23fffa283451277011b8a37546e08dcd1ba237746f08dd91bda37946f88dfd1bf238046fa8e091bd2383470a8e051c32384470e8e251c5a38a47108e391c6238d47228e3d1c8239247268e511cb228c3bc2636c9dc8ed8139012e3fffa39545148e651cea39747308e851cd239f47368e711d0239e47448e8d1d2a3a847488e9d1d723a9474c8ea91d5a3ad47608ebd1d923b347688ec51db23b547588edd1dcffff47708a351de23ba47768f091e0a3c0477a8ef91dfa3c447868f151e3a3c647908f291e623c947a28f2d1e7a3d0479a8f4d1e723d247a88f551eb23da47b08f6d1eca3d747ba8f851ee23de45167788c7213bb1da0272425ca3dffffe8a411f1229247c88f951f3a3e047c68f991f6a3e947d08fc11f523ef47d68fc51f623ee47e48fcd1faa3f447ec8fdd1fc23f947f48ff520023fb47f890051ff7fff47fe8a3914c240248069011203240548129021203a40a4818903d207240b48229041206a41548249051209a418482e905920ca41b483e906920e241d483c9081211242548469091213a42848528a64ef198e527743b484e084b54843fffcc6ea426485e90b9216a42a485690b12182433486490c521a2435486c90dd21c243a487290ed21e243e487a90fd221244148809111222a44648869125223a44bfffe9120c73245348989135227a44a489c9149228245148a8915922aa45848b4916522da45748b8917922ea45f48c09189230a46348c89199232a46748d091a5236246d48d491d1237246b48de91c114d1de431ce4ef076b09c2096dfffd238a29b48e691c923b247848ea91e523ea47a48ee91f123da47f48fc9201240a482490a921124324834912921d244248b49189229246a48f492092512472491492bfffd14e249749249259249a4984938926924ea499493c927d250249b4942929525124a3494892a1257a4a6494e92a9255a4a9495892b525724b0496492cd258a4b7496a92d125ca4b6497492f125da29e3bce63a09de8ed5138e12dffffa29d497092fd25ea4be498a930526024c44986932926324c94984931d26424cf499a932d26624d049aa9339268a4d649a8934926ba4d349b0936526d24dc49b6937926effff453e938926fa4e049c29395271a4e449cc939d274a4ea49d693a127624ed49de93b9278a4f049e893c9279a4f649ea93dd27e24f849f693e527ea4fa49fc93fd280a5024a0694192822500454477a8c7613be1da8271426422a34a0a271bfffa2a04a0e7795284a5084a149431285a50d4a1c943d28825114a249451289a5154a2e945928ca5184a36946928ea51c4a3c947d290a5274a4094892927fff13b08a992931dc14a4694ad15225304a4a94a5294252a4a5a94b1297252f4a6894c5299a5374a6494d529c25394a6c94e929da53f4a7894f52a0253e4a8295092a1a5444a8c95152a425474a928a9cef598ea27803b4c4e604bc3bcdfffd2a5254d4a9695312a8a54e4a9e95492aaa5534aa095512ab25594aba955d2ad25584ab8956d2b0255f4abc95952b425694ac695852b3a5644acc95892b5256f4ad695c7fff9de84adc95b52b625704aea95d92b925774ae695f92bc25834af295d12c0a57b4af895e92bea5824afe96012c325854b0e96112c4258a4b12962d2c7258c4b1a963d2c925934b2a96451509de931d64efc76b89ca0975fffc9e118ee31d296412cb25984b28965d2cd259b4b3896652cea59e4b42968d2cfa5a44b4096892d2a5a74b5696992d4a5ad4b5e96a12d525b04b5896b92d8a5b34b644f0ffff98ef4b6a96d0c4da5b74b7296d92dc25bc4b7a97012dda5c14b7496fd2e125be4b8697152e225c64b8e97292e4a5c84b9697312e7a5cd4ba097392e8a5d24ba697552ea25d84bac975d2ed22ab3bdc63c89e20eda13b8133115425defffe77d1152a5dc4bb697652eea5e14bc697812efa5e44bc497952f325e74bd497a52f7a5e84bd897ad2f6a5ee4be097cd2f925f54bec97d12fba5fa4bf697c52fc7fff455297f4ee126014bf28abd2fe25ff4c04980130226064c0698252ff26054c189829303a60e4c10983530826154c16983d30926174c22986130ca6144c38985930d26134c36987530f261f455877d4c7893c11db82764264a2ae4c5098893107fff4c42988d31226254c4e9899315262c4c5c98a5317a62b4c6698b531a26314c6498c131aa6374c6c98e531c263b4c7498fd31f26404c7898f532126434c908aa9322ffff4c88990532326474c94992d326264e4c9a9925327a6514ca6994932826554ca8995932ca6584cae996d32d265c4cbc997533026634cc2997d33226654cd49989333a6664cd68ac4ee198b827403a604c40478fffe99a5334266c4cdc99b5337a6704ce499c5339a6754cec99e133ba6794cf499d133da67c4cfa99f9340267f4d089a05341a6864d0a9a1d34126884d129a29346268dfffe9a2d347a68e4d249a5134aa6904d269a4534b26984d369a7534ba6994d3c9a8134d269f4d429a89351a6a44d4a9a7135326a74d509aa535526ab4d609ab1356a6b24d5c9acd35b26b44d769ae11569df731da4f1c77609dd099bfffd35aa6b14d7a9abd35ba6b94d749b0135e26be4d7e9b05361a6c74d849b11362a6c64d909b2936726cb4d929b31367a6d34d9a9b4536826d24da89b5536da6d74dac9b7bfffa6e24db09b6536d26df4db89b8d36ea6e04dc29b91372a6e94dd49b9d37426e64dd69bb137826ed4dde9bb9378a6f24de69bd937aa6f74df29bd137c26fb4df89bf537d26fe4e069bfd38022b03bf063c09d18ed913b6132ffff9ded44d09c109e2a2693aba9c0913627084e0c9c15383a7094e029c29385a70e4e209c35387a70c4e269c51388a7154e2c9c6d38c271c4e329c7538fa71a4e3c9c83fff9dec45788ac89d2a2b34e487711390a7224e469c99393a72a4e4a9cad39427294e5c9cb5396272f4e609cc539927334e689cd539ba7394e709ce939e27364e7a9ced3a1273e4e809d1d39fa74b457c77ecc7a93ca1dd627782677fff4e829d113a1a7454e8c9d293a4274d4ea09d253a727524e989d4d3a8a7544e9e9d553aba7564eb09d6d3aca75a4ec49d713afa75d4ebc9d813b0a7634ec89d953b32767fffe9da13b5a76c4ed49da53b7276d4ee49dc13b8a7744ee69dbd3bca7754ef89de93bb27774efa9ded3c227874f0a9e213c3278a4f129e2d3c7278f4f1a9e313c8a7904f2e9e493c9a7944f2c8af4efb18f627123bb44ef84cf4f2bfffd15fa7984f349e6d3cca79c4f3e9e793cea7a84f429ea53d527a34f5a9eb13d727ab4f609ebd3d9a7b14f709ec93da27b64f6a9efd3dba7ba4f729eed3de27bd4581fffd3e027c14f7c9f093e7a7c44f869f193e4a7cc4fa29f493e727cd4fa69f553e827d74fac9f513ec27db5102a20144128845106a219442a8875112a231445288f5110a22d446a894511c9f691609dfc32144e9077489da0995fffd3f098f34584a2413ee28915124a255449a896512ea26144ca89a5136a271450289e5146a29544ea8a45142a2a145328a75152a2a9455a8ac515aa2b9457a8b05165fffd16198f44fb2a2c53eea8b3516aa2d145ca8b65178a2dd45c28bb5174a2f545f28bf5180a32946128c1518ea31546228c9519aa33946428cb51a0a331467a8d251a2a351469a8d551aca35d3f022c43bf263e89e58ee813c01340c7bffff51b2a360efea8db51b4a37146f28e051baa37d471a8e151c4a39547228e651e0a3a1474a8eb51d8a3b9476a8f151dea3c9479a8f451eea3e147b28f951f8a3f7fff990851f4a408efd28fb51fca3fd480a8f5520ea4014842903520ca411485290c520aa425486a9105226a43d488a914522ca44948aa9175232a46d48c291e5234a47148fa9205242a48d48ea7de458a77fcc7c13c61de0279026a7fff52489f7d493292252548b1d3f129255256a49d496a9285258a4c149729335252a4d9498a934527ca4ed49ba9355270a4e949fa9395282a4f149ea9405286a5154a127e4fffe89253f2a946529aa5114a3a9485298a5254a5a950529ca53d4a5295552a2a5494aba95952a8a5614ada95a52b8a5754b0295e52bea5854b1296352c8a5ad4b2a96652d8a5a94b429674fe08b18eff190926c83ba84f084d1fffe3bb9165296e52d2a5b54b8a97052e4a5d54b7a97452e6a5e14bb297f52f2a5ed4be297d5300a6094c2a97e530ea60d4c229815312a6294c329885318a62d4c6a98ffffe3bbd4c729914596a6414c9a994532ca6614c92997532aa6654cd299d533ea6894ce29a05342a6914d1a9a5535ea6994d429a95354a6b94d3a9ac5356a6b54d829b15366a6c94da29b5536c9f8d1641e0132184f6477989e309a7fffd4dc29b75372a6ed4dd29bd537ca6f14e229c15380a70d4e329c8538aa71d4e4a9ca5396a7314e6a9ce539ea7414e929d153a6a75d4ea29d653b6a7554ee29e053b0a7654eeffff53b4a77d4ef29e753c2a7894f2a9e453d2a7ad4f429ec53daa7a94f729f353e0a7c54f929ef53eaa7dd4fb29fb53e8a7e14fca9fa53faa8054fe29ff53fca8015012a055406a8113f922c93c0063e49e40edb139612ed3f8aa06fffea8315042a0b541278095082a0d541ea849508aa0e5426a85150b2a18542ea85550daa1a5432a87150eaa1e543ea8895102a235442a8995122a255452a8a8f037fff54509fcd513aa2c545ea8b55182a315464a8cd51a2a35546ea8e551b2a3b5470a8f551faa3c5474a8f9520aa405486a9115252a455484a9195242a475492a939529aa4b5498a93552827f64598780cc8793d41de427882697fff4feaa9451672a544fe8a95552c2a5754aca96d52caa5a54b8a97952faa6054baa9855312a6454caa999534aa6354cea9b15342a6a54daa9ad537aa6e54e0a9c953a27f945c3fffd53c2a714ff0a9f953aaa7954eea9f553d2a7b5502a9f15402a8254feaa11541aa85550caa21543aa895514aa2d5462a8e551aaa45547aa925520aa6d54b2a935530aa5154aaa994ff68b3cf0218fe27b03b784e704befffe4cfd54f226a4efcaa8954e2aa1553aaa7d552aaa35540aa915532aa75550aaa55552aac556aaaad556aaae555eaacd55baab95562aac95582aba5568aaf155b2ab827aa8b4d55faac2557a9fe95607fff5582ab195622ac75586ab155652ac85592ab315682acb559cab35567aad255a2ab5d56aaad355acab6156caada55a8ab6d56e2ae155baab79571aae455c09de11359d6030a04d0071809200821fffd17027f755caab993fea7ff55ceaba15752aef55d2abb15772af055d6abb5578aaf255e6abd557a2af655fcabe557daaf855f8abf557d2af75600abfd580ab04560ffffd400a7fc4ffcac09584228f5616ac15586ab095614ac315882b12561cac3d58b2b14562aac4558bab135630ac6d58cab1c5634ac7558f2b1f5642ac895902b23564cac91594ab255658aca140022e33c0a642c9eb0ef113ca1357fffab2b459a9f9d597990e565aacb95982b325662acd559a2b375666ace559b2b3a5670aced59eab3e5682ad0d59e2b405684ad115a32b3f568aad1d5a42b495698ad28c88ffff56a48b894012b4f569aad455a9ab5056acad515aaab5756b0ad695adab5956baad795afab5c56c8ad815b0ab6256c6ad955b5ab6756ccadc55b4ab6856d8adb95b52b7056e6adb55ba280345c87864c8913a61dec279826b7fff274e4ea89c413a827924f689e693d727ba4f709ef13db27c04f7c9f113e127c84f8c9f293e627ce4fa49f613ea27d65004a0013ff27fc4ff49fe13fb27f44fe49fc1405fffe4fb89e613ac27164d989a0931f25f64b5c959928f24d6491c91191ff23b646dc8c9916f2296449c88190df2176425c839904f2056401c7f18fbf1f363ddc7a9ab7556ecade55bd2b78500a8b98f04990d28063bd04f384d7fffeaded174ab7c56eeadf95beab8456feae0d5c32b82570aae015c0ab88570eae255c62b8d5714ae615c72b8b5722ae495c7ab945720ae5d5ccab955738ae795cd2b9ffffe8b9d5d0aba25736ae815ceaba35748ae995d2aba75750aea95d4abab5758aec55d6abb2575eaeb95d82bb35768aed55ddabb8576caf055dfabb9577caef15e02bc2577aaf0d5e22bc5578ea0511729e183220500878609fc09d9fffd5e4a804578caf2d5e62bc85794af3d5e72bd057b0af355e9abd157a4af555ebabd957a8af595ed2bdc57baaf995efabe057c2af8d5f22be257ceafa15f6abe557d3fffd5f7a81657d8afa95f5abee57e0afd15f8abf257e6afe15faabf657eeafe55fd2bfc57faafed5ff2c05580cb01d6022c085812b0356052c0f5816b0416072c115818b04d6092c165828b06540aa3043c34644ca020f0f13fe13bffff9e074f8ea05d40c2c015806b06160aac1b583ab06960e2c1f582eb0a160f2c2a5840b0a56162c2b585ab0b96c8ac2f5b26b6416c92d945b2cb6656cbad9a5b30b657fffad9b3c10b0c13f3281a5b389e056cfac315b3ab6796d0ada05b44b68d6d22da55b50b6996d52da95b4eb6ad6d82dad5b68b6cd6dbadb65b6ab6e16dd2dbb5b72b6f16deadc25b7cb6fd619281b460e7870c96141e1e1c27f82777fff5032b0cd40eadc05868b0d56e1adc15b88b7156e3adc65b96b7316e42dc95ba2b7396e52dcd5b9eb76d6ec2dd45baeb7656ee2ddd5bbcb7696f02de15bc4b77d6f27fff5038b79561c2c364f96b0ed6f32de75bd0b78d6f4adeb5bd4b7bd6f72df15bd8b7c96f6adf05beab7cd6fc2dfe5bfab7f16fdadff5c04b801700ae045c06b8157032e085c0eb825705ac39503c8ba8f0f991428383c344fe84edfffe772161bac3c5c1cb829707ae0d5c20b8457062e155c24b87170b2e145c26b85d7102e1f5c32b8857122e225c46b8957132e2a5c52b89d7142e2b5c58b8b5717ae305875fffd7172e313b94b8c971aae33587ab8d171cae365c7ab8e171bae3a5c80b91971dae435c8eb911725ae495c8ab9417242e4a5c9ab939728ae4f5ca4b951729ae4c5caab96572b2e57587ea0851741e1e3232501c77a89e909b3fffcf0dae585044b9696202e5d5cb8b98561f2e5f5cc8b99d7342e5b5cbcb9a5736ae6a5cd6b9b17372e6f5ce0b9c973aae795ce8b9d9739ae715cf4b9ed73c2e775cf878f7fffae7d500cb11173fae7e5d02ba097402c255d0aba0d746ae8b5d10ba31747ae8e5d20ba49748ae955d26ba6574b2e945d2eba6d74fae9e5d3aba6174d2e9c5d40ba857512ea55d58b105413a26d3c3a6460a030ef813d01363fffa2ec588ab131753ac425d4cba8d7522ea95d5ebacd758aeb45d60badd75aaeb85d64bad975caebb5d74baf975e2ec25d7ebb0175eaec45d8abb1976b2ec35d8ebb051837fff5d90b1356282c4e5d94bb25765aecd5da0bb4d76a2ed55db2bb5d76c2eda5db8bb7576daede5dc0bb8576faee25dc6bb91772aee65dcebba57752ee85dd8bbb5775aeee5de2bbd1627a82345d67888c8a940b1df627ac26da3055ddffffd6292ef75df0bbe577d2efb5df8bbf977eaf015dfebc017812f045e06bc19782af075e10bc257852f0b5e18bc357872f0f5e24bc41788af135e30ca8d78dffff45dabc5578eaf1e5e38bc857912c435e3ebc917902f255e4cbc9d791af285e58bca57972f2a5e56bcb5797af305e62bccd79a32c55e6abcc9950b2a25e6cca91953af375e72cb1979e2c5150728c20f119916283a3c4450084f15e80a07ffffaf4358a8b1597a22c535e84bd297a2af485e7ebd057a4af475e96bd317a6af4e5e8cbd417a7af535ea4bd517a8af555eb2bd597ac2f575eb4bd757adaf605048b163fffac555ec6b15d7b22f665ed6bd957b52f675ed8bda17b72f695edebdb57b82f725ee6bdc57ba2f5c5e70bc517782ecc5d50ba117302e3c5c30b7d16e82dac5ef0bde59642f7558b6a0811849e0b31f64fbc76f89cf097e893ffffa29545268a5115a229145708add15b22ee45e28bc9177a2f545e08bcd17a22f846168bd917ba30d46188c4d187230f46148c4118a231146248c5518b232946508cabfffa31745f88b4115ca29644ce8939115220643c486f90cd217642a484b908520e64184827903d205640648038ff51fc63f447df8fad1f363e247bb8f651ea63d04bddd7bd32ea5eecb165412a31b3c40645ca048ef713d4136bfff9dc645acb17962d22d23b8ab08516a2c5c5ef6bdf17beaf7e5efebe057c02f875f14be117c42f895f16be317c6af8f5f1cbe417c8af935f2abe497ca2f965f2ebe60f1e1e21463c8cb3fffa32b58ccbe6562eac6158bebe6d7cd2f9c5f3abe7d7cf2fa15f46be817d12fa55f56bea17d6afaf5f58beb97d82fa45f62bed97d92fb45f66bee17daafb7654cbee563027e845ae7730c5f93af1d3e263c23f9e2458008cb94142c67fffeb1c17ddafbc5f86bef57e0afbe5f7ebf017dd2fc25f8cbf257e22fd05f8abf457e42fc75f9ebf517e62fd25fa6bf597ebafd95faabf617ed9e3efffea099631a2d558d2b1c97eeafe25fb4bf797efafdc5fcebf817f0afe45fc6bf957f32fe85fd2bfa97f62feb5fe8bfb57faaff35fecbfdd7fc2ff95ff4bfed7fe2fff5ffac0017ff2c7350528cb4f13191c28103be44f604dc46603be9198ac7158448beffffac745fe0b1e58013003600ac019800b004600ec021804b00c601cc029806b0176016c03d80830146036c079808b0226034c06180e3019fffe3bf118ca32f58ea8ad563bb01d6040b1f563b301f6042c091811b026604ac0a9813b028605ac0a5818302b6058c0cd817b02e6062c0c981a30356076c0f181c303e6082c101963b04558f6a0e91999e40325c50807880a0009e0773d3bfffff58f089bd63e303d6084c0fd821b044608cc11d825304b609ac121827304960a8c13d826305160a6c14982ab0506596cb29966305665d6cba5977b30d60bea0e182c1e0a58fdfffd63d305744e0c171830306360c2c189832306660d6c19582cb06760d0c1a5835306d60dcc1b1837b2ee60e2cbb1839b07065e0cc3197432c46540c1d1839330e610cb1fd3f522d83b9662ec9d58e9b131611ed625a83c5892b11bfffac815900b20d64a2c97592cb21164aac985936b26564f2c9c5934b27d64eaca15944b281652aca3594eb2a16522ca9594cb2a9655acad595eb2b3fffa83b5970b2ed65d2cbc595cb2096322c475846affd5edabb75726adbd5a5ab275606ab7d55daa9754e6a93d515aa0753c6a6fd4cda97752a6a4bd485a8e75186a27d83b3078661ec1d565ea83d469a78fcc97941f1e2428082797fff32348c6165cacbf5986c1dd83cb07a6106c1ed843b07c610ac1f584230886114c225845b08c611ac239847b0906122c24995433136624c25198a33336662ccc99982cb1fffe8c68c6f2cbe612cc255642b09f6126c26184bb0996136ca95954b2aa6556cab595732b06558cabd958b2b36564cdf995a33106668cad599c331565e2cb3595b32b76592ccdd850acc1507c8cc8f12991d28183bf44f684dd58caa1016317fff58d0a10584d309e614ec2a595d32b86572caed95fb2bc6580cb3d96732d065a2cb5196bb2d565a4cb6596d32d665b0cb4d96e32dd65bccb6d971b2dffffea1096602cc44fd6b30984eb0a065c0cb9197b32ed6150cbcd85532f565eecbd197932f965f0cbe997eb2fb65f8cbf998033016604cc0d98c330465fecc21983b3166632cc699bcb0ad58d4a0fd1a81e443268508878a0a0409e8b31542230abfffec271422b0af615cc2c198e331b6622cc7598f3317663ecc8599133276646cc81992332b664accd999333396676cd6d9ad332866b0cd5d9ab335566a8a10ffffb0b2598cc2b13e430b56162ccd599d333c6168ccf5996333e667ecd019a0b3426686cd119a4335c668acd259a3b378668ccde99bdb34a6696cd419a6335f66bccd3d9aeb3606166b32542323353c526478a068efe13dc137bfffacc8598eb32985d2ccd616ec2f185db36466c4cd859acb36566cccd8d9b3b36866d2cdb19b6b36b66d4cdf19b8337466face059b9b36f66dccdfd9c133806706ce116677fff59b8b37985b30b95964c2f99c333876170ce499c2b3886712ce299c6338b671ace519c7b3906722ce4d9cc338e672ece75beb339c673cce859cfb7b16f60ded19d337b26740c30566ea847467678a0c8f940a1dfe27bc26fffff1d7c8bf585eb0c25010c30d85fb3a3674ace919d3b3a26750cead9d4b3ac6754cebd9d733b4675acec19dab3b36762cec99db33b76fa8cee1bd9b7d86faedf69bfcffff466cc33075eb0ce619a9e919ddb3bc6780c3419e0b3c46784cf0d9e333c5678ecf319e4b3c8679ccf299e5b3cd6faacf419e8b84267a6cf51bfc33d26ffedf6dbdbb3d56ff4cf59867acdf50908d44f25192d28483c6850504fafffeb3811a7a85c61a6b385868b0d4679ec3559ec33d767b4cf659ee33db67becf819f233e567cccfa59f3b3ea67d0cfad9f6b3ef6ff8ded99f637fb6ffce079c0eb81cfffec3494152ce245b8b39586b30d767e2cfb99f833f261b6cfd59fa33f667e6cfdd9fcb3f867f4cfed9feb3fc6806e07da0233fe7040cffdc11b8416810e001bee37b86800e091a04b0d959cca1251a71e423260509478a8a0509ebfffca072ccc3236c201675b0e061b0d02986e30da61bcc3cda05b410681ad031878340f681cd04da0c34146824d045a0ab416682ed065a0eb41a6838d06da0f3424684064d7fff93e85996c30187930f161eab38d86eb41f61ecc3e1a10b422684ec3d1a14342d6846d0b1a173431685ed0c1a1bb4326868d0cda1b34356872d0e9a1c343c687ad101c24343b61f2b3a1425a3343c4e6480a078f0013e01383fffb0fa4670d0f9a1fb0f761f6d109a20b443688ad111a2334576898d11da25b44868a0d145a2ab45268b0d14da2a345668b2d169a2e345e68b6d18da2fb46068c4d19987e7fff68bac3f9a32346561fa89c5a30b46768d2d1a1a35346b68e0d1b1a37b47768e8d1d5a3cb47c68f4d1b5a24b4256802cf759dcb39566e2cd35994b30565c2caf5a3b384068f6c401672284c466e78a8c9094101e0227c42709e0cfffe783d6242c88463eb219852347d590ec3fd88234786906d201a40b47f6206d1f9a42b4826918d211a4434866914d21da483489691ad239a45b48f6922d261a499e453c5bfffd1a92cec599eb39d88131015916d251882b1066934d265a4e349d693cd281a50b49b693ed289a51b4a4694ad299a53b4a86956d2a9a5634ad6962d2b9a57bcc07086d2a5883ace950588c80f0818fc27e03b804e804c059d4c427fffb1086960d2d1a5ab4b76970d2c9a5eb4b36982d2f1a5fb4c2697cd301a61b4c56988e089a6338646990e111c32b86670cee1a1c353cc17984f30de72bce4698ffffd67734c96994d32d885b4cc6218d339a66b4d169a0d34da6934d7699ed355a6a34d869b2d36da6e37fd6f6ae1b1becb8457158e085c34bcc479ccf421e73bcc57a12e2b5a6b311059e0a13519d1e2c3244504878109f209c48ce588b28095a00c44ffffb117622ad381a7334e269c8d385a71b4ea69ced3a1a7634eb69cad3a5a77384670d6e2b9c59b8b4715ee2c5c593ce971a0f3a1e863d0a7a59fffd19e31145016c46188cb4ef5a02d3b5a7934f069eac429a78b4f669e6d3d1a7bb4f969f8deeda833803704edf7dc6ab8d17096e2dde85b86f7a5af4b9e86bceb798ef4bdc69b4f86234b40942523553c8c64d8a108f16140c13dbfffacb3509cb3d986fb0e169f6c38d87230e269f4d3f5a7fb5006a0ad421a8235096a0ed429a85b50e6a18d435c49b50f6a20e241c23b88e711ae231c45b88a7112e22142effff5960c47188eacd06a22c46d88f31216a26d449a8ab5176a2cd451a8c351b6a3ad471a8cb51a6a3ed4ada8f38d471b6e349c5ab54f70dae125c12b8016fbadee5ea8388f6a9cc4816822851467a78b8c9194111e0627cc271ffff584ec47d61231254e24c491a94b5216a5ad481a95352e6a58d4dda94352f6a62d4d1a9935336a60d4d9a9c38f46f74e245c6bb8d871ace3d9c7bb8f871f2e3d5c7d2ceffffec4a568331236a72c489a9d35356a769c5da9e353d6a7cd4fdaa035416a84d541aa235456a98d549acab54371f8e3edc6eb8b0712ae1c5c26b829700adf85bdebd517230d54d895ad03509e8cfcf1a192428263c104fa04e4fffe78ad668b1266270c49da9231396276d535aab35596aa8d545aabb55a705ed56daaab55c6abcd561c5cb55f7232e129c6cb8ff7202e469c8db91c723ee481c9eb93cfffe78c1692313d6278c4f9ab0313f6282d585aaeb5626ac8d58dab335676acad5a1ab83569704cd5c5bdf37de723ae479c7f38da716ce249c37384f7054e009bf3b7bf7a1ee509acb314059a4a17d1ac9e49326450a478c8a0909f2c32ffff9931619078c9676b0c56188c50d872b10d6274c5118a131456290c5198a5b1496298c51d8a7314d6294c53d8a8315262a6c5858ae315162bcc5758afb16362c1fffcf1799005a12c5898b2316562ccc5a98aa3128621cc3a586330a260fcc16981b30125fdcbf297d32f825ebcbce978b2ef25d9cbaa97432e625c7cb8696fb2dd25b5cf4c1c9f359962ceb431430a34c3c8264e0a140f18141013e13f7acd8fffec3998c02cf162d0d5b1ab5b5236ae4d5cdaba3575727ed5ddc9135787242e50dca0b9237280e511ca2b94672c0e585e99b9627b82f549eccbdbe7aa6f6f16793181505cd5e7fffacd36aecc60dabd357b6afed5f98c1357d6f80d5f1bf138067056df91c27389671fae58dca3b9257b38e379c5d3d9d70e4f565e98bd1179daf325edfb9646b00c5a567aa7e945b27724c5c93a91d32262423cffff4684c5b18c2b58150a0c619ac235826b06d615ac3b5896b0cd631be238306b30d651c283873724ce525acf396572d0e599cc6398b7314e625cc43987730ce615cc27fff467cc61d8c431a46b2e9e81acd359c6b36d675acfb5a06b42d689bde35a47050df81ad1b84c731ce14dcb3b9487248e401c6e38b87128e1c1c29382e7008df8dbe13d54731ed69d8c4ad0550ca8d50f239937284c3c5c50384f7625cb497fffb12c6262c4b5ad335a56254d6a5add35b86b50d6e5addb7e87016e029adeb808700ee5adcc6b9907322e5a5cd4b9a87354e6b9cd5b9af7358e6b5d0aba14fffec4bd695318c6316c611ade318a6b80d6fdad5b5c16b8ad77db01b7c36fd4e0c9c3b380e70ace6c1cc9396d7294e49dc81b8df7176e25dc3a38577066e031bf337c77b34e6c5b13b1a55a5aa1891a99e433266508c7898a0309e7fffd8d3b5c26392d711aeeb5c372ded6f9ae3b5e06bb8e409ca5b9937366e6c9aef3a177368e859d0d3a1c7430e87dd0cbd7d743af55dd0dbd797af0f5ddebb3d757ae8d78d8d37fff6bc2d725af137eb6bcac5adaf236256f90e0d1c2c382c6bcce03dc5f3a217134e419cdbb99672d4e539c953dbd71c4f709ecc38777aaaf4c9e873cea798cf5e9d1d364b6390b4b1415a31c3c1a63f49f68edd139a12f5693ffff62ee78c58d5b5c66350c7298e635e86bd2d7adae436006bced729af536016c08d8a1bf6362670a8e1e1c5e38bf7a6ae309ebdbd9e7b80f66decfbdc57bc2f783fff9e3362deb4998c7b1a96354c6b1aa3b5cc6b54d7b1af6b60a6c04d819b02b5ce6c52df95b2437c17012e2f5c28b82d7b86e1d5ee33da27afcf569e9b3d1279dcf329ef139b56c48c745694a86046b0792cc9c942a1e36282c27da357fffec39cc9d2c8a5912a03587635ac5918c3bdaa4358d6b5ad6b9ad7b58a61d0dfb5c3d389c7136e261c4cb89f7bc6f7a5c4f3de77bccf795ef23e067c10f8a5f027fff4682b4ad403ad493130b4298d6b1556c0ed8a98b6b1af6bdcd825af7b62b6db0d7c9c08b8596f92e281c60387c706af815ef43dc47b40f5f1eab3d347a20f3b1e643e287470d9298e7ac8d50bc8d58f24193b285c3c7850704fe626ffffd6a531345a90c4c98d93130631cc6358b7317162e4c6418c8b1ae6360c6c58dab1cd6396c7498eab1d4639cc7598e9b1d063aec7618f631ed63dcc7c1908b210fffeb41d694321263dec7698da319262e0c56189ab11161d4c325852b08160bac0e580aaff15f9abea57c2af615e7abc6577aaed15d5aba25732ae415c3ab7e56eaadb17c0ee881b1631f15a9aa1991ad9e4d327a50ac78e8a0d09fbfffdb04360d58d8d7c5b06366f7472e5b1b17b9b672dce6e9d1eba227476e8f1d0f3a40748ae90dd20ba44747ceb25ef53da17c54f829f04be2f7c18f835f163e2d7c98d7c3fffb64e70fad8b9b6d39046c62b1adc70362d7250e531cb839cc74b8e7c1d243a247328e6e1d403a467548ebb1f15be0f7bd6f71ded1bd7f7ab0f4dde89bcef7996f93dd64366e64b0b52d42a23403c6e649ca0b8f0713ee139d8adffff62b2c5ccf073156632cc5e18d9b1746326c6d98dbb1b86372c7718dd31db63b2c7758efb1f363cac7c98fa31f963eac7dd91db1f863ecc84d91bb236646ac8d0f273216fffec7f58fd31e0637ec6518be315a626cc449876b0ca614cc20982f303a602cbfc97e72faa5f0cbd8979f2f1a5decbb497572e8a5cccb90970f2dfa5bacb6c9f283acb6db6c8e1697a82f46447848c7f93f21dc427482617fff46b4b2d1431acb563f6d8cdb1936306c92e30dc08387b6f8cd8d1c7238e372e4e385d0039ff73fce7f5cfe39fb73f4e7e5cfc39f773ece7d5cfa39f373e4e7c5d9a7fff5a9ca0c168432596c98d9b513736d96e88db71d653aed7598ea95d40ba5d748ee88dd00b9cd7372e655cb8b94d7252e415c74b8c47142e1fdc2db8377026dfbdbe5be4d766adbf591cad2e50c88d7cf27993e285e3c7c50784fffffe9e898e0b5906b1ea039ad835b36b16d751af9b5886c1ed859ae6b6146c16d839b08b6106c6cd8d5b0936546ca6d949b28b6506d76dae9b26b64f6d6edad9b5ab6b450d0dda1ba2ffff6df8db753d2b1956cd8d959b1cb6136be8d72dad8b58e6ad4d519a9134fe69b4d2d9a49346e6894d099a0133de6774ce599b9334e6654cc1997132be7c16ec41b5cb2155a1aa03117f9def31be4f3875f89af093e8aeffffb1996330b35166b27c56378d8dd66db19a6b64d8f5b1d363b6c70d8f1c8438c57214e42dc743907721ef56df073e307cf0f945f293e4e7ce8f9cdf393e717ce0a1a51a1ad325a1eb543fffb21a6474c5d5b2ab615647ed95db2d36707504e979b7f36b8754ce739d9b3acf7622f955f18be107bd8f721ed23d807ab8f4e1e8a3cf07998f9d5d6736df63bcb35d3e522ba3b5462689c50e7a12d41169429319bfffeb241ae7b1976338e741ce7b9d173a4e751ce9b9d573ace75dcec39de73bae771cedb9da73b2f8c9f3b3e797d3af94df4dbe9a7d32fa61f4bbe967d2afa53fffa8576480e5418ffb1e171d6b4c1c9639746e8ce661cde3acd73c0e97dd013a3f744aea0dd89baa775dcf9ddf2a3e2e7c28f7c1ee63da87b08f581e9e3d1879e8f341f503b376ed2c9696a6286b46b87930c9e14271e38283027e7fff505a8c756892d0b6c7ec679b2032146ba0d971b20b6586cb6d965b21390c718ee399f2e38e77256e435f1a3e337cacf95df3d3e587cf8f9edf4e3e9e7d3efae5f5c28676ba5fffd68822d159e8c86592e35f66c86db79b0d36bd6ce4e909d423a606dfedb85d68baa87670fa85f3ebe597c6af845ef6bdc97b4af605eaebd397a2af3c5e66bebd75e0dc0591ead3150648c8cf09990227e63b8c4e984c3fffed9c5d30b7496ed4ddb1bb5ba637492e999d343a4c74cae99dd313a6974d8e9b9d323ebb74d6e9a9f5e3ee87d74fb99f60bee47dc6fb89f70bee07dbefb79f6ebedc6cebfffdba3b9316e04db8dca7b9977406e5cdb1f3a857376eb41cefba6f744ce92dd8abaef7552faf9f51be7f7cb6f8ddf09bdef7b96f69dec1bd5f7a76f45de79bccf7dceece5bb6b25b5aa4a14d1a21e35324a505478289f509cab1bd6a8ffff50d4c5f98bd31796baad7458bb317f6baed6d1ae9b9306bace555c9739537d48fafdcabbf557dcafb01fa93f517ea0fd3dfa73f4d7e98fd2dfa53f497e91fffd8ddad335014c7f18f132176cbeb1b5b3bb6e56478dafdba43a277516eabdb83bad475eefba5f61bea27cfcf969f1b3e127bdcf729ed33d827abcf4e9e8b3cf2799cfd59d9fb77364c6b54d43623613ca26504a160f2114221407fffad347494c8f9d36ad3f6430eb49d6b3ad375e4eb5dd6abad875e2ebe1d79baf975eafa01f613eec7d8afb11f63bf0a7e12fc21f83bf067e0afc11f81bf027e02fc016aa321cfffee5e1679b2647408e551cce39c07450e941d583ad973c8e9c1d893f537518ebedf753ecb7d4efa0df2fbe3b7c2ef7cdee7bdab7b0ef58de9fbd1b79eef34df85bb406e94c90d69ba83146427844c8093f11dc227442609414fffec7918f1b65d468ab3e1b30b65e5ab0c7a5b7136e06dcee705cdf3f0c7386e6fdf643f0f7d8cfd51f86bf5b7eecfc39fba3f737ee4fdc5fb83f6f7edcfdb5fb6142dfffeb3dd1aead0e6400c909b3036736e06dba190db6bc6e96eacdd47bb147eaeeb69f883eeb7d94fa99f413e5e7c74f859ef93dce7b54f619eb13d3e7a34f3d9e693f757686ddbd933ad5650b48d1cf1d192a28343c284fd04ea5a22b44ffffb2016c32d86190f38a36c36c6f9911b61f6bb0d879cbcb9527ddcfc4dcbbbe387ef6fde9fbbbf787f7efdf1fdebfbc7f76fee9fdcbfb87f6efed9fdabfb45aaac5f569affff640cdb91920b7006cf0ddc5ba6b25e6bf0ec59d553a867ef2fd61d823f147ddefb31f543e847cc0f8f1f0c3df47ba0f6b1ec43d647a80f471e7c3cd47f80ece9b60321d5a2ca03d17c9df131c24f3c76089b109428d296a7ffff5aaec3b9b60b6e66dd2e5edb75b9e57410e78dcf136be75b8eb81d7a3afc7636ed1dda13b417688ee1dd3a3b3d7678eceddc13b457700edfddbf3b7d76f8c91ffffad3645f4d9d1b8236c2591cdd31b753b467630ebe9d6fbaac7510e9cdd27ba2b740ee7a5ce2b99b72fae565c97b91171dae325c52b88170bae0e5c0ab7f16f9afbc1dc0b76e64bab56542ca3493c7264a4a0c8f0913f213a567fa7ecfffec70167cb61c6c2ee4cd8f336796cc8d9d9ccd367a733afdf9fd1bf127342fe81fad3f9e7f3afe71fcdbf9a7f32fe61fcbbf967f2afe51fc9bf927f22fe41436b67b5a78c883fffacd964c2dbb1afd37706ea0db11d56bb197f82ea25fbebf59770afc45f76bec97d4afa05f2ebe397c2af7c5ee6bda97b0af585e9ebd1979eaf345fcfbb3e6e0ac80967da7ed45b67734c5e93ad1d3a263423effff648aea3569c3a2c6488ea1dd473a927514ea4dd483a977522ea51fae3fbe7f44fdfdfd0bfc67f84ff11fe1bfe37f90ff85ff03fdf7fbcff75fee3fdb7fb4ff65fec7fff5ab4c97dccfb1fe7412e8b5d28ba757556ed31d6dbaff762eff15fd23f807ebaea65f8abef17d9afaa5f42be617c7af865efabdd17b5af625eb2bd417a3af3e5e6abfe27706dc219232d3950dc8d88f29193f28623c885090502637ac7a98f5b203fffec829904b2046442c87d9113268644ec921924b22464d6c9a9934b26d6516c999932b26e64e0c989942b2606506ca09940b28064fec9f993eb27cfffec9b192532256410c79d8e1b19f62f6c55d899b10f61d6c31d851b07f60b6c0dd809afef5f96be9d7c1af5f5e76bc5d779aecf5d56ba1d731ae3f5c36b7dd6e9adaf7fc8ee11ba8b2845a28a1c11af1e50328050c07900a100a008b7d67effff640ad911b32b68072ecc835b3eb7096ccee9ddc9abf397e70fcddf9b3f357e68fccdf993f317e60fcbdf973f2d7e58fcadf953f297e50fc9df933f257e48b56db3e7fff64508b7594335f56cc6dc19bb93aae6d86ebd9ff2bfc97f4efe0dfafbb1a7e2efbcdf67beab7d0ef98df1fbe1b7beef74ded7bd8b7acef50de8fbcfb79aefceddc3374e6496b4f5419a3253c2a64149fa8ee513aa13149e8ffff644cd7f1afdb6c56bf2d875afbb6816cfeda09b65b6c86d92dc41b63b6c66ddadc29b85b70d6e5adcb1b95b72a6e52dca1b93b7266e4adc91b91b7226e42dc80a1937776ea7fffdb8636ef6d94c685b41b6696c8ad885afeb5d96b6ad645ab6b5496a4ad405a6eb4b9692ad1c5a26b429680acf859deb39966eacd45996b30965cacb05ff3bb1c6e5ec8a968aa81245fc77c8c7113d21d8426c82512d3a506add3ffffb24c6d9ae835bab3a0b6ea8eaf5d5e3abb740cdd55d5c3ab7756cead5d5a3b1f7564eac5e303c5f78bcf175e2e3c5b78b4f165e2c3c5778acf155e2a32876dddfffd68bb7126e68db313c03b886ef8ed21d923b0075c2eb01d4e3a7874a8e8c1d0639e87388e681cbe39587268e441c7638c87148e201c2e38387028dfc1be63fe678d0dd499282d3b50688c90f0a190427e83b904ea04c4fffeca21b3f36206d16dd5db3137116d08dc39b8ab75c6eb0dd69bacb77d6ee8dde9bbcb7786f36ddd9bbab7986f2ede59bcab7946f26de49bc8b7906f1ede39bc6b78cfffeddfdbadb72e6e1edbc1b68319d6d10d999b2336226bfcd769adb35926adcd529a93350269bcd2e9a4b3472689cd0a9a0333e2677cce699bb3352665ccc2997332c27f96f18dbccb28c5a84a1bd1b19e53328650cc7918a130a06ebf7fffbb206416ec0d16d3afe763aec8dd82bb277650ffa5d8f3f817fd8ff1dff53fe87fd702fe05f40bd817902ee05d40b9817102de05b40b5816902ce05940b181608d81939ba2a7575fffdd393a4e752ceb79d813b4a7642f191ff6bfcc7f50fe11fb03f3c7e30fbd1f683eac7d10f991f203e1c7bf0f751ed83d8c7ad0f511e903cfc79b10309dc5b7146418b3f13f722de3b9c62f89d70e9e131c11fbfffb6856d1ada31b57b68a6d0edab1b55b6866d52daa1b53b6a66d4ada91b51b6a26d42da81b4fb69e6d3ada71b4db69a6d32da61b4bb6966d2ada51b49b6926d22da41bce377b6ec0dcc1b8b36f36d9dfffdb44b6686c8ed88daffb5db6b6ed64dab7b54b6a4ed40da6fb4bb692ed1cda27b42b680ecf8d9dfb39b66eecd4d997b30b65cecb0e0603b8c6d5ac68d647a78344e6758cc2993431c66248c209ffff4604dbd1903b68f6decb355cf3b7135a30c8a602e405b7463016602c405780ad015602a405380a50146028404f809d0136026404b809501260244047808d01160227fff5ab8b46d180b2726de4c93a060b75e6f00eca5b98bb8d7fe0ff39fd2bf867ec4fcf9f8d3ef67da4fab9f453e667c84f879efd3dd67b64f639eb53d467a44f3f9e6d405e78cade75946ad3e50e28d98f2b1946286c3c9850b0506fffeb575b9c322c6e2edc6542ababf6e66ffc9938c0148026eb06008c010801f003a006c00c8017002a004c008800f001a002c0048007000a000c0007ffefff9ffebffc50e5fffd6a1b28e6ebadbc5926c0c56f3cee3a02d373278ccffb9fe53fa67f04fd79f9d3f167de4fb39f553e867cc4f8f9f0d3df67ba4f6b9ec53d667a84f479e7d3cd68024ec89bc1326f5abea16d1a59e3b3256506c78589fb09d6ec2193bbae4fffeecb1da83b4b7714ee2600b3b908070ffbe01b4035806900ce0194031806100be017402d805900ae01540298051009e01340258049008e01140218040ca27fffbae57612e955da6ba798186ea61dc7c05d765b0055ff8bfcd7f52fe15fb0bf3d7e32fbd5f68bead7d12f995f20be1d7bf2f755ed8bd8d7ad2f515e90bcfd79b300e5e30b78164f0b58142c23483c7064a0a0c0f0813f013a19457fff6cd6ca45b8d379a753aedd1d17b79f76a2edc1db7bb6e6f42edb1db5bb6a76d2eda1db3bb6676caed91db1bb6276c2ed81dafbb5e76baed71dadbb5a76b2ed63fffb78478c4c8b5b8e37356da2c681dc8b66a7692ec95d80badd7572ea55d38ba4d7452e815cf0b9bd7332e5d5ca8b92d7212e395c60b89d70f2e155c18b80d6fd2df160643b6d6f48ca3d6b0a87346c87950ca214341e4828502822874fffec83d94a371b6526edc5dc93a536e30ee51e123b93764cf085dcabc1f783cf075e0e3c1b7834f065e0c3c17782cf055e0a3c137824f045e083c0f781cf035e067fff64e8f19d915b20e6e6e9e99b553b9676e4ed39d953b0675c4eaf9d4d3a7674a4e8b9d0539e67384e679cbd39567264e439c7538c67144e1f9c2d38367024dfb9be540c47840de819482d5e50ee8d9cf2b9947286e3c9c50b8507fffe6509b4732796e3adcd993aba9b6efcfeaa040c03a806f01fa03ec07c80f701ea03cc07880ef01da03ac07480e701ca038c07080df01ba036c06c80d701aa034c068fffec9e8c81b73a6e3edbe5929c0c66ec6f08a030403c8030ffd1fe83fac7f10fd91fa03f1c7df0fb51f583e8c7cd0f911f103dfc7bb0f6d1ec83d6c7a90f491e803cdc8100f1b1bd132925ac4a1d51b29e55328a50d47928a150a0ab24ffffb6b16d60dacdb573bbd7730ed3dddd3bb97770eeddddb3bb57768eecddd93bb17760eebddd73bad7758eeaddd53ba97750ee9ddd33ba57748ee8ddd13ba17740de8dbc1bc695a34f095b9db6d3fffeee5ddb9bb567656ec1dd71bac67544e9f9d2d3a367424e7b9ce539a67304e579c9d391671e4e339c55388670c4e0f9c0d37f66fa5031ddddb6b26344b2453c122723ac461489a10e321244104bfffb2316e3cb47dd7537396e7902119174082814b029203fc0a28143028204fc09e813b027204dc09a8133026204bc096812b0252049c09281230242047c08e811b0233fffb787649eb465bafb2326d9f0325dbac08380bf00ee00bbff37f9efeadfc3bf637e7efc6df7bbed37d5efa2df33be437c3ef7edeebbdb37b1ef5adea3bd2379fef36e051bc6a6f4aca556b1a87a46d47968ca5143a1e5428682852d64fffedbe98f43b0e6deedbd606640a781950446088410f821d0436086410b821504260844107820d041608241038205040608040ff81fd03f607e40fb81f503e607c7fff6f12b515bb2bc6e64aadb5a068c0a681130196020c01d7ff2ff55fd8bf8d7ed2fd15f90befd7db2fad5f48be6d7c92f895f00bddd7b72f655eb8bd4d7a52f415e70c1127732de9994b2d6950fa8db4f2e994d287a3cb450e850d6dabfffe056b1c676f4db496a040a881df03ba076c0ec81d703aa074c0e881cf039a072c0e481c7038a070c0e081bf037a06ec0dc81b7036a06cc0d881af035a06ac0d4fffede2968e37627779044d92940ce8155021a031403e8034ffd9fe93fae7f14fd99fa13f1e7df4fb59f593e8e7cd4f919f113dfe7bb4f6d9ec93d6e7a94f499e813cde81e0f1b5bd432985a82a1e11b41e58329050e07940a180a11fffddcf329d50ecdeb567d3c277850f1bde133cb57968f08de593cb17960f2bde573cad7958f2ade553ca97950f29de533ca57948f28de513ca17940f27de4f3c9d7939fffd690bc6b5022f0b5b9eb1c57782ee75dbcbb557662ec35d74bac57542e9f5d2cba357422e7b5ce4b9a57302e575c9cb91571e2e335c54b88570c2e0f5c0cb7f56fa3032de59b7a7652eb5ad43fa36f3cbe653ca1f8f2f143e143ffffbb3277cac711b6a31c277c2ef81defbbde77baef71dedbbda77b2ef61debbbd677aaef51de9bbd277a2ef41de7bbce779aef31de5bbca7792ef21de3bbc6778aef11e5bb27b78e0c8bde14b73ffffeeefddcdbb7776a6ecbdd85bae77586ea7dd3dba577466e83dcf5b9c77346e5fdcadb9377226e3bdc65b8a77106e17dc1db8176fe6df3e07abbe36daec71d65ba7a7452e761cc3b93671cae251c21bbcbdffff04f5e15bcb88228f1c609c4137826d04d609a4133826504c6098412f825d04b6096412b825504a60944127824d0496092412382450486090411f823d047608e7fff7784f1cddf33c2e822f03ca067c0ab810f018e01fc01b7feeff4dfd7bf8b7ecefd0df8fbefb7daefacdf47be6b7c8ef88deffbddb7b6ef64deb7bd4b7a4ef40de6fc13b796cdead94dad6550f68dacf2d994b28763cac50d850b6e83fffe08cb76481e70459928c13a82b7056a0acc15882af055a0aac15482a7054a0a8c150829f053a0a6c14c8297052a0a4c148828f051a0a2c1448287050a0a0c1406534deabfffb742827d046a07b40d2815d022a0334042803cffe9feb3fb27f1cfda9fa33f227dfcfb69f5b3e927cdcf929f133e027bbcf6e9ecb3d727a9cf4a9e833ce282b8f1d9bb332565a88a0d91931e16320c4fd877309d6098dfffde053c096df0f01db9f3c057808f00de013c017800effddff3bfd77f8efeddfd3bf977f0efdddfb3bf577e8efcddf93bf177e0efbddf73bed77d8efaddf53be977d0f2fdbc5bc75fffef0bdb7dbbe77786ee7ddbdbb577666ec3dd75bac77546e9fdd2dba377426e7bdce5b9a77306e57dc9db91771e6e33dc55b88770c6e0fdc0db7f76fa70585e05b7436466b48d409a3033be6638c9e98ec31366128d6c7ffff5b1ab59d6c5ad8a5a3ab6216c3ad865b0ab6116c1ad825b02b6016bfad7e5afab5f16bdad7a5af2b5e16bbad765aeab5d16b9ad725ae2b5c16b7ad6e5adab5b3fffad6a5a8cb48967f2cda596cb2496372c4a584cb0095ef2bba572cadc95a72b2a560cab8955f2a9a54eca9495172a0a53cca7094cf297a52aca4c948728ea518ca28a0b13cbe6f5cca796c7287e46dc7978ca7143e1e5c28782873c9b7934f2656b43c97fffef255e4a3c937924f245e483c8f791cf235e463c8b7914f225e443c87790cf215e423c837904f205e403c7f78fcf1f5e3e3c7b78f4f1e5e3c3cbafffef1c968f3c2a780cef89ddf3b9a76eced49d973b0a75cceb09d4f3a7a74ace8c9d0739ea738ce689cbf395a726ce449c7738ca714ce209c2f383a702cdfc9be7415e792cde1993b2d6650ac8d18f1b1926282c3c184fb04e66f5f06aa0d4b788834f069bfffc1a48347068a0d0c1a0833f067a0cec19c8337066a0ccc198832f065a0cac1948327064a0c8c190831f063a0c6c18c8317062a0c4c188fffede15bb0c15d82730456078c0cd81530216030c03d8032ffd5fe8bfad7f12fd95fa0bf1d7df2fb55f58be8d7cd2f915f10bdfd7bb2f6d5ec8bd6d7a92f495e80bcdd834af2e5bd4b2995b12a1e51b49e59329250e47948a190a13fffe0c3418564a9060e0c14181830105fe0bf417d82f905ee0bd417982f105de0bb417582e905ce0b9417182e105be0b7416d82d905ae0b5416982d1059e0b3416582c8ca7e0d5ffff82c704fe08dc0f781a702be045c0678087007dffdbfd77f66fe3dfb5bf477e46fbfdf6dbeb77d26f9bdf25be277c06f77deddbd977ae6f53de95bd0779c7061de3bb76764aeb51d41ba3273c2e641c9fb8ee713ae131de29bc5278a3fffde27bc4e789af131e25bc4a7892f121e23bc46788af111e21bc427882f101e1fbc3e787af0f1e1dbc3a7872f0e1e1bbc36786af0d1e19bc327862f0c1e5dbc9878e9fffde163c0877c8ef01dce3b7876a8ecc1d863ae87588ea81d3e3a587468e841cf639c87348e601cae39387228e3c1c6638a87108e181c1e38186fe8df420afbc506e80c8c16902810460077c0c7013d01d8026c025041cf839d0737fffc1cb839507260e441c7838d07160e241c3838507060e041bf837d06f60de41bb837506e60dc41b7836d06d60da41b3836506c60d841af835d06b60d67fff835106120b0413c823103d206840ac81110192020401c7ff0ff51fd83f8c7ed0fd11f903efc7db0fad1f483e6c7c90f891f003ddc7b70f651eb83d4c7a50f411e7041cc7978deb194e2d8c50f88db0f2e194c28783cb050e050c
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 16848 17255)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 16848 17255 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n67 := eval% (catRows 16848 (row 13 36 36 P) 67 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n67eq : catRows 16848 (row 13 36 36 P) 67 0 = block0n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block67n67 := eval% (catRows 16848 (row 13 36 36 P) 67 67)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block67n67eq : catRows 16848 (row 13 36 36 P) 67 67 = block67n67 := by decide +kernel
def block0n134 := block0n67 + (block67n67 <<< 1128816)
theorem block0n134eq : catRows 16848 (row 13 36 36 P) 134 0 = block0n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 0 block0n67 block67n67 block0n67eq block67n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block134n67 := eval% (catRows 16848 (row 13 36 36 P) 67 134)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block134n67eq : catRows 16848 (row 13 36 36 P) 67 134 = block134n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block201n68 := eval% (catRows 16848 (row 13 36 36 P) 68 201)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block201n68eq : catRows 16848 (row 13 36 36 P) 68 201 = block201n68 := by decide +kernel
def block134n135 := block134n67 + (block201n68 <<< 1128816)
theorem block134n135eq : catRows 16848 (row 13 36 36 P) 135 134 = block134n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 134 block134n67 block201n68 block134n67eq block201n68eq
def block0n269 := block0n134 + (block134n135 <<< 2257632)
theorem block0n269eq : catRows 16848 (row 13 36 36 P) 269 0 = block0n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 0 block0n134 block134n135 block0n134eq block134n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block269n67 := eval% (catRows 16848 (row 13 36 36 P) 67 269)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block269n67eq : catRows 16848 (row 13 36 36 P) 67 269 = block269n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block336n68 := eval% (catRows 16848 (row 13 36 36 P) 68 336)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block336n68eq : catRows 16848 (row 13 36 36 P) 68 336 = block336n68 := by decide +kernel
def block269n135 := block269n67 + (block336n68 <<< 1128816)
theorem block269n135eq : catRows 16848 (row 13 36 36 P) 135 269 = block269n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 269 block269n67 block336n68 block269n67eq block336n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block404n67 := eval% (catRows 16848 (row 13 36 36 P) 67 404)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block404n67eq : catRows 16848 (row 13 36 36 P) 67 404 = block404n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block471n68 := eval% (catRows 16848 (row 13 36 36 P) 68 471)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block471n68eq : catRows 16848 (row 13 36 36 P) 68 471 = block471n68 := by decide +kernel
def block404n135 := block404n67 + (block471n68 <<< 1128816)
theorem block404n135eq : catRows 16848 (row 13 36 36 P) 135 404 = block404n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 404 block404n67 block471n68 block404n67eq block471n68eq
def block269n270 := block269n135 + (block404n135 <<< 2274480)
theorem block269n270eq : catRows 16848 (row 13 36 36 P) 270 269 = block269n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 269 block269n135 block404n135 block269n135eq block404n135eq
def block0n539 := block0n269 + (block269n270 <<< 4532112)
theorem block0n539eq : catRows 16848 (row 13 36 36 P) 539 0 = block0n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 0 block0n269 block269n270 block0n269eq block269n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block539n67 := eval% (catRows 16848 (row 13 36 36 P) 67 539)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block539n67eq : catRows 16848 (row 13 36 36 P) 67 539 = block539n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block606n67 := eval% (catRows 16848 (row 13 36 36 P) 67 606)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block606n67eq : catRows 16848 (row 13 36 36 P) 67 606 = block606n67 := by decide +kernel
def block539n134 := block539n67 + (block606n67 <<< 1128816)
theorem block539n134eq : catRows 16848 (row 13 36 36 P) 134 539 = block539n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 539 block539n67 block606n67 block539n67eq block606n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block673n67 := eval% (catRows 16848 (row 13 36 36 P) 67 673)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block673n67eq : catRows 16848 (row 13 36 36 P) 67 673 = block673n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block740n68 := eval% (catRows 16848 (row 13 36 36 P) 68 740)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block740n68eq : catRows 16848 (row 13 36 36 P) 68 740 = block740n68 := by decide +kernel
def block673n135 := block673n67 + (block740n68 <<< 1128816)
theorem block673n135eq : catRows 16848 (row 13 36 36 P) 135 673 = block673n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 673 block673n67 block740n68 block673n67eq block740n68eq
def block539n269 := block539n134 + (block673n135 <<< 2257632)
theorem block539n269eq : catRows 16848 (row 13 36 36 P) 269 539 = block539n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 539 block539n134 block673n135 block539n134eq block673n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block808n67 := eval% (catRows 16848 (row 13 36 36 P) 67 808)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block808n67eq : catRows 16848 (row 13 36 36 P) 67 808 = block808n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block875n68 := eval% (catRows 16848 (row 13 36 36 P) 68 875)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block875n68eq : catRows 16848 (row 13 36 36 P) 68 875 = block875n68 := by decide +kernel
def block808n135 := block808n67 + (block875n68 <<< 1128816)
theorem block808n135eq : catRows 16848 (row 13 36 36 P) 135 808 = block808n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 808 block808n67 block875n68 block808n67eq block875n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block943n67 := eval% (catRows 16848 (row 13 36 36 P) 67 943)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block943n67eq : catRows 16848 (row 13 36 36 P) 67 943 = block943n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1010n68 := eval% (catRows 16848 (row 13 36 36 P) 68 1010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1010n68eq : catRows 16848 (row 13 36 36 P) 68 1010 = block1010n68 := by decide +kernel
def block943n135 := block943n67 + (block1010n68 <<< 1128816)
theorem block943n135eq : catRows 16848 (row 13 36 36 P) 135 943 = block943n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 943 block943n67 block1010n68 block943n67eq block1010n68eq
def block808n270 := block808n135 + (block943n135 <<< 2274480)
theorem block808n270eq : catRows 16848 (row 13 36 36 P) 270 808 = block808n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 808 block808n135 block943n135 block808n135eq block943n135eq
def block539n539 := block539n269 + (block808n270 <<< 4532112)
theorem block539n539eq : catRows 16848 (row 13 36 36 P) 539 539 = block539n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 539 block539n269 block808n270 block539n269eq block808n270eq
def block0n1078 := block0n539 + (block539n539 <<< 9081072)
theorem block0n1078eq : catRows 16848 (row 13 36 36 P) 1078 0 = block0n1078 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 539 0 block0n539 block539n539 block0n539eq block539n539eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1078n67 := eval% (catRows 16848 (row 13 36 36 P) 67 1078)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1078n67eq : catRows 16848 (row 13 36 36 P) 67 1078 = block1078n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1145n67 := eval% (catRows 16848 (row 13 36 36 P) 67 1145)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1145n67eq : catRows 16848 (row 13 36 36 P) 67 1145 = block1145n67 := by decide +kernel
def block1078n134 := block1078n67 + (block1145n67 <<< 1128816)
theorem block1078n134eq : catRows 16848 (row 13 36 36 P) 134 1078 = block1078n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 1078 block1078n67 block1145n67 block1078n67eq block1145n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1212n67 := eval% (catRows 16848 (row 13 36 36 P) 67 1212)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1212n67eq : catRows 16848 (row 13 36 36 P) 67 1212 = block1212n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1279n68 := eval% (catRows 16848 (row 13 36 36 P) 68 1279)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1279n68eq : catRows 16848 (row 13 36 36 P) 68 1279 = block1279n68 := by decide +kernel
def block1212n135 := block1212n67 + (block1279n68 <<< 1128816)
theorem block1212n135eq : catRows 16848 (row 13 36 36 P) 135 1212 = block1212n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 1212 block1212n67 block1279n68 block1212n67eq block1279n68eq
def block1078n269 := block1078n134 + (block1212n135 <<< 2257632)
theorem block1078n269eq : catRows 16848 (row 13 36 36 P) 269 1078 = block1078n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 1078 block1078n134 block1212n135 block1078n134eq block1212n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1347n67 := eval% (catRows 16848 (row 13 36 36 P) 67 1347)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1347n67eq : catRows 16848 (row 13 36 36 P) 67 1347 = block1347n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1414n68 := eval% (catRows 16848 (row 13 36 36 P) 68 1414)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1414n68eq : catRows 16848 (row 13 36 36 P) 68 1414 = block1414n68 := by decide +kernel
def block1347n135 := block1347n67 + (block1414n68 <<< 1128816)
theorem block1347n135eq : catRows 16848 (row 13 36 36 P) 135 1347 = block1347n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 1347 block1347n67 block1414n68 block1347n67eq block1414n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1482n67 := eval% (catRows 16848 (row 13 36 36 P) 67 1482)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1482n67eq : catRows 16848 (row 13 36 36 P) 67 1482 = block1482n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1549n68 := eval% (catRows 16848 (row 13 36 36 P) 68 1549)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1549n68eq : catRows 16848 (row 13 36 36 P) 68 1549 = block1549n68 := by decide +kernel
def block1482n135 := block1482n67 + (block1549n68 <<< 1128816)
theorem block1482n135eq : catRows 16848 (row 13 36 36 P) 135 1482 = block1482n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 1482 block1482n67 block1549n68 block1482n67eq block1549n68eq
def block1347n270 := block1347n135 + (block1482n135 <<< 2274480)
theorem block1347n270eq : catRows 16848 (row 13 36 36 P) 270 1347 = block1347n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 1347 block1347n135 block1482n135 block1347n135eq block1482n135eq
def block1078n539 := block1078n269 + (block1347n270 <<< 4532112)
theorem block1078n539eq : catRows 16848 (row 13 36 36 P) 539 1078 = block1078n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 1078 block1078n269 block1347n270 block1078n269eq block1347n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1617n67 := eval% (catRows 16848 (row 13 36 36 P) 67 1617)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1617n67eq : catRows 16848 (row 13 36 36 P) 67 1617 = block1617n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1684n67 := eval% (catRows 16848 (row 13 36 36 P) 67 1684)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1684n67eq : catRows 16848 (row 13 36 36 P) 67 1684 = block1684n67 := by decide +kernel
def block1617n134 := block1617n67 + (block1684n67 <<< 1128816)
theorem block1617n134eq : catRows 16848 (row 13 36 36 P) 134 1617 = block1617n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 1617 block1617n67 block1684n67 block1617n67eq block1684n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1751n67 := eval% (catRows 16848 (row 13 36 36 P) 67 1751)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1751n67eq : catRows 16848 (row 13 36 36 P) 67 1751 = block1751n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1818n68 := eval% (catRows 16848 (row 13 36 36 P) 68 1818)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1818n68eq : catRows 16848 (row 13 36 36 P) 68 1818 = block1818n68 := by decide +kernel
def block1751n135 := block1751n67 + (block1818n68 <<< 1128816)
theorem block1751n135eq : catRows 16848 (row 13 36 36 P) 135 1751 = block1751n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 1751 block1751n67 block1818n68 block1751n67eq block1818n68eq
def block1617n269 := block1617n134 + (block1751n135 <<< 2257632)
theorem block1617n269eq : catRows 16848 (row 13 36 36 P) 269 1617 = block1617n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 1617 block1617n134 block1751n135 block1617n134eq block1751n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1886n67 := eval% (catRows 16848 (row 13 36 36 P) 67 1886)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1886n67eq : catRows 16848 (row 13 36 36 P) 67 1886 = block1886n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1953n68 := eval% (catRows 16848 (row 13 36 36 P) 68 1953)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1953n68eq : catRows 16848 (row 13 36 36 P) 68 1953 = block1953n68 := by decide +kernel
def block1886n135 := block1886n67 + (block1953n68 <<< 1128816)
theorem block1886n135eq : catRows 16848 (row 13 36 36 P) 135 1886 = block1886n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 1886 block1886n67 block1953n68 block1886n67eq block1953n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2021n67 := eval% (catRows 16848 (row 13 36 36 P) 67 2021)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2021n67eq : catRows 16848 (row 13 36 36 P) 67 2021 = block2021n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2088n68 := eval% (catRows 16848 (row 13 36 36 P) 68 2088)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2088n68eq : catRows 16848 (row 13 36 36 P) 68 2088 = block2088n68 := by decide +kernel
def block2021n135 := block2021n67 + (block2088n68 <<< 1128816)
theorem block2021n135eq : catRows 16848 (row 13 36 36 P) 135 2021 = block2021n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 2021 block2021n67 block2088n68 block2021n67eq block2088n68eq
def block1886n270 := block1886n135 + (block2021n135 <<< 2274480)
theorem block1886n270eq : catRows 16848 (row 13 36 36 P) 270 1886 = block1886n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 1886 block1886n135 block2021n135 block1886n135eq block2021n135eq
def block1617n539 := block1617n269 + (block1886n270 <<< 4532112)
theorem block1617n539eq : catRows 16848 (row 13 36 36 P) 539 1617 = block1617n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 1617 block1617n269 block1886n270 block1617n269eq block1886n270eq
def block1078n1078 := block1078n539 + (block1617n539 <<< 9081072)
theorem block1078n1078eq : catRows 16848 (row 13 36 36 P) 1078 1078 = block1078n1078 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 539 1078 block1078n539 block1617n539 block1078n539eq block1617n539eq
def block0n2156 := block0n1078 + (block1078n1078 <<< 18162144)
theorem block0n2156eq : catRows 16848 (row 13 36 36 P) 2156 0 = block0n2156 :=
  PivotSteps.join 16848 (row 13 36 36 P) 1078 1078 0 block0n1078 block1078n1078 block0n1078eq block1078n1078eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2156n67 := eval% (catRows 16848 (row 13 36 36 P) 67 2156)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2156n67eq : catRows 16848 (row 13 36 36 P) 67 2156 = block2156n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2223n67 := eval% (catRows 16848 (row 13 36 36 P) 67 2223)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2223n67eq : catRows 16848 (row 13 36 36 P) 67 2223 = block2223n67 := by decide +kernel
def block2156n134 := block2156n67 + (block2223n67 <<< 1128816)
theorem block2156n134eq : catRows 16848 (row 13 36 36 P) 134 2156 = block2156n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 2156 block2156n67 block2223n67 block2156n67eq block2223n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2290n67 := eval% (catRows 16848 (row 13 36 36 P) 67 2290)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2290n67eq : catRows 16848 (row 13 36 36 P) 67 2290 = block2290n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2357n68 := eval% (catRows 16848 (row 13 36 36 P) 68 2357)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2357n68eq : catRows 16848 (row 13 36 36 P) 68 2357 = block2357n68 := by decide +kernel
def block2290n135 := block2290n67 + (block2357n68 <<< 1128816)
theorem block2290n135eq : catRows 16848 (row 13 36 36 P) 135 2290 = block2290n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 2290 block2290n67 block2357n68 block2290n67eq block2357n68eq
def block2156n269 := block2156n134 + (block2290n135 <<< 2257632)
theorem block2156n269eq : catRows 16848 (row 13 36 36 P) 269 2156 = block2156n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 2156 block2156n134 block2290n135 block2156n134eq block2290n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2425n67 := eval% (catRows 16848 (row 13 36 36 P) 67 2425)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2425n67eq : catRows 16848 (row 13 36 36 P) 67 2425 = block2425n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2492n68 := eval% (catRows 16848 (row 13 36 36 P) 68 2492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2492n68eq : catRows 16848 (row 13 36 36 P) 68 2492 = block2492n68 := by decide +kernel
def block2425n135 := block2425n67 + (block2492n68 <<< 1128816)
theorem block2425n135eq : catRows 16848 (row 13 36 36 P) 135 2425 = block2425n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 2425 block2425n67 block2492n68 block2425n67eq block2492n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2560n67 := eval% (catRows 16848 (row 13 36 36 P) 67 2560)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2560n67eq : catRows 16848 (row 13 36 36 P) 67 2560 = block2560n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2627n68 := eval% (catRows 16848 (row 13 36 36 P) 68 2627)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2627n68eq : catRows 16848 (row 13 36 36 P) 68 2627 = block2627n68 := by decide +kernel
def block2560n135 := block2560n67 + (block2627n68 <<< 1128816)
theorem block2560n135eq : catRows 16848 (row 13 36 36 P) 135 2560 = block2560n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 2560 block2560n67 block2627n68 block2560n67eq block2627n68eq
def block2425n270 := block2425n135 + (block2560n135 <<< 2274480)
theorem block2425n270eq : catRows 16848 (row 13 36 36 P) 270 2425 = block2425n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 2425 block2425n135 block2560n135 block2425n135eq block2560n135eq
def block2156n539 := block2156n269 + (block2425n270 <<< 4532112)
theorem block2156n539eq : catRows 16848 (row 13 36 36 P) 539 2156 = block2156n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 2156 block2156n269 block2425n270 block2156n269eq block2425n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2695n67 := eval% (catRows 16848 (row 13 36 36 P) 67 2695)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2695n67eq : catRows 16848 (row 13 36 36 P) 67 2695 = block2695n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2762n67 := eval% (catRows 16848 (row 13 36 36 P) 67 2762)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2762n67eq : catRows 16848 (row 13 36 36 P) 67 2762 = block2762n67 := by decide +kernel
def block2695n134 := block2695n67 + (block2762n67 <<< 1128816)
theorem block2695n134eq : catRows 16848 (row 13 36 36 P) 134 2695 = block2695n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 2695 block2695n67 block2762n67 block2695n67eq block2762n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2829n67 := eval% (catRows 16848 (row 13 36 36 P) 67 2829)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2829n67eq : catRows 16848 (row 13 36 36 P) 67 2829 = block2829n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2896n68 := eval% (catRows 16848 (row 13 36 36 P) 68 2896)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2896n68eq : catRows 16848 (row 13 36 36 P) 68 2896 = block2896n68 := by decide +kernel
def block2829n135 := block2829n67 + (block2896n68 <<< 1128816)
theorem block2829n135eq : catRows 16848 (row 13 36 36 P) 135 2829 = block2829n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 2829 block2829n67 block2896n68 block2829n67eq block2896n68eq
def block2695n269 := block2695n134 + (block2829n135 <<< 2257632)
theorem block2695n269eq : catRows 16848 (row 13 36 36 P) 269 2695 = block2695n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 2695 block2695n134 block2829n135 block2695n134eq block2829n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2964n67 := eval% (catRows 16848 (row 13 36 36 P) 67 2964)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2964n67eq : catRows 16848 (row 13 36 36 P) 67 2964 = block2964n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3031n68 := eval% (catRows 16848 (row 13 36 36 P) 68 3031)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3031n68eq : catRows 16848 (row 13 36 36 P) 68 3031 = block3031n68 := by decide +kernel
def block2964n135 := block2964n67 + (block3031n68 <<< 1128816)
theorem block2964n135eq : catRows 16848 (row 13 36 36 P) 135 2964 = block2964n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 2964 block2964n67 block3031n68 block2964n67eq block3031n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3099n67 := eval% (catRows 16848 (row 13 36 36 P) 67 3099)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3099n67eq : catRows 16848 (row 13 36 36 P) 67 3099 = block3099n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3166n68 := eval% (catRows 16848 (row 13 36 36 P) 68 3166)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3166n68eq : catRows 16848 (row 13 36 36 P) 68 3166 = block3166n68 := by decide +kernel
def block3099n135 := block3099n67 + (block3166n68 <<< 1128816)
theorem block3099n135eq : catRows 16848 (row 13 36 36 P) 135 3099 = block3099n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 3099 block3099n67 block3166n68 block3099n67eq block3166n68eq
def block2964n270 := block2964n135 + (block3099n135 <<< 2274480)
theorem block2964n270eq : catRows 16848 (row 13 36 36 P) 270 2964 = block2964n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 2964 block2964n135 block3099n135 block2964n135eq block3099n135eq
def block2695n539 := block2695n269 + (block2964n270 <<< 4532112)
theorem block2695n539eq : catRows 16848 (row 13 36 36 P) 539 2695 = block2695n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 2695 block2695n269 block2964n270 block2695n269eq block2964n270eq
def block2156n1078 := block2156n539 + (block2695n539 <<< 9081072)
theorem block2156n1078eq : catRows 16848 (row 13 36 36 P) 1078 2156 = block2156n1078 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 539 2156 block2156n539 block2695n539 block2156n539eq block2695n539eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3234n67 := eval% (catRows 16848 (row 13 36 36 P) 67 3234)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3234n67eq : catRows 16848 (row 13 36 36 P) 67 3234 = block3234n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3301n67 := eval% (catRows 16848 (row 13 36 36 P) 67 3301)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3301n67eq : catRows 16848 (row 13 36 36 P) 67 3301 = block3301n67 := by decide +kernel
def block3234n134 := block3234n67 + (block3301n67 <<< 1128816)
theorem block3234n134eq : catRows 16848 (row 13 36 36 P) 134 3234 = block3234n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 3234 block3234n67 block3301n67 block3234n67eq block3301n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3368n67 := eval% (catRows 16848 (row 13 36 36 P) 67 3368)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3368n67eq : catRows 16848 (row 13 36 36 P) 67 3368 = block3368n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3435n68 := eval% (catRows 16848 (row 13 36 36 P) 68 3435)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3435n68eq : catRows 16848 (row 13 36 36 P) 68 3435 = block3435n68 := by decide +kernel
def block3368n135 := block3368n67 + (block3435n68 <<< 1128816)
theorem block3368n135eq : catRows 16848 (row 13 36 36 P) 135 3368 = block3368n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 3368 block3368n67 block3435n68 block3368n67eq block3435n68eq
def block3234n269 := block3234n134 + (block3368n135 <<< 2257632)
theorem block3234n269eq : catRows 16848 (row 13 36 36 P) 269 3234 = block3234n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 3234 block3234n134 block3368n135 block3234n134eq block3368n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3503n67 := eval% (catRows 16848 (row 13 36 36 P) 67 3503)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3503n67eq : catRows 16848 (row 13 36 36 P) 67 3503 = block3503n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3570n68 := eval% (catRows 16848 (row 13 36 36 P) 68 3570)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3570n68eq : catRows 16848 (row 13 36 36 P) 68 3570 = block3570n68 := by decide +kernel
def block3503n135 := block3503n67 + (block3570n68 <<< 1128816)
theorem block3503n135eq : catRows 16848 (row 13 36 36 P) 135 3503 = block3503n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 3503 block3503n67 block3570n68 block3503n67eq block3570n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3638n67 := eval% (catRows 16848 (row 13 36 36 P) 67 3638)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3638n67eq : catRows 16848 (row 13 36 36 P) 67 3638 = block3638n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3705n68 := eval% (catRows 16848 (row 13 36 36 P) 68 3705)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3705n68eq : catRows 16848 (row 13 36 36 P) 68 3705 = block3705n68 := by decide +kernel
def block3638n135 := block3638n67 + (block3705n68 <<< 1128816)
theorem block3638n135eq : catRows 16848 (row 13 36 36 P) 135 3638 = block3638n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 3638 block3638n67 block3705n68 block3638n67eq block3705n68eq
def block3503n270 := block3503n135 + (block3638n135 <<< 2274480)
theorem block3503n270eq : catRows 16848 (row 13 36 36 P) 270 3503 = block3503n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 3503 block3503n135 block3638n135 block3503n135eq block3638n135eq
def block3234n539 := block3234n269 + (block3503n270 <<< 4532112)
theorem block3234n539eq : catRows 16848 (row 13 36 36 P) 539 3234 = block3234n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 3234 block3234n269 block3503n270 block3234n269eq block3503n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3773n67 := eval% (catRows 16848 (row 13 36 36 P) 67 3773)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3773n67eq : catRows 16848 (row 13 36 36 P) 67 3773 = block3773n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3840n68 := eval% (catRows 16848 (row 13 36 36 P) 68 3840)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3840n68eq : catRows 16848 (row 13 36 36 P) 68 3840 = block3840n68 := by decide +kernel
def block3773n135 := block3773n67 + (block3840n68 <<< 1128816)
theorem block3773n135eq : catRows 16848 (row 13 36 36 P) 135 3773 = block3773n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 3773 block3773n67 block3840n68 block3773n67eq block3840n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3908n67 := eval% (catRows 16848 (row 13 36 36 P) 67 3908)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3908n67eq : catRows 16848 (row 13 36 36 P) 67 3908 = block3908n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3975n68 := eval% (catRows 16848 (row 13 36 36 P) 68 3975)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3975n68eq : catRows 16848 (row 13 36 36 P) 68 3975 = block3975n68 := by decide +kernel
def block3908n135 := block3908n67 + (block3975n68 <<< 1128816)
theorem block3908n135eq : catRows 16848 (row 13 36 36 P) 135 3908 = block3908n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 3908 block3908n67 block3975n68 block3908n67eq block3975n68eq
def block3773n270 := block3773n135 + (block3908n135 <<< 2274480)
theorem block3773n270eq : catRows 16848 (row 13 36 36 P) 270 3773 = block3773n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 3773 block3773n135 block3908n135 block3773n135eq block3908n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4043n67 := eval% (catRows 16848 (row 13 36 36 P) 67 4043)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4043n67eq : catRows 16848 (row 13 36 36 P) 67 4043 = block4043n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4110n68 := eval% (catRows 16848 (row 13 36 36 P) 68 4110)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4110n68eq : catRows 16848 (row 13 36 36 P) 68 4110 = block4110n68 := by decide +kernel
def block4043n135 := block4043n67 + (block4110n68 <<< 1128816)
theorem block4043n135eq : catRows 16848 (row 13 36 36 P) 135 4043 = block4043n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 4043 block4043n67 block4110n68 block4043n67eq block4110n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4178n67 := eval% (catRows 16848 (row 13 36 36 P) 67 4178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4178n67eq : catRows 16848 (row 13 36 36 P) 67 4178 = block4178n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4245n68 := eval% (catRows 16848 (row 13 36 36 P) 68 4245)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4245n68eq : catRows 16848 (row 13 36 36 P) 68 4245 = block4245n68 := by decide +kernel
def block4178n135 := block4178n67 + (block4245n68 <<< 1128816)
theorem block4178n135eq : catRows 16848 (row 13 36 36 P) 135 4178 = block4178n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 4178 block4178n67 block4245n68 block4178n67eq block4245n68eq
def block4043n270 := block4043n135 + (block4178n135 <<< 2274480)
theorem block4043n270eq : catRows 16848 (row 13 36 36 P) 270 4043 = block4043n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 4043 block4043n135 block4178n135 block4043n135eq block4178n135eq
def block3773n540 := block3773n270 + (block4043n270 <<< 4548960)
theorem block3773n540eq : catRows 16848 (row 13 36 36 P) 540 3773 = block3773n540 :=
  PivotSteps.join 16848 (row 13 36 36 P) 270 270 3773 block3773n270 block4043n270 block3773n270eq block4043n270eq
def block3234n1079 := block3234n539 + (block3773n540 <<< 9081072)
theorem block3234n1079eq : catRows 16848 (row 13 36 36 P) 1079 3234 = block3234n1079 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 540 3234 block3234n539 block3773n540 block3234n539eq block3773n540eq
def block2156n2157 := block2156n1078 + (block3234n1079 <<< 18162144)
theorem block2156n2157eq : catRows 16848 (row 13 36 36 P) 2157 2156 = block2156n2157 :=
  PivotSteps.join 16848 (row 13 36 36 P) 1078 1079 2156 block2156n1078 block3234n1079 block2156n1078eq block3234n1079eq
def block0n4313 := block0n2156 + (block2156n2157 <<< 36324288)
theorem block0n4313eq : catRows 16848 (row 13 36 36 P) 4313 0 = block0n4313 :=
  PivotSteps.join 16848 (row 13 36 36 P) 2156 2157 0 block0n2156 block2156n2157 block0n2156eq block2156n2157eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4313n67 := eval% (catRows 16848 (row 13 36 36 P) 67 4313)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4313n67eq : catRows 16848 (row 13 36 36 P) 67 4313 = block4313n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4380n67 := eval% (catRows 16848 (row 13 36 36 P) 67 4380)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4380n67eq : catRows 16848 (row 13 36 36 P) 67 4380 = block4380n67 := by decide +kernel
def block4313n134 := block4313n67 + (block4380n67 <<< 1128816)
theorem block4313n134eq : catRows 16848 (row 13 36 36 P) 134 4313 = block4313n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 4313 block4313n67 block4380n67 block4313n67eq block4380n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4447n67 := eval% (catRows 16848 (row 13 36 36 P) 67 4447)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4447n67eq : catRows 16848 (row 13 36 36 P) 67 4447 = block4447n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4514n68 := eval% (catRows 16848 (row 13 36 36 P) 68 4514)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4514n68eq : catRows 16848 (row 13 36 36 P) 68 4514 = block4514n68 := by decide +kernel
def block4447n135 := block4447n67 + (block4514n68 <<< 1128816)
theorem block4447n135eq : catRows 16848 (row 13 36 36 P) 135 4447 = block4447n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 4447 block4447n67 block4514n68 block4447n67eq block4514n68eq
def block4313n269 := block4313n134 + (block4447n135 <<< 2257632)
theorem block4313n269eq : catRows 16848 (row 13 36 36 P) 269 4313 = block4313n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 4313 block4313n134 block4447n135 block4313n134eq block4447n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4582n67 := eval% (catRows 16848 (row 13 36 36 P) 67 4582)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4582n67eq : catRows 16848 (row 13 36 36 P) 67 4582 = block4582n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4649n68 := eval% (catRows 16848 (row 13 36 36 P) 68 4649)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4649n68eq : catRows 16848 (row 13 36 36 P) 68 4649 = block4649n68 := by decide +kernel
def block4582n135 := block4582n67 + (block4649n68 <<< 1128816)
theorem block4582n135eq : catRows 16848 (row 13 36 36 P) 135 4582 = block4582n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 4582 block4582n67 block4649n68 block4582n67eq block4649n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4717n67 := eval% (catRows 16848 (row 13 36 36 P) 67 4717)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4717n67eq : catRows 16848 (row 13 36 36 P) 67 4717 = block4717n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4784n68 := eval% (catRows 16848 (row 13 36 36 P) 68 4784)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4784n68eq : catRows 16848 (row 13 36 36 P) 68 4784 = block4784n68 := by decide +kernel
def block4717n135 := block4717n67 + (block4784n68 <<< 1128816)
theorem block4717n135eq : catRows 16848 (row 13 36 36 P) 135 4717 = block4717n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 4717 block4717n67 block4784n68 block4717n67eq block4784n68eq
def block4582n270 := block4582n135 + (block4717n135 <<< 2274480)
theorem block4582n270eq : catRows 16848 (row 13 36 36 P) 270 4582 = block4582n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 4582 block4582n135 block4717n135 block4582n135eq block4717n135eq
def block4313n539 := block4313n269 + (block4582n270 <<< 4532112)
theorem block4313n539eq : catRows 16848 (row 13 36 36 P) 539 4313 = block4313n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 4313 block4313n269 block4582n270 block4313n269eq block4582n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4852n67 := eval% (catRows 16848 (row 13 36 36 P) 67 4852)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4852n67eq : catRows 16848 (row 13 36 36 P) 67 4852 = block4852n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4919n67 := eval% (catRows 16848 (row 13 36 36 P) 67 4919)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4919n67eq : catRows 16848 (row 13 36 36 P) 67 4919 = block4919n67 := by decide +kernel
def block4852n134 := block4852n67 + (block4919n67 <<< 1128816)
theorem block4852n134eq : catRows 16848 (row 13 36 36 P) 134 4852 = block4852n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 4852 block4852n67 block4919n67 block4852n67eq block4919n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4986n67 := eval% (catRows 16848 (row 13 36 36 P) 67 4986)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4986n67eq : catRows 16848 (row 13 36 36 P) 67 4986 = block4986n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5053n68 := eval% (catRows 16848 (row 13 36 36 P) 68 5053)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5053n68eq : catRows 16848 (row 13 36 36 P) 68 5053 = block5053n68 := by decide +kernel
def block4986n135 := block4986n67 + (block5053n68 <<< 1128816)
theorem block4986n135eq : catRows 16848 (row 13 36 36 P) 135 4986 = block4986n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 4986 block4986n67 block5053n68 block4986n67eq block5053n68eq
def block4852n269 := block4852n134 + (block4986n135 <<< 2257632)
theorem block4852n269eq : catRows 16848 (row 13 36 36 P) 269 4852 = block4852n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 4852 block4852n134 block4986n135 block4852n134eq block4986n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5121n67 := eval% (catRows 16848 (row 13 36 36 P) 67 5121)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5121n67eq : catRows 16848 (row 13 36 36 P) 67 5121 = block5121n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5188n68 := eval% (catRows 16848 (row 13 36 36 P) 68 5188)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5188n68eq : catRows 16848 (row 13 36 36 P) 68 5188 = block5188n68 := by decide +kernel
def block5121n135 := block5121n67 + (block5188n68 <<< 1128816)
theorem block5121n135eq : catRows 16848 (row 13 36 36 P) 135 5121 = block5121n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 5121 block5121n67 block5188n68 block5121n67eq block5188n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5256n67 := eval% (catRows 16848 (row 13 36 36 P) 67 5256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5256n67eq : catRows 16848 (row 13 36 36 P) 67 5256 = block5256n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5323n68 := eval% (catRows 16848 (row 13 36 36 P) 68 5323)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5323n68eq : catRows 16848 (row 13 36 36 P) 68 5323 = block5323n68 := by decide +kernel
def block5256n135 := block5256n67 + (block5323n68 <<< 1128816)
theorem block5256n135eq : catRows 16848 (row 13 36 36 P) 135 5256 = block5256n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 5256 block5256n67 block5323n68 block5256n67eq block5323n68eq
def block5121n270 := block5121n135 + (block5256n135 <<< 2274480)
theorem block5121n270eq : catRows 16848 (row 13 36 36 P) 270 5121 = block5121n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 5121 block5121n135 block5256n135 block5121n135eq block5256n135eq
def block4852n539 := block4852n269 + (block5121n270 <<< 4532112)
theorem block4852n539eq : catRows 16848 (row 13 36 36 P) 539 4852 = block4852n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 4852 block4852n269 block5121n270 block4852n269eq block5121n270eq
def block4313n1078 := block4313n539 + (block4852n539 <<< 9081072)
theorem block4313n1078eq : catRows 16848 (row 13 36 36 P) 1078 4313 = block4313n1078 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 539 4313 block4313n539 block4852n539 block4313n539eq block4852n539eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5391n67 := eval% (catRows 16848 (row 13 36 36 P) 67 5391)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5391n67eq : catRows 16848 (row 13 36 36 P) 67 5391 = block5391n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5458n67 := eval% (catRows 16848 (row 13 36 36 P) 67 5458)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5458n67eq : catRows 16848 (row 13 36 36 P) 67 5458 = block5458n67 := by decide +kernel
def block5391n134 := block5391n67 + (block5458n67 <<< 1128816)
theorem block5391n134eq : catRows 16848 (row 13 36 36 P) 134 5391 = block5391n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 5391 block5391n67 block5458n67 block5391n67eq block5458n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5525n67 := eval% (catRows 16848 (row 13 36 36 P) 67 5525)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5525n67eq : catRows 16848 (row 13 36 36 P) 67 5525 = block5525n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5592n68 := eval% (catRows 16848 (row 13 36 36 P) 68 5592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5592n68eq : catRows 16848 (row 13 36 36 P) 68 5592 = block5592n68 := by decide +kernel
def block5525n135 := block5525n67 + (block5592n68 <<< 1128816)
theorem block5525n135eq : catRows 16848 (row 13 36 36 P) 135 5525 = block5525n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 5525 block5525n67 block5592n68 block5525n67eq block5592n68eq
def block5391n269 := block5391n134 + (block5525n135 <<< 2257632)
theorem block5391n269eq : catRows 16848 (row 13 36 36 P) 269 5391 = block5391n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 5391 block5391n134 block5525n135 block5391n134eq block5525n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5660n67 := eval% (catRows 16848 (row 13 36 36 P) 67 5660)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5660n67eq : catRows 16848 (row 13 36 36 P) 67 5660 = block5660n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5727n68 := eval% (catRows 16848 (row 13 36 36 P) 68 5727)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5727n68eq : catRows 16848 (row 13 36 36 P) 68 5727 = block5727n68 := by decide +kernel
def block5660n135 := block5660n67 + (block5727n68 <<< 1128816)
theorem block5660n135eq : catRows 16848 (row 13 36 36 P) 135 5660 = block5660n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 5660 block5660n67 block5727n68 block5660n67eq block5727n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5795n67 := eval% (catRows 16848 (row 13 36 36 P) 67 5795)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5795n67eq : catRows 16848 (row 13 36 36 P) 67 5795 = block5795n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5862n68 := eval% (catRows 16848 (row 13 36 36 P) 68 5862)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5862n68eq : catRows 16848 (row 13 36 36 P) 68 5862 = block5862n68 := by decide +kernel
def block5795n135 := block5795n67 + (block5862n68 <<< 1128816)
theorem block5795n135eq : catRows 16848 (row 13 36 36 P) 135 5795 = block5795n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 5795 block5795n67 block5862n68 block5795n67eq block5862n68eq
def block5660n270 := block5660n135 + (block5795n135 <<< 2274480)
theorem block5660n270eq : catRows 16848 (row 13 36 36 P) 270 5660 = block5660n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 5660 block5660n135 block5795n135 block5660n135eq block5795n135eq
def block5391n539 := block5391n269 + (block5660n270 <<< 4532112)
theorem block5391n539eq : catRows 16848 (row 13 36 36 P) 539 5391 = block5391n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 5391 block5391n269 block5660n270 block5391n269eq block5660n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5930n67 := eval% (catRows 16848 (row 13 36 36 P) 67 5930)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5930n67eq : catRows 16848 (row 13 36 36 P) 67 5930 = block5930n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5997n68 := eval% (catRows 16848 (row 13 36 36 P) 68 5997)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5997n68eq : catRows 16848 (row 13 36 36 P) 68 5997 = block5997n68 := by decide +kernel
def block5930n135 := block5930n67 + (block5997n68 <<< 1128816)
theorem block5930n135eq : catRows 16848 (row 13 36 36 P) 135 5930 = block5930n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 5930 block5930n67 block5997n68 block5930n67eq block5997n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6065n67 := eval% (catRows 16848 (row 13 36 36 P) 67 6065)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6065n67eq : catRows 16848 (row 13 36 36 P) 67 6065 = block6065n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6132n68 := eval% (catRows 16848 (row 13 36 36 P) 68 6132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6132n68eq : catRows 16848 (row 13 36 36 P) 68 6132 = block6132n68 := by decide +kernel
def block6065n135 := block6065n67 + (block6132n68 <<< 1128816)
theorem block6065n135eq : catRows 16848 (row 13 36 36 P) 135 6065 = block6065n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 6065 block6065n67 block6132n68 block6065n67eq block6132n68eq
def block5930n270 := block5930n135 + (block6065n135 <<< 2274480)
theorem block5930n270eq : catRows 16848 (row 13 36 36 P) 270 5930 = block5930n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 5930 block5930n135 block6065n135 block5930n135eq block6065n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6200n67 := eval% (catRows 16848 (row 13 36 36 P) 67 6200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6200n67eq : catRows 16848 (row 13 36 36 P) 67 6200 = block6200n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6267n68 := eval% (catRows 16848 (row 13 36 36 P) 68 6267)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6267n68eq : catRows 16848 (row 13 36 36 P) 68 6267 = block6267n68 := by decide +kernel
def block6200n135 := block6200n67 + (block6267n68 <<< 1128816)
theorem block6200n135eq : catRows 16848 (row 13 36 36 P) 135 6200 = block6200n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 6200 block6200n67 block6267n68 block6200n67eq block6267n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6335n67 := eval% (catRows 16848 (row 13 36 36 P) 67 6335)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6335n67eq : catRows 16848 (row 13 36 36 P) 67 6335 = block6335n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6402n68 := eval% (catRows 16848 (row 13 36 36 P) 68 6402)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6402n68eq : catRows 16848 (row 13 36 36 P) 68 6402 = block6402n68 := by decide +kernel
def block6335n135 := block6335n67 + (block6402n68 <<< 1128816)
theorem block6335n135eq : catRows 16848 (row 13 36 36 P) 135 6335 = block6335n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 6335 block6335n67 block6402n68 block6335n67eq block6402n68eq
def block6200n270 := block6200n135 + (block6335n135 <<< 2274480)
theorem block6200n270eq : catRows 16848 (row 13 36 36 P) 270 6200 = block6200n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 6200 block6200n135 block6335n135 block6200n135eq block6335n135eq
def block5930n540 := block5930n270 + (block6200n270 <<< 4548960)
theorem block5930n540eq : catRows 16848 (row 13 36 36 P) 540 5930 = block5930n540 :=
  PivotSteps.join 16848 (row 13 36 36 P) 270 270 5930 block5930n270 block6200n270 block5930n270eq block6200n270eq
def block5391n1079 := block5391n539 + (block5930n540 <<< 9081072)
theorem block5391n1079eq : catRows 16848 (row 13 36 36 P) 1079 5391 = block5391n1079 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 540 5391 block5391n539 block5930n540 block5391n539eq block5930n540eq
def block4313n2157 := block4313n1078 + (block5391n1079 <<< 18162144)
theorem block4313n2157eq : catRows 16848 (row 13 36 36 P) 2157 4313 = block4313n2157 :=
  PivotSteps.join 16848 (row 13 36 36 P) 1078 1079 4313 block4313n1078 block5391n1079 block4313n1078eq block5391n1079eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6470n67 := eval% (catRows 16848 (row 13 36 36 P) 67 6470)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6470n67eq : catRows 16848 (row 13 36 36 P) 67 6470 = block6470n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6537n67 := eval% (catRows 16848 (row 13 36 36 P) 67 6537)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6537n67eq : catRows 16848 (row 13 36 36 P) 67 6537 = block6537n67 := by decide +kernel
def block6470n134 := block6470n67 + (block6537n67 <<< 1128816)
theorem block6470n134eq : catRows 16848 (row 13 36 36 P) 134 6470 = block6470n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 6470 block6470n67 block6537n67 block6470n67eq block6537n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6604n67 := eval% (catRows 16848 (row 13 36 36 P) 67 6604)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6604n67eq : catRows 16848 (row 13 36 36 P) 67 6604 = block6604n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6671n68 := eval% (catRows 16848 (row 13 36 36 P) 68 6671)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6671n68eq : catRows 16848 (row 13 36 36 P) 68 6671 = block6671n68 := by decide +kernel
def block6604n135 := block6604n67 + (block6671n68 <<< 1128816)
theorem block6604n135eq : catRows 16848 (row 13 36 36 P) 135 6604 = block6604n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 6604 block6604n67 block6671n68 block6604n67eq block6671n68eq
def block6470n269 := block6470n134 + (block6604n135 <<< 2257632)
theorem block6470n269eq : catRows 16848 (row 13 36 36 P) 269 6470 = block6470n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 6470 block6470n134 block6604n135 block6470n134eq block6604n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6739n67 := eval% (catRows 16848 (row 13 36 36 P) 67 6739)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6739n67eq : catRows 16848 (row 13 36 36 P) 67 6739 = block6739n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6806n68 := eval% (catRows 16848 (row 13 36 36 P) 68 6806)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6806n68eq : catRows 16848 (row 13 36 36 P) 68 6806 = block6806n68 := by decide +kernel
def block6739n135 := block6739n67 + (block6806n68 <<< 1128816)
theorem block6739n135eq : catRows 16848 (row 13 36 36 P) 135 6739 = block6739n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 6739 block6739n67 block6806n68 block6739n67eq block6806n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6874n67 := eval% (catRows 16848 (row 13 36 36 P) 67 6874)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6874n67eq : catRows 16848 (row 13 36 36 P) 67 6874 = block6874n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6941n68 := eval% (catRows 16848 (row 13 36 36 P) 68 6941)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6941n68eq : catRows 16848 (row 13 36 36 P) 68 6941 = block6941n68 := by decide +kernel
def block6874n135 := block6874n67 + (block6941n68 <<< 1128816)
theorem block6874n135eq : catRows 16848 (row 13 36 36 P) 135 6874 = block6874n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 6874 block6874n67 block6941n68 block6874n67eq block6941n68eq
def block6739n270 := block6739n135 + (block6874n135 <<< 2274480)
theorem block6739n270eq : catRows 16848 (row 13 36 36 P) 270 6739 = block6739n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 6739 block6739n135 block6874n135 block6739n135eq block6874n135eq
def block6470n539 := block6470n269 + (block6739n270 <<< 4532112)
theorem block6470n539eq : catRows 16848 (row 13 36 36 P) 539 6470 = block6470n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 6470 block6470n269 block6739n270 block6470n269eq block6739n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7009n67 := eval% (catRows 16848 (row 13 36 36 P) 67 7009)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7009n67eq : catRows 16848 (row 13 36 36 P) 67 7009 = block7009n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7076n67 := eval% (catRows 16848 (row 13 36 36 P) 67 7076)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7076n67eq : catRows 16848 (row 13 36 36 P) 67 7076 = block7076n67 := by decide +kernel
def block7009n134 := block7009n67 + (block7076n67 <<< 1128816)
theorem block7009n134eq : catRows 16848 (row 13 36 36 P) 134 7009 = block7009n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 7009 block7009n67 block7076n67 block7009n67eq block7076n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7143n67 := eval% (catRows 16848 (row 13 36 36 P) 67 7143)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7143n67eq : catRows 16848 (row 13 36 36 P) 67 7143 = block7143n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7210n68 := eval% (catRows 16848 (row 13 36 36 P) 68 7210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7210n68eq : catRows 16848 (row 13 36 36 P) 68 7210 = block7210n68 := by decide +kernel
def block7143n135 := block7143n67 + (block7210n68 <<< 1128816)
theorem block7143n135eq : catRows 16848 (row 13 36 36 P) 135 7143 = block7143n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 7143 block7143n67 block7210n68 block7143n67eq block7210n68eq
def block7009n269 := block7009n134 + (block7143n135 <<< 2257632)
theorem block7009n269eq : catRows 16848 (row 13 36 36 P) 269 7009 = block7009n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 7009 block7009n134 block7143n135 block7009n134eq block7143n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7278n67 := eval% (catRows 16848 (row 13 36 36 P) 67 7278)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7278n67eq : catRows 16848 (row 13 36 36 P) 67 7278 = block7278n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7345n68 := eval% (catRows 16848 (row 13 36 36 P) 68 7345)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7345n68eq : catRows 16848 (row 13 36 36 P) 68 7345 = block7345n68 := by decide +kernel
def block7278n135 := block7278n67 + (block7345n68 <<< 1128816)
theorem block7278n135eq : catRows 16848 (row 13 36 36 P) 135 7278 = block7278n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 7278 block7278n67 block7345n68 block7278n67eq block7345n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7413n67 := eval% (catRows 16848 (row 13 36 36 P) 67 7413)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7413n67eq : catRows 16848 (row 13 36 36 P) 67 7413 = block7413n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7480n68 := eval% (catRows 16848 (row 13 36 36 P) 68 7480)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7480n68eq : catRows 16848 (row 13 36 36 P) 68 7480 = block7480n68 := by decide +kernel
def block7413n135 := block7413n67 + (block7480n68 <<< 1128816)
theorem block7413n135eq : catRows 16848 (row 13 36 36 P) 135 7413 = block7413n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 7413 block7413n67 block7480n68 block7413n67eq block7480n68eq
def block7278n270 := block7278n135 + (block7413n135 <<< 2274480)
theorem block7278n270eq : catRows 16848 (row 13 36 36 P) 270 7278 = block7278n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 7278 block7278n135 block7413n135 block7278n135eq block7413n135eq
def block7009n539 := block7009n269 + (block7278n270 <<< 4532112)
theorem block7009n539eq : catRows 16848 (row 13 36 36 P) 539 7009 = block7009n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 7009 block7009n269 block7278n270 block7009n269eq block7278n270eq
def block6470n1078 := block6470n539 + (block7009n539 <<< 9081072)
theorem block6470n1078eq : catRows 16848 (row 13 36 36 P) 1078 6470 = block6470n1078 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 539 6470 block6470n539 block7009n539 block6470n539eq block7009n539eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7548n67 := eval% (catRows 16848 (row 13 36 36 P) 67 7548)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7548n67eq : catRows 16848 (row 13 36 36 P) 67 7548 = block7548n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7615n67 := eval% (catRows 16848 (row 13 36 36 P) 67 7615)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7615n67eq : catRows 16848 (row 13 36 36 P) 67 7615 = block7615n67 := by decide +kernel
def block7548n134 := block7548n67 + (block7615n67 <<< 1128816)
theorem block7548n134eq : catRows 16848 (row 13 36 36 P) 134 7548 = block7548n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 7548 block7548n67 block7615n67 block7548n67eq block7615n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7682n67 := eval% (catRows 16848 (row 13 36 36 P) 67 7682)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7682n67eq : catRows 16848 (row 13 36 36 P) 67 7682 = block7682n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7749n68 := eval% (catRows 16848 (row 13 36 36 P) 68 7749)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7749n68eq : catRows 16848 (row 13 36 36 P) 68 7749 = block7749n68 := by decide +kernel
def block7682n135 := block7682n67 + (block7749n68 <<< 1128816)
theorem block7682n135eq : catRows 16848 (row 13 36 36 P) 135 7682 = block7682n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 7682 block7682n67 block7749n68 block7682n67eq block7749n68eq
def block7548n269 := block7548n134 + (block7682n135 <<< 2257632)
theorem block7548n269eq : catRows 16848 (row 13 36 36 P) 269 7548 = block7548n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 7548 block7548n134 block7682n135 block7548n134eq block7682n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7817n67 := eval% (catRows 16848 (row 13 36 36 P) 67 7817)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7817n67eq : catRows 16848 (row 13 36 36 P) 67 7817 = block7817n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7884n68 := eval% (catRows 16848 (row 13 36 36 P) 68 7884)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7884n68eq : catRows 16848 (row 13 36 36 P) 68 7884 = block7884n68 := by decide +kernel
def block7817n135 := block7817n67 + (block7884n68 <<< 1128816)
theorem block7817n135eq : catRows 16848 (row 13 36 36 P) 135 7817 = block7817n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 7817 block7817n67 block7884n68 block7817n67eq block7884n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7952n67 := eval% (catRows 16848 (row 13 36 36 P) 67 7952)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7952n67eq : catRows 16848 (row 13 36 36 P) 67 7952 = block7952n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8019n68 := eval% (catRows 16848 (row 13 36 36 P) 68 8019)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8019n68eq : catRows 16848 (row 13 36 36 P) 68 8019 = block8019n68 := by decide +kernel
def block7952n135 := block7952n67 + (block8019n68 <<< 1128816)
theorem block7952n135eq : catRows 16848 (row 13 36 36 P) 135 7952 = block7952n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 7952 block7952n67 block8019n68 block7952n67eq block8019n68eq
def block7817n270 := block7817n135 + (block7952n135 <<< 2274480)
theorem block7817n270eq : catRows 16848 (row 13 36 36 P) 270 7817 = block7817n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 7817 block7817n135 block7952n135 block7817n135eq block7952n135eq
def block7548n539 := block7548n269 + (block7817n270 <<< 4532112)
theorem block7548n539eq : catRows 16848 (row 13 36 36 P) 539 7548 = block7548n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 7548 block7548n269 block7817n270 block7548n269eq block7817n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8087n67 := eval% (catRows 16848 (row 13 36 36 P) 67 8087)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8087n67eq : catRows 16848 (row 13 36 36 P) 67 8087 = block8087n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8154n68 := eval% (catRows 16848 (row 13 36 36 P) 68 8154)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8154n68eq : catRows 16848 (row 13 36 36 P) 68 8154 = block8154n68 := by decide +kernel
def block8087n135 := block8087n67 + (block8154n68 <<< 1128816)
theorem block8087n135eq : catRows 16848 (row 13 36 36 P) 135 8087 = block8087n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 8087 block8087n67 block8154n68 block8087n67eq block8154n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8222n67 := eval% (catRows 16848 (row 13 36 36 P) 67 8222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8222n67eq : catRows 16848 (row 13 36 36 P) 67 8222 = block8222n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8289n68 := eval% (catRows 16848 (row 13 36 36 P) 68 8289)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8289n68eq : catRows 16848 (row 13 36 36 P) 68 8289 = block8289n68 := by decide +kernel
def block8222n135 := block8222n67 + (block8289n68 <<< 1128816)
theorem block8222n135eq : catRows 16848 (row 13 36 36 P) 135 8222 = block8222n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 8222 block8222n67 block8289n68 block8222n67eq block8289n68eq
def block8087n270 := block8087n135 + (block8222n135 <<< 2274480)
theorem block8087n270eq : catRows 16848 (row 13 36 36 P) 270 8087 = block8087n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 8087 block8087n135 block8222n135 block8087n135eq block8222n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8357n67 := eval% (catRows 16848 (row 13 36 36 P) 67 8357)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8357n67eq : catRows 16848 (row 13 36 36 P) 67 8357 = block8357n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8424n68 := eval% (catRows 16848 (row 13 36 36 P) 68 8424)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8424n68eq : catRows 16848 (row 13 36 36 P) 68 8424 = block8424n68 := by decide +kernel
def block8357n135 := block8357n67 + (block8424n68 <<< 1128816)
theorem block8357n135eq : catRows 16848 (row 13 36 36 P) 135 8357 = block8357n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 8357 block8357n67 block8424n68 block8357n67eq block8424n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8492n67 := eval% (catRows 16848 (row 13 36 36 P) 67 8492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8492n67eq : catRows 16848 (row 13 36 36 P) 67 8492 = block8492n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8559n68 := eval% (catRows 16848 (row 13 36 36 P) 68 8559)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8559n68eq : catRows 16848 (row 13 36 36 P) 68 8559 = block8559n68 := by decide +kernel
def block8492n135 := block8492n67 + (block8559n68 <<< 1128816)
theorem block8492n135eq : catRows 16848 (row 13 36 36 P) 135 8492 = block8492n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 8492 block8492n67 block8559n68 block8492n67eq block8559n68eq
def block8357n270 := block8357n135 + (block8492n135 <<< 2274480)
theorem block8357n270eq : catRows 16848 (row 13 36 36 P) 270 8357 = block8357n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 8357 block8357n135 block8492n135 block8357n135eq block8492n135eq
def block8087n540 := block8087n270 + (block8357n270 <<< 4548960)
theorem block8087n540eq : catRows 16848 (row 13 36 36 P) 540 8087 = block8087n540 :=
  PivotSteps.join 16848 (row 13 36 36 P) 270 270 8087 block8087n270 block8357n270 block8087n270eq block8357n270eq
def block7548n1079 := block7548n539 + (block8087n540 <<< 9081072)
theorem block7548n1079eq : catRows 16848 (row 13 36 36 P) 1079 7548 = block7548n1079 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 540 7548 block7548n539 block8087n540 block7548n539eq block8087n540eq
def block6470n2157 := block6470n1078 + (block7548n1079 <<< 18162144)
theorem block6470n2157eq : catRows 16848 (row 13 36 36 P) 2157 6470 = block6470n2157 :=
  PivotSteps.join 16848 (row 13 36 36 P) 1078 1079 6470 block6470n1078 block7548n1079 block6470n1078eq block7548n1079eq
def block4313n4314 := block4313n2157 + (block6470n2157 <<< 36341136)
theorem block4313n4314eq : catRows 16848 (row 13 36 36 P) 4314 4313 = block4313n4314 :=
  PivotSteps.join 16848 (row 13 36 36 P) 2157 2157 4313 block4313n2157 block6470n2157 block4313n2157eq block6470n2157eq
def block0n8627 := block0n4313 + (block4313n4314 <<< 72665424)
theorem block0n8627eq : catRows 16848 (row 13 36 36 P) 8627 0 = block0n8627 :=
  PivotSteps.join 16848 (row 13 36 36 P) 4313 4314 0 block0n4313 block4313n4314 block0n4313eq block4313n4314eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8627n67 := eval% (catRows 16848 (row 13 36 36 P) 67 8627)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8627n67eq : catRows 16848 (row 13 36 36 P) 67 8627 = block8627n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8694n67 := eval% (catRows 16848 (row 13 36 36 P) 67 8694)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8694n67eq : catRows 16848 (row 13 36 36 P) 67 8694 = block8694n67 := by decide +kernel
def block8627n134 := block8627n67 + (block8694n67 <<< 1128816)
theorem block8627n134eq : catRows 16848 (row 13 36 36 P) 134 8627 = block8627n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 8627 block8627n67 block8694n67 block8627n67eq block8694n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8761n67 := eval% (catRows 16848 (row 13 36 36 P) 67 8761)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8761n67eq : catRows 16848 (row 13 36 36 P) 67 8761 = block8761n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8828n68 := eval% (catRows 16848 (row 13 36 36 P) 68 8828)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8828n68eq : catRows 16848 (row 13 36 36 P) 68 8828 = block8828n68 := by decide +kernel
def block8761n135 := block8761n67 + (block8828n68 <<< 1128816)
theorem block8761n135eq : catRows 16848 (row 13 36 36 P) 135 8761 = block8761n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 8761 block8761n67 block8828n68 block8761n67eq block8828n68eq
def block8627n269 := block8627n134 + (block8761n135 <<< 2257632)
theorem block8627n269eq : catRows 16848 (row 13 36 36 P) 269 8627 = block8627n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 8627 block8627n134 block8761n135 block8627n134eq block8761n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8896n67 := eval% (catRows 16848 (row 13 36 36 P) 67 8896)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8896n67eq : catRows 16848 (row 13 36 36 P) 67 8896 = block8896n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8963n68 := eval% (catRows 16848 (row 13 36 36 P) 68 8963)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8963n68eq : catRows 16848 (row 13 36 36 P) 68 8963 = block8963n68 := by decide +kernel
def block8896n135 := block8896n67 + (block8963n68 <<< 1128816)
theorem block8896n135eq : catRows 16848 (row 13 36 36 P) 135 8896 = block8896n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 8896 block8896n67 block8963n68 block8896n67eq block8963n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9031n67 := eval% (catRows 16848 (row 13 36 36 P) 67 9031)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9031n67eq : catRows 16848 (row 13 36 36 P) 67 9031 = block9031n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9098n68 := eval% (catRows 16848 (row 13 36 36 P) 68 9098)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9098n68eq : catRows 16848 (row 13 36 36 P) 68 9098 = block9098n68 := by decide +kernel
def block9031n135 := block9031n67 + (block9098n68 <<< 1128816)
theorem block9031n135eq : catRows 16848 (row 13 36 36 P) 135 9031 = block9031n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 9031 block9031n67 block9098n68 block9031n67eq block9098n68eq
def block8896n270 := block8896n135 + (block9031n135 <<< 2274480)
theorem block8896n270eq : catRows 16848 (row 13 36 36 P) 270 8896 = block8896n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 8896 block8896n135 block9031n135 block8896n135eq block9031n135eq
def block8627n539 := block8627n269 + (block8896n270 <<< 4532112)
theorem block8627n539eq : catRows 16848 (row 13 36 36 P) 539 8627 = block8627n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 8627 block8627n269 block8896n270 block8627n269eq block8896n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9166n67 := eval% (catRows 16848 (row 13 36 36 P) 67 9166)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9166n67eq : catRows 16848 (row 13 36 36 P) 67 9166 = block9166n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9233n67 := eval% (catRows 16848 (row 13 36 36 P) 67 9233)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9233n67eq : catRows 16848 (row 13 36 36 P) 67 9233 = block9233n67 := by decide +kernel
def block9166n134 := block9166n67 + (block9233n67 <<< 1128816)
theorem block9166n134eq : catRows 16848 (row 13 36 36 P) 134 9166 = block9166n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 9166 block9166n67 block9233n67 block9166n67eq block9233n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9300n67 := eval% (catRows 16848 (row 13 36 36 P) 67 9300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9300n67eq : catRows 16848 (row 13 36 36 P) 67 9300 = block9300n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9367n68 := eval% (catRows 16848 (row 13 36 36 P) 68 9367)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9367n68eq : catRows 16848 (row 13 36 36 P) 68 9367 = block9367n68 := by decide +kernel
def block9300n135 := block9300n67 + (block9367n68 <<< 1128816)
theorem block9300n135eq : catRows 16848 (row 13 36 36 P) 135 9300 = block9300n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 9300 block9300n67 block9367n68 block9300n67eq block9367n68eq
def block9166n269 := block9166n134 + (block9300n135 <<< 2257632)
theorem block9166n269eq : catRows 16848 (row 13 36 36 P) 269 9166 = block9166n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 9166 block9166n134 block9300n135 block9166n134eq block9300n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9435n67 := eval% (catRows 16848 (row 13 36 36 P) 67 9435)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9435n67eq : catRows 16848 (row 13 36 36 P) 67 9435 = block9435n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9502n68 := eval% (catRows 16848 (row 13 36 36 P) 68 9502)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9502n68eq : catRows 16848 (row 13 36 36 P) 68 9502 = block9502n68 := by decide +kernel
def block9435n135 := block9435n67 + (block9502n68 <<< 1128816)
theorem block9435n135eq : catRows 16848 (row 13 36 36 P) 135 9435 = block9435n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 9435 block9435n67 block9502n68 block9435n67eq block9502n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9570n67 := eval% (catRows 16848 (row 13 36 36 P) 67 9570)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9570n67eq : catRows 16848 (row 13 36 36 P) 67 9570 = block9570n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9637n68 := eval% (catRows 16848 (row 13 36 36 P) 68 9637)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9637n68eq : catRows 16848 (row 13 36 36 P) 68 9637 = block9637n68 := by decide +kernel
def block9570n135 := block9570n67 + (block9637n68 <<< 1128816)
theorem block9570n135eq : catRows 16848 (row 13 36 36 P) 135 9570 = block9570n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 9570 block9570n67 block9637n68 block9570n67eq block9637n68eq
def block9435n270 := block9435n135 + (block9570n135 <<< 2274480)
theorem block9435n270eq : catRows 16848 (row 13 36 36 P) 270 9435 = block9435n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 9435 block9435n135 block9570n135 block9435n135eq block9570n135eq
def block9166n539 := block9166n269 + (block9435n270 <<< 4532112)
theorem block9166n539eq : catRows 16848 (row 13 36 36 P) 539 9166 = block9166n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 9166 block9166n269 block9435n270 block9166n269eq block9435n270eq
def block8627n1078 := block8627n539 + (block9166n539 <<< 9081072)
theorem block8627n1078eq : catRows 16848 (row 13 36 36 P) 1078 8627 = block8627n1078 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 539 8627 block8627n539 block9166n539 block8627n539eq block9166n539eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9705n67 := eval% (catRows 16848 (row 13 36 36 P) 67 9705)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9705n67eq : catRows 16848 (row 13 36 36 P) 67 9705 = block9705n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9772n67 := eval% (catRows 16848 (row 13 36 36 P) 67 9772)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9772n67eq : catRows 16848 (row 13 36 36 P) 67 9772 = block9772n67 := by decide +kernel
def block9705n134 := block9705n67 + (block9772n67 <<< 1128816)
theorem block9705n134eq : catRows 16848 (row 13 36 36 P) 134 9705 = block9705n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 9705 block9705n67 block9772n67 block9705n67eq block9772n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9839n67 := eval% (catRows 16848 (row 13 36 36 P) 67 9839)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9839n67eq : catRows 16848 (row 13 36 36 P) 67 9839 = block9839n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9906n68 := eval% (catRows 16848 (row 13 36 36 P) 68 9906)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9906n68eq : catRows 16848 (row 13 36 36 P) 68 9906 = block9906n68 := by decide +kernel
def block9839n135 := block9839n67 + (block9906n68 <<< 1128816)
theorem block9839n135eq : catRows 16848 (row 13 36 36 P) 135 9839 = block9839n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 9839 block9839n67 block9906n68 block9839n67eq block9906n68eq
def block9705n269 := block9705n134 + (block9839n135 <<< 2257632)
theorem block9705n269eq : catRows 16848 (row 13 36 36 P) 269 9705 = block9705n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 9705 block9705n134 block9839n135 block9705n134eq block9839n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9974n67 := eval% (catRows 16848 (row 13 36 36 P) 67 9974)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9974n67eq : catRows 16848 (row 13 36 36 P) 67 9974 = block9974n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10041n68 := eval% (catRows 16848 (row 13 36 36 P) 68 10041)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10041n68eq : catRows 16848 (row 13 36 36 P) 68 10041 = block10041n68 := by decide +kernel
def block9974n135 := block9974n67 + (block10041n68 <<< 1128816)
theorem block9974n135eq : catRows 16848 (row 13 36 36 P) 135 9974 = block9974n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 9974 block9974n67 block10041n68 block9974n67eq block10041n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10109n67 := eval% (catRows 16848 (row 13 36 36 P) 67 10109)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10109n67eq : catRows 16848 (row 13 36 36 P) 67 10109 = block10109n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10176n68 := eval% (catRows 16848 (row 13 36 36 P) 68 10176)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10176n68eq : catRows 16848 (row 13 36 36 P) 68 10176 = block10176n68 := by decide +kernel
def block10109n135 := block10109n67 + (block10176n68 <<< 1128816)
theorem block10109n135eq : catRows 16848 (row 13 36 36 P) 135 10109 = block10109n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 10109 block10109n67 block10176n68 block10109n67eq block10176n68eq
def block9974n270 := block9974n135 + (block10109n135 <<< 2274480)
theorem block9974n270eq : catRows 16848 (row 13 36 36 P) 270 9974 = block9974n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 9974 block9974n135 block10109n135 block9974n135eq block10109n135eq
def block9705n539 := block9705n269 + (block9974n270 <<< 4532112)
theorem block9705n539eq : catRows 16848 (row 13 36 36 P) 539 9705 = block9705n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 9705 block9705n269 block9974n270 block9705n269eq block9974n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10244n67 := eval% (catRows 16848 (row 13 36 36 P) 67 10244)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10244n67eq : catRows 16848 (row 13 36 36 P) 67 10244 = block10244n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10311n68 := eval% (catRows 16848 (row 13 36 36 P) 68 10311)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10311n68eq : catRows 16848 (row 13 36 36 P) 68 10311 = block10311n68 := by decide +kernel
def block10244n135 := block10244n67 + (block10311n68 <<< 1128816)
theorem block10244n135eq : catRows 16848 (row 13 36 36 P) 135 10244 = block10244n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 10244 block10244n67 block10311n68 block10244n67eq block10311n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10379n67 := eval% (catRows 16848 (row 13 36 36 P) 67 10379)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10379n67eq : catRows 16848 (row 13 36 36 P) 67 10379 = block10379n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10446n68 := eval% (catRows 16848 (row 13 36 36 P) 68 10446)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10446n68eq : catRows 16848 (row 13 36 36 P) 68 10446 = block10446n68 := by decide +kernel
def block10379n135 := block10379n67 + (block10446n68 <<< 1128816)
theorem block10379n135eq : catRows 16848 (row 13 36 36 P) 135 10379 = block10379n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 10379 block10379n67 block10446n68 block10379n67eq block10446n68eq
def block10244n270 := block10244n135 + (block10379n135 <<< 2274480)
theorem block10244n270eq : catRows 16848 (row 13 36 36 P) 270 10244 = block10244n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 10244 block10244n135 block10379n135 block10244n135eq block10379n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10514n67 := eval% (catRows 16848 (row 13 36 36 P) 67 10514)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10514n67eq : catRows 16848 (row 13 36 36 P) 67 10514 = block10514n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10581n68 := eval% (catRows 16848 (row 13 36 36 P) 68 10581)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10581n68eq : catRows 16848 (row 13 36 36 P) 68 10581 = block10581n68 := by decide +kernel
def block10514n135 := block10514n67 + (block10581n68 <<< 1128816)
theorem block10514n135eq : catRows 16848 (row 13 36 36 P) 135 10514 = block10514n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 10514 block10514n67 block10581n68 block10514n67eq block10581n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10649n67 := eval% (catRows 16848 (row 13 36 36 P) 67 10649)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10649n67eq : catRows 16848 (row 13 36 36 P) 67 10649 = block10649n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10716n68 := eval% (catRows 16848 (row 13 36 36 P) 68 10716)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10716n68eq : catRows 16848 (row 13 36 36 P) 68 10716 = block10716n68 := by decide +kernel
def block10649n135 := block10649n67 + (block10716n68 <<< 1128816)
theorem block10649n135eq : catRows 16848 (row 13 36 36 P) 135 10649 = block10649n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 10649 block10649n67 block10716n68 block10649n67eq block10716n68eq
def block10514n270 := block10514n135 + (block10649n135 <<< 2274480)
theorem block10514n270eq : catRows 16848 (row 13 36 36 P) 270 10514 = block10514n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 10514 block10514n135 block10649n135 block10514n135eq block10649n135eq
def block10244n540 := block10244n270 + (block10514n270 <<< 4548960)
theorem block10244n540eq : catRows 16848 (row 13 36 36 P) 540 10244 = block10244n540 :=
  PivotSteps.join 16848 (row 13 36 36 P) 270 270 10244 block10244n270 block10514n270 block10244n270eq block10514n270eq
def block9705n1079 := block9705n539 + (block10244n540 <<< 9081072)
theorem block9705n1079eq : catRows 16848 (row 13 36 36 P) 1079 9705 = block9705n1079 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 540 9705 block9705n539 block10244n540 block9705n539eq block10244n540eq
def block8627n2157 := block8627n1078 + (block9705n1079 <<< 18162144)
theorem block8627n2157eq : catRows 16848 (row 13 36 36 P) 2157 8627 = block8627n2157 :=
  PivotSteps.join 16848 (row 13 36 36 P) 1078 1079 8627 block8627n1078 block9705n1079 block8627n1078eq block9705n1079eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10784n67 := eval% (catRows 16848 (row 13 36 36 P) 67 10784)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10784n67eq : catRows 16848 (row 13 36 36 P) 67 10784 = block10784n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10851n67 := eval% (catRows 16848 (row 13 36 36 P) 67 10851)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10851n67eq : catRows 16848 (row 13 36 36 P) 67 10851 = block10851n67 := by decide +kernel
def block10784n134 := block10784n67 + (block10851n67 <<< 1128816)
theorem block10784n134eq : catRows 16848 (row 13 36 36 P) 134 10784 = block10784n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 10784 block10784n67 block10851n67 block10784n67eq block10851n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10918n67 := eval% (catRows 16848 (row 13 36 36 P) 67 10918)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10918n67eq : catRows 16848 (row 13 36 36 P) 67 10918 = block10918n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10985n68 := eval% (catRows 16848 (row 13 36 36 P) 68 10985)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10985n68eq : catRows 16848 (row 13 36 36 P) 68 10985 = block10985n68 := by decide +kernel
def block10918n135 := block10918n67 + (block10985n68 <<< 1128816)
theorem block10918n135eq : catRows 16848 (row 13 36 36 P) 135 10918 = block10918n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 10918 block10918n67 block10985n68 block10918n67eq block10985n68eq
def block10784n269 := block10784n134 + (block10918n135 <<< 2257632)
theorem block10784n269eq : catRows 16848 (row 13 36 36 P) 269 10784 = block10784n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 10784 block10784n134 block10918n135 block10784n134eq block10918n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11053n67 := eval% (catRows 16848 (row 13 36 36 P) 67 11053)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11053n67eq : catRows 16848 (row 13 36 36 P) 67 11053 = block11053n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11120n68 := eval% (catRows 16848 (row 13 36 36 P) 68 11120)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11120n68eq : catRows 16848 (row 13 36 36 P) 68 11120 = block11120n68 := by decide +kernel
def block11053n135 := block11053n67 + (block11120n68 <<< 1128816)
theorem block11053n135eq : catRows 16848 (row 13 36 36 P) 135 11053 = block11053n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 11053 block11053n67 block11120n68 block11053n67eq block11120n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11188n67 := eval% (catRows 16848 (row 13 36 36 P) 67 11188)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11188n67eq : catRows 16848 (row 13 36 36 P) 67 11188 = block11188n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11255n68 := eval% (catRows 16848 (row 13 36 36 P) 68 11255)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11255n68eq : catRows 16848 (row 13 36 36 P) 68 11255 = block11255n68 := by decide +kernel
def block11188n135 := block11188n67 + (block11255n68 <<< 1128816)
theorem block11188n135eq : catRows 16848 (row 13 36 36 P) 135 11188 = block11188n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 11188 block11188n67 block11255n68 block11188n67eq block11255n68eq
def block11053n270 := block11053n135 + (block11188n135 <<< 2274480)
theorem block11053n270eq : catRows 16848 (row 13 36 36 P) 270 11053 = block11053n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 11053 block11053n135 block11188n135 block11053n135eq block11188n135eq
def block10784n539 := block10784n269 + (block11053n270 <<< 4532112)
theorem block10784n539eq : catRows 16848 (row 13 36 36 P) 539 10784 = block10784n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 10784 block10784n269 block11053n270 block10784n269eq block11053n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11323n67 := eval% (catRows 16848 (row 13 36 36 P) 67 11323)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11323n67eq : catRows 16848 (row 13 36 36 P) 67 11323 = block11323n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11390n67 := eval% (catRows 16848 (row 13 36 36 P) 67 11390)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11390n67eq : catRows 16848 (row 13 36 36 P) 67 11390 = block11390n67 := by decide +kernel
def block11323n134 := block11323n67 + (block11390n67 <<< 1128816)
theorem block11323n134eq : catRows 16848 (row 13 36 36 P) 134 11323 = block11323n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 11323 block11323n67 block11390n67 block11323n67eq block11390n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11457n67 := eval% (catRows 16848 (row 13 36 36 P) 67 11457)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11457n67eq : catRows 16848 (row 13 36 36 P) 67 11457 = block11457n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11524n68 := eval% (catRows 16848 (row 13 36 36 P) 68 11524)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11524n68eq : catRows 16848 (row 13 36 36 P) 68 11524 = block11524n68 := by decide +kernel
def block11457n135 := block11457n67 + (block11524n68 <<< 1128816)
theorem block11457n135eq : catRows 16848 (row 13 36 36 P) 135 11457 = block11457n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 11457 block11457n67 block11524n68 block11457n67eq block11524n68eq
def block11323n269 := block11323n134 + (block11457n135 <<< 2257632)
theorem block11323n269eq : catRows 16848 (row 13 36 36 P) 269 11323 = block11323n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 11323 block11323n134 block11457n135 block11323n134eq block11457n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11592n67 := eval% (catRows 16848 (row 13 36 36 P) 67 11592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11592n67eq : catRows 16848 (row 13 36 36 P) 67 11592 = block11592n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11659n68 := eval% (catRows 16848 (row 13 36 36 P) 68 11659)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11659n68eq : catRows 16848 (row 13 36 36 P) 68 11659 = block11659n68 := by decide +kernel
def block11592n135 := block11592n67 + (block11659n68 <<< 1128816)
theorem block11592n135eq : catRows 16848 (row 13 36 36 P) 135 11592 = block11592n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 11592 block11592n67 block11659n68 block11592n67eq block11659n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11727n67 := eval% (catRows 16848 (row 13 36 36 P) 67 11727)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11727n67eq : catRows 16848 (row 13 36 36 P) 67 11727 = block11727n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11794n68 := eval% (catRows 16848 (row 13 36 36 P) 68 11794)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11794n68eq : catRows 16848 (row 13 36 36 P) 68 11794 = block11794n68 := by decide +kernel
def block11727n135 := block11727n67 + (block11794n68 <<< 1128816)
theorem block11727n135eq : catRows 16848 (row 13 36 36 P) 135 11727 = block11727n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 11727 block11727n67 block11794n68 block11727n67eq block11794n68eq
def block11592n270 := block11592n135 + (block11727n135 <<< 2274480)
theorem block11592n270eq : catRows 16848 (row 13 36 36 P) 270 11592 = block11592n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 11592 block11592n135 block11727n135 block11592n135eq block11727n135eq
def block11323n539 := block11323n269 + (block11592n270 <<< 4532112)
theorem block11323n539eq : catRows 16848 (row 13 36 36 P) 539 11323 = block11323n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 11323 block11323n269 block11592n270 block11323n269eq block11592n270eq
def block10784n1078 := block10784n539 + (block11323n539 <<< 9081072)
theorem block10784n1078eq : catRows 16848 (row 13 36 36 P) 1078 10784 = block10784n1078 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 539 10784 block10784n539 block11323n539 block10784n539eq block11323n539eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11862n67 := eval% (catRows 16848 (row 13 36 36 P) 67 11862)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11862n67eq : catRows 16848 (row 13 36 36 P) 67 11862 = block11862n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11929n67 := eval% (catRows 16848 (row 13 36 36 P) 67 11929)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11929n67eq : catRows 16848 (row 13 36 36 P) 67 11929 = block11929n67 := by decide +kernel
def block11862n134 := block11862n67 + (block11929n67 <<< 1128816)
theorem block11862n134eq : catRows 16848 (row 13 36 36 P) 134 11862 = block11862n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 11862 block11862n67 block11929n67 block11862n67eq block11929n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11996n67 := eval% (catRows 16848 (row 13 36 36 P) 67 11996)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11996n67eq : catRows 16848 (row 13 36 36 P) 67 11996 = block11996n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12063n68 := eval% (catRows 16848 (row 13 36 36 P) 68 12063)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12063n68eq : catRows 16848 (row 13 36 36 P) 68 12063 = block12063n68 := by decide +kernel
def block11996n135 := block11996n67 + (block12063n68 <<< 1128816)
theorem block11996n135eq : catRows 16848 (row 13 36 36 P) 135 11996 = block11996n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 11996 block11996n67 block12063n68 block11996n67eq block12063n68eq
def block11862n269 := block11862n134 + (block11996n135 <<< 2257632)
theorem block11862n269eq : catRows 16848 (row 13 36 36 P) 269 11862 = block11862n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 11862 block11862n134 block11996n135 block11862n134eq block11996n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12131n67 := eval% (catRows 16848 (row 13 36 36 P) 67 12131)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12131n67eq : catRows 16848 (row 13 36 36 P) 67 12131 = block12131n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12198n68 := eval% (catRows 16848 (row 13 36 36 P) 68 12198)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12198n68eq : catRows 16848 (row 13 36 36 P) 68 12198 = block12198n68 := by decide +kernel
def block12131n135 := block12131n67 + (block12198n68 <<< 1128816)
theorem block12131n135eq : catRows 16848 (row 13 36 36 P) 135 12131 = block12131n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 12131 block12131n67 block12198n68 block12131n67eq block12198n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12266n67 := eval% (catRows 16848 (row 13 36 36 P) 67 12266)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12266n67eq : catRows 16848 (row 13 36 36 P) 67 12266 = block12266n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12333n68 := eval% (catRows 16848 (row 13 36 36 P) 68 12333)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12333n68eq : catRows 16848 (row 13 36 36 P) 68 12333 = block12333n68 := by decide +kernel
def block12266n135 := block12266n67 + (block12333n68 <<< 1128816)
theorem block12266n135eq : catRows 16848 (row 13 36 36 P) 135 12266 = block12266n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 12266 block12266n67 block12333n68 block12266n67eq block12333n68eq
def block12131n270 := block12131n135 + (block12266n135 <<< 2274480)
theorem block12131n270eq : catRows 16848 (row 13 36 36 P) 270 12131 = block12131n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 12131 block12131n135 block12266n135 block12131n135eq block12266n135eq
def block11862n539 := block11862n269 + (block12131n270 <<< 4532112)
theorem block11862n539eq : catRows 16848 (row 13 36 36 P) 539 11862 = block11862n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 11862 block11862n269 block12131n270 block11862n269eq block12131n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12401n67 := eval% (catRows 16848 (row 13 36 36 P) 67 12401)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12401n67eq : catRows 16848 (row 13 36 36 P) 67 12401 = block12401n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12468n68 := eval% (catRows 16848 (row 13 36 36 P) 68 12468)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12468n68eq : catRows 16848 (row 13 36 36 P) 68 12468 = block12468n68 := by decide +kernel
def block12401n135 := block12401n67 + (block12468n68 <<< 1128816)
theorem block12401n135eq : catRows 16848 (row 13 36 36 P) 135 12401 = block12401n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 12401 block12401n67 block12468n68 block12401n67eq block12468n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12536n67 := eval% (catRows 16848 (row 13 36 36 P) 67 12536)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12536n67eq : catRows 16848 (row 13 36 36 P) 67 12536 = block12536n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12603n68 := eval% (catRows 16848 (row 13 36 36 P) 68 12603)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12603n68eq : catRows 16848 (row 13 36 36 P) 68 12603 = block12603n68 := by decide +kernel
def block12536n135 := block12536n67 + (block12603n68 <<< 1128816)
theorem block12536n135eq : catRows 16848 (row 13 36 36 P) 135 12536 = block12536n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 12536 block12536n67 block12603n68 block12536n67eq block12603n68eq
def block12401n270 := block12401n135 + (block12536n135 <<< 2274480)
theorem block12401n270eq : catRows 16848 (row 13 36 36 P) 270 12401 = block12401n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 12401 block12401n135 block12536n135 block12401n135eq block12536n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12671n67 := eval% (catRows 16848 (row 13 36 36 P) 67 12671)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12671n67eq : catRows 16848 (row 13 36 36 P) 67 12671 = block12671n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12738n68 := eval% (catRows 16848 (row 13 36 36 P) 68 12738)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12738n68eq : catRows 16848 (row 13 36 36 P) 68 12738 = block12738n68 := by decide +kernel
def block12671n135 := block12671n67 + (block12738n68 <<< 1128816)
theorem block12671n135eq : catRows 16848 (row 13 36 36 P) 135 12671 = block12671n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 12671 block12671n67 block12738n68 block12671n67eq block12738n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12806n67 := eval% (catRows 16848 (row 13 36 36 P) 67 12806)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12806n67eq : catRows 16848 (row 13 36 36 P) 67 12806 = block12806n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12873n68 := eval% (catRows 16848 (row 13 36 36 P) 68 12873)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12873n68eq : catRows 16848 (row 13 36 36 P) 68 12873 = block12873n68 := by decide +kernel
def block12806n135 := block12806n67 + (block12873n68 <<< 1128816)
theorem block12806n135eq : catRows 16848 (row 13 36 36 P) 135 12806 = block12806n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 12806 block12806n67 block12873n68 block12806n67eq block12873n68eq
def block12671n270 := block12671n135 + (block12806n135 <<< 2274480)
theorem block12671n270eq : catRows 16848 (row 13 36 36 P) 270 12671 = block12671n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 12671 block12671n135 block12806n135 block12671n135eq block12806n135eq
def block12401n540 := block12401n270 + (block12671n270 <<< 4548960)
theorem block12401n540eq : catRows 16848 (row 13 36 36 P) 540 12401 = block12401n540 :=
  PivotSteps.join 16848 (row 13 36 36 P) 270 270 12401 block12401n270 block12671n270 block12401n270eq block12671n270eq
def block11862n1079 := block11862n539 + (block12401n540 <<< 9081072)
theorem block11862n1079eq : catRows 16848 (row 13 36 36 P) 1079 11862 = block11862n1079 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 540 11862 block11862n539 block12401n540 block11862n539eq block12401n540eq
def block10784n2157 := block10784n1078 + (block11862n1079 <<< 18162144)
theorem block10784n2157eq : catRows 16848 (row 13 36 36 P) 2157 10784 = block10784n2157 :=
  PivotSteps.join 16848 (row 13 36 36 P) 1078 1079 10784 block10784n1078 block11862n1079 block10784n1078eq block11862n1079eq
def block8627n4314 := block8627n2157 + (block10784n2157 <<< 36341136)
theorem block8627n4314eq : catRows 16848 (row 13 36 36 P) 4314 8627 = block8627n4314 :=
  PivotSteps.join 16848 (row 13 36 36 P) 2157 2157 8627 block8627n2157 block10784n2157 block8627n2157eq block10784n2157eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12941n67 := eval% (catRows 16848 (row 13 36 36 P) 67 12941)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12941n67eq : catRows 16848 (row 13 36 36 P) 67 12941 = block12941n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13008n67 := eval% (catRows 16848 (row 13 36 36 P) 67 13008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13008n67eq : catRows 16848 (row 13 36 36 P) 67 13008 = block13008n67 := by decide +kernel
def block12941n134 := block12941n67 + (block13008n67 <<< 1128816)
theorem block12941n134eq : catRows 16848 (row 13 36 36 P) 134 12941 = block12941n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 12941 block12941n67 block13008n67 block12941n67eq block13008n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13075n67 := eval% (catRows 16848 (row 13 36 36 P) 67 13075)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13075n67eq : catRows 16848 (row 13 36 36 P) 67 13075 = block13075n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13142n68 := eval% (catRows 16848 (row 13 36 36 P) 68 13142)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13142n68eq : catRows 16848 (row 13 36 36 P) 68 13142 = block13142n68 := by decide +kernel
def block13075n135 := block13075n67 + (block13142n68 <<< 1128816)
theorem block13075n135eq : catRows 16848 (row 13 36 36 P) 135 13075 = block13075n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 13075 block13075n67 block13142n68 block13075n67eq block13142n68eq
def block12941n269 := block12941n134 + (block13075n135 <<< 2257632)
theorem block12941n269eq : catRows 16848 (row 13 36 36 P) 269 12941 = block12941n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 12941 block12941n134 block13075n135 block12941n134eq block13075n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13210n67 := eval% (catRows 16848 (row 13 36 36 P) 67 13210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13210n67eq : catRows 16848 (row 13 36 36 P) 67 13210 = block13210n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13277n68 := eval% (catRows 16848 (row 13 36 36 P) 68 13277)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13277n68eq : catRows 16848 (row 13 36 36 P) 68 13277 = block13277n68 := by decide +kernel
def block13210n135 := block13210n67 + (block13277n68 <<< 1128816)
theorem block13210n135eq : catRows 16848 (row 13 36 36 P) 135 13210 = block13210n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 13210 block13210n67 block13277n68 block13210n67eq block13277n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13345n67 := eval% (catRows 16848 (row 13 36 36 P) 67 13345)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13345n67eq : catRows 16848 (row 13 36 36 P) 67 13345 = block13345n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13412n68 := eval% (catRows 16848 (row 13 36 36 P) 68 13412)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13412n68eq : catRows 16848 (row 13 36 36 P) 68 13412 = block13412n68 := by decide +kernel
def block13345n135 := block13345n67 + (block13412n68 <<< 1128816)
theorem block13345n135eq : catRows 16848 (row 13 36 36 P) 135 13345 = block13345n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 13345 block13345n67 block13412n68 block13345n67eq block13412n68eq
def block13210n270 := block13210n135 + (block13345n135 <<< 2274480)
theorem block13210n270eq : catRows 16848 (row 13 36 36 P) 270 13210 = block13210n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 13210 block13210n135 block13345n135 block13210n135eq block13345n135eq
def block12941n539 := block12941n269 + (block13210n270 <<< 4532112)
theorem block12941n539eq : catRows 16848 (row 13 36 36 P) 539 12941 = block12941n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 12941 block12941n269 block13210n270 block12941n269eq block13210n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13480n67 := eval% (catRows 16848 (row 13 36 36 P) 67 13480)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13480n67eq : catRows 16848 (row 13 36 36 P) 67 13480 = block13480n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13547n67 := eval% (catRows 16848 (row 13 36 36 P) 67 13547)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13547n67eq : catRows 16848 (row 13 36 36 P) 67 13547 = block13547n67 := by decide +kernel
def block13480n134 := block13480n67 + (block13547n67 <<< 1128816)
theorem block13480n134eq : catRows 16848 (row 13 36 36 P) 134 13480 = block13480n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 13480 block13480n67 block13547n67 block13480n67eq block13547n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13614n67 := eval% (catRows 16848 (row 13 36 36 P) 67 13614)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13614n67eq : catRows 16848 (row 13 36 36 P) 67 13614 = block13614n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13681n68 := eval% (catRows 16848 (row 13 36 36 P) 68 13681)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13681n68eq : catRows 16848 (row 13 36 36 P) 68 13681 = block13681n68 := by decide +kernel
def block13614n135 := block13614n67 + (block13681n68 <<< 1128816)
theorem block13614n135eq : catRows 16848 (row 13 36 36 P) 135 13614 = block13614n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 13614 block13614n67 block13681n68 block13614n67eq block13681n68eq
def block13480n269 := block13480n134 + (block13614n135 <<< 2257632)
theorem block13480n269eq : catRows 16848 (row 13 36 36 P) 269 13480 = block13480n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 13480 block13480n134 block13614n135 block13480n134eq block13614n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13749n67 := eval% (catRows 16848 (row 13 36 36 P) 67 13749)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13749n67eq : catRows 16848 (row 13 36 36 P) 67 13749 = block13749n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13816n68 := eval% (catRows 16848 (row 13 36 36 P) 68 13816)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13816n68eq : catRows 16848 (row 13 36 36 P) 68 13816 = block13816n68 := by decide +kernel
def block13749n135 := block13749n67 + (block13816n68 <<< 1128816)
theorem block13749n135eq : catRows 16848 (row 13 36 36 P) 135 13749 = block13749n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 13749 block13749n67 block13816n68 block13749n67eq block13816n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13884n67 := eval% (catRows 16848 (row 13 36 36 P) 67 13884)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13884n67eq : catRows 16848 (row 13 36 36 P) 67 13884 = block13884n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13951n68 := eval% (catRows 16848 (row 13 36 36 P) 68 13951)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13951n68eq : catRows 16848 (row 13 36 36 P) 68 13951 = block13951n68 := by decide +kernel
def block13884n135 := block13884n67 + (block13951n68 <<< 1128816)
theorem block13884n135eq : catRows 16848 (row 13 36 36 P) 135 13884 = block13884n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 13884 block13884n67 block13951n68 block13884n67eq block13951n68eq
def block13749n270 := block13749n135 + (block13884n135 <<< 2274480)
theorem block13749n270eq : catRows 16848 (row 13 36 36 P) 270 13749 = block13749n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 13749 block13749n135 block13884n135 block13749n135eq block13884n135eq
def block13480n539 := block13480n269 + (block13749n270 <<< 4532112)
theorem block13480n539eq : catRows 16848 (row 13 36 36 P) 539 13480 = block13480n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 13480 block13480n269 block13749n270 block13480n269eq block13749n270eq
def block12941n1078 := block12941n539 + (block13480n539 <<< 9081072)
theorem block12941n1078eq : catRows 16848 (row 13 36 36 P) 1078 12941 = block12941n1078 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 539 12941 block12941n539 block13480n539 block12941n539eq block13480n539eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14019n67 := eval% (catRows 16848 (row 13 36 36 P) 67 14019)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14019n67eq : catRows 16848 (row 13 36 36 P) 67 14019 = block14019n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14086n67 := eval% (catRows 16848 (row 13 36 36 P) 67 14086)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14086n67eq : catRows 16848 (row 13 36 36 P) 67 14086 = block14086n67 := by decide +kernel
def block14019n134 := block14019n67 + (block14086n67 <<< 1128816)
theorem block14019n134eq : catRows 16848 (row 13 36 36 P) 134 14019 = block14019n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 14019 block14019n67 block14086n67 block14019n67eq block14086n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14153n67 := eval% (catRows 16848 (row 13 36 36 P) 67 14153)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14153n67eq : catRows 16848 (row 13 36 36 P) 67 14153 = block14153n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14220n68 := eval% (catRows 16848 (row 13 36 36 P) 68 14220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14220n68eq : catRows 16848 (row 13 36 36 P) 68 14220 = block14220n68 := by decide +kernel
def block14153n135 := block14153n67 + (block14220n68 <<< 1128816)
theorem block14153n135eq : catRows 16848 (row 13 36 36 P) 135 14153 = block14153n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 14153 block14153n67 block14220n68 block14153n67eq block14220n68eq
def block14019n269 := block14019n134 + (block14153n135 <<< 2257632)
theorem block14019n269eq : catRows 16848 (row 13 36 36 P) 269 14019 = block14019n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 14019 block14019n134 block14153n135 block14019n134eq block14153n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14288n67 := eval% (catRows 16848 (row 13 36 36 P) 67 14288)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14288n67eq : catRows 16848 (row 13 36 36 P) 67 14288 = block14288n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14355n68 := eval% (catRows 16848 (row 13 36 36 P) 68 14355)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14355n68eq : catRows 16848 (row 13 36 36 P) 68 14355 = block14355n68 := by decide +kernel
def block14288n135 := block14288n67 + (block14355n68 <<< 1128816)
theorem block14288n135eq : catRows 16848 (row 13 36 36 P) 135 14288 = block14288n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 14288 block14288n67 block14355n68 block14288n67eq block14355n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14423n67 := eval% (catRows 16848 (row 13 36 36 P) 67 14423)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14423n67eq : catRows 16848 (row 13 36 36 P) 67 14423 = block14423n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14490n68 := eval% (catRows 16848 (row 13 36 36 P) 68 14490)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14490n68eq : catRows 16848 (row 13 36 36 P) 68 14490 = block14490n68 := by decide +kernel
def block14423n135 := block14423n67 + (block14490n68 <<< 1128816)
theorem block14423n135eq : catRows 16848 (row 13 36 36 P) 135 14423 = block14423n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 14423 block14423n67 block14490n68 block14423n67eq block14490n68eq
def block14288n270 := block14288n135 + (block14423n135 <<< 2274480)
theorem block14288n270eq : catRows 16848 (row 13 36 36 P) 270 14288 = block14288n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 14288 block14288n135 block14423n135 block14288n135eq block14423n135eq
def block14019n539 := block14019n269 + (block14288n270 <<< 4532112)
theorem block14019n539eq : catRows 16848 (row 13 36 36 P) 539 14019 = block14019n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 14019 block14019n269 block14288n270 block14019n269eq block14288n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14558n67 := eval% (catRows 16848 (row 13 36 36 P) 67 14558)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14558n67eq : catRows 16848 (row 13 36 36 P) 67 14558 = block14558n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14625n68 := eval% (catRows 16848 (row 13 36 36 P) 68 14625)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14625n68eq : catRows 16848 (row 13 36 36 P) 68 14625 = block14625n68 := by decide +kernel
def block14558n135 := block14558n67 + (block14625n68 <<< 1128816)
theorem block14558n135eq : catRows 16848 (row 13 36 36 P) 135 14558 = block14558n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 14558 block14558n67 block14625n68 block14558n67eq block14625n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14693n67 := eval% (catRows 16848 (row 13 36 36 P) 67 14693)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14693n67eq : catRows 16848 (row 13 36 36 P) 67 14693 = block14693n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14760n68 := eval% (catRows 16848 (row 13 36 36 P) 68 14760)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14760n68eq : catRows 16848 (row 13 36 36 P) 68 14760 = block14760n68 := by decide +kernel
def block14693n135 := block14693n67 + (block14760n68 <<< 1128816)
theorem block14693n135eq : catRows 16848 (row 13 36 36 P) 135 14693 = block14693n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 14693 block14693n67 block14760n68 block14693n67eq block14760n68eq
def block14558n270 := block14558n135 + (block14693n135 <<< 2274480)
theorem block14558n270eq : catRows 16848 (row 13 36 36 P) 270 14558 = block14558n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 14558 block14558n135 block14693n135 block14558n135eq block14693n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14828n67 := eval% (catRows 16848 (row 13 36 36 P) 67 14828)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14828n67eq : catRows 16848 (row 13 36 36 P) 67 14828 = block14828n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14895n68 := eval% (catRows 16848 (row 13 36 36 P) 68 14895)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14895n68eq : catRows 16848 (row 13 36 36 P) 68 14895 = block14895n68 := by decide +kernel
def block14828n135 := block14828n67 + (block14895n68 <<< 1128816)
theorem block14828n135eq : catRows 16848 (row 13 36 36 P) 135 14828 = block14828n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 14828 block14828n67 block14895n68 block14828n67eq block14895n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14963n67 := eval% (catRows 16848 (row 13 36 36 P) 67 14963)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14963n67eq : catRows 16848 (row 13 36 36 P) 67 14963 = block14963n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15030n68 := eval% (catRows 16848 (row 13 36 36 P) 68 15030)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15030n68eq : catRows 16848 (row 13 36 36 P) 68 15030 = block15030n68 := by decide +kernel
def block14963n135 := block14963n67 + (block15030n68 <<< 1128816)
theorem block14963n135eq : catRows 16848 (row 13 36 36 P) 135 14963 = block14963n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 14963 block14963n67 block15030n68 block14963n67eq block15030n68eq
def block14828n270 := block14828n135 + (block14963n135 <<< 2274480)
theorem block14828n270eq : catRows 16848 (row 13 36 36 P) 270 14828 = block14828n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 14828 block14828n135 block14963n135 block14828n135eq block14963n135eq
def block14558n540 := block14558n270 + (block14828n270 <<< 4548960)
theorem block14558n540eq : catRows 16848 (row 13 36 36 P) 540 14558 = block14558n540 :=
  PivotSteps.join 16848 (row 13 36 36 P) 270 270 14558 block14558n270 block14828n270 block14558n270eq block14828n270eq
def block14019n1079 := block14019n539 + (block14558n540 <<< 9081072)
theorem block14019n1079eq : catRows 16848 (row 13 36 36 P) 1079 14019 = block14019n1079 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 540 14019 block14019n539 block14558n540 block14019n539eq block14558n540eq
def block12941n2157 := block12941n1078 + (block14019n1079 <<< 18162144)
theorem block12941n2157eq : catRows 16848 (row 13 36 36 P) 2157 12941 = block12941n2157 :=
  PivotSteps.join 16848 (row 13 36 36 P) 1078 1079 12941 block12941n1078 block14019n1079 block12941n1078eq block14019n1079eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15098n67 := eval% (catRows 16848 (row 13 36 36 P) 67 15098)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15098n67eq : catRows 16848 (row 13 36 36 P) 67 15098 = block15098n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15165n67 := eval% (catRows 16848 (row 13 36 36 P) 67 15165)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15165n67eq : catRows 16848 (row 13 36 36 P) 67 15165 = block15165n67 := by decide +kernel
def block15098n134 := block15098n67 + (block15165n67 <<< 1128816)
theorem block15098n134eq : catRows 16848 (row 13 36 36 P) 134 15098 = block15098n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 15098 block15098n67 block15165n67 block15098n67eq block15165n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15232n67 := eval% (catRows 16848 (row 13 36 36 P) 67 15232)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15232n67eq : catRows 16848 (row 13 36 36 P) 67 15232 = block15232n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15299n68 := eval% (catRows 16848 (row 13 36 36 P) 68 15299)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15299n68eq : catRows 16848 (row 13 36 36 P) 68 15299 = block15299n68 := by decide +kernel
def block15232n135 := block15232n67 + (block15299n68 <<< 1128816)
theorem block15232n135eq : catRows 16848 (row 13 36 36 P) 135 15232 = block15232n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 15232 block15232n67 block15299n68 block15232n67eq block15299n68eq
def block15098n269 := block15098n134 + (block15232n135 <<< 2257632)
theorem block15098n269eq : catRows 16848 (row 13 36 36 P) 269 15098 = block15098n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 15098 block15098n134 block15232n135 block15098n134eq block15232n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15367n67 := eval% (catRows 16848 (row 13 36 36 P) 67 15367)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15367n67eq : catRows 16848 (row 13 36 36 P) 67 15367 = block15367n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15434n68 := eval% (catRows 16848 (row 13 36 36 P) 68 15434)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15434n68eq : catRows 16848 (row 13 36 36 P) 68 15434 = block15434n68 := by decide +kernel
def block15367n135 := block15367n67 + (block15434n68 <<< 1128816)
theorem block15367n135eq : catRows 16848 (row 13 36 36 P) 135 15367 = block15367n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 15367 block15367n67 block15434n68 block15367n67eq block15434n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15502n67 := eval% (catRows 16848 (row 13 36 36 P) 67 15502)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15502n67eq : catRows 16848 (row 13 36 36 P) 67 15502 = block15502n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15569n68 := eval% (catRows 16848 (row 13 36 36 P) 68 15569)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15569n68eq : catRows 16848 (row 13 36 36 P) 68 15569 = block15569n68 := by decide +kernel
def block15502n135 := block15502n67 + (block15569n68 <<< 1128816)
theorem block15502n135eq : catRows 16848 (row 13 36 36 P) 135 15502 = block15502n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 15502 block15502n67 block15569n68 block15502n67eq block15569n68eq
def block15367n270 := block15367n135 + (block15502n135 <<< 2274480)
theorem block15367n270eq : catRows 16848 (row 13 36 36 P) 270 15367 = block15367n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 15367 block15367n135 block15502n135 block15367n135eq block15502n135eq
def block15098n539 := block15098n269 + (block15367n270 <<< 4532112)
theorem block15098n539eq : catRows 16848 (row 13 36 36 P) 539 15098 = block15098n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 15098 block15098n269 block15367n270 block15098n269eq block15367n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15637n67 := eval% (catRows 16848 (row 13 36 36 P) 67 15637)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15637n67eq : catRows 16848 (row 13 36 36 P) 67 15637 = block15637n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15704n67 := eval% (catRows 16848 (row 13 36 36 P) 67 15704)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15704n67eq : catRows 16848 (row 13 36 36 P) 67 15704 = block15704n67 := by decide +kernel
def block15637n134 := block15637n67 + (block15704n67 <<< 1128816)
theorem block15637n134eq : catRows 16848 (row 13 36 36 P) 134 15637 = block15637n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 15637 block15637n67 block15704n67 block15637n67eq block15704n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15771n67 := eval% (catRows 16848 (row 13 36 36 P) 67 15771)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15771n67eq : catRows 16848 (row 13 36 36 P) 67 15771 = block15771n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15838n68 := eval% (catRows 16848 (row 13 36 36 P) 68 15838)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15838n68eq : catRows 16848 (row 13 36 36 P) 68 15838 = block15838n68 := by decide +kernel
def block15771n135 := block15771n67 + (block15838n68 <<< 1128816)
theorem block15771n135eq : catRows 16848 (row 13 36 36 P) 135 15771 = block15771n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 15771 block15771n67 block15838n68 block15771n67eq block15838n68eq
def block15637n269 := block15637n134 + (block15771n135 <<< 2257632)
theorem block15637n269eq : catRows 16848 (row 13 36 36 P) 269 15637 = block15637n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 15637 block15637n134 block15771n135 block15637n134eq block15771n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15906n67 := eval% (catRows 16848 (row 13 36 36 P) 67 15906)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15906n67eq : catRows 16848 (row 13 36 36 P) 67 15906 = block15906n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15973n68 := eval% (catRows 16848 (row 13 36 36 P) 68 15973)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15973n68eq : catRows 16848 (row 13 36 36 P) 68 15973 = block15973n68 := by decide +kernel
def block15906n135 := block15906n67 + (block15973n68 <<< 1128816)
theorem block15906n135eq : catRows 16848 (row 13 36 36 P) 135 15906 = block15906n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 15906 block15906n67 block15973n68 block15906n67eq block15973n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16041n67 := eval% (catRows 16848 (row 13 36 36 P) 67 16041)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16041n67eq : catRows 16848 (row 13 36 36 P) 67 16041 = block16041n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16108n68 := eval% (catRows 16848 (row 13 36 36 P) 68 16108)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16108n68eq : catRows 16848 (row 13 36 36 P) 68 16108 = block16108n68 := by decide +kernel
def block16041n135 := block16041n67 + (block16108n68 <<< 1128816)
theorem block16041n135eq : catRows 16848 (row 13 36 36 P) 135 16041 = block16041n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 16041 block16041n67 block16108n68 block16041n67eq block16108n68eq
def block15906n270 := block15906n135 + (block16041n135 <<< 2274480)
theorem block15906n270eq : catRows 16848 (row 13 36 36 P) 270 15906 = block15906n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 15906 block15906n135 block16041n135 block15906n135eq block16041n135eq
def block15637n539 := block15637n269 + (block15906n270 <<< 4532112)
theorem block15637n539eq : catRows 16848 (row 13 36 36 P) 539 15637 = block15637n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 15637 block15637n269 block15906n270 block15637n269eq block15906n270eq
def block15098n1078 := block15098n539 + (block15637n539 <<< 9081072)
theorem block15098n1078eq : catRows 16848 (row 13 36 36 P) 1078 15098 = block15098n1078 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 539 15098 block15098n539 block15637n539 block15098n539eq block15637n539eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16176n67 := eval% (catRows 16848 (row 13 36 36 P) 67 16176)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16176n67eq : catRows 16848 (row 13 36 36 P) 67 16176 = block16176n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16243n67 := eval% (catRows 16848 (row 13 36 36 P) 67 16243)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16243n67eq : catRows 16848 (row 13 36 36 P) 67 16243 = block16243n67 := by decide +kernel
def block16176n134 := block16176n67 + (block16243n67 <<< 1128816)
theorem block16176n134eq : catRows 16848 (row 13 36 36 P) 134 16176 = block16176n134 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 67 16176 block16176n67 block16243n67 block16176n67eq block16243n67eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16310n67 := eval% (catRows 16848 (row 13 36 36 P) 67 16310)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16310n67eq : catRows 16848 (row 13 36 36 P) 67 16310 = block16310n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16377n68 := eval% (catRows 16848 (row 13 36 36 P) 68 16377)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16377n68eq : catRows 16848 (row 13 36 36 P) 68 16377 = block16377n68 := by decide +kernel
def block16310n135 := block16310n67 + (block16377n68 <<< 1128816)
theorem block16310n135eq : catRows 16848 (row 13 36 36 P) 135 16310 = block16310n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 16310 block16310n67 block16377n68 block16310n67eq block16377n68eq
def block16176n269 := block16176n134 + (block16310n135 <<< 2257632)
theorem block16176n269eq : catRows 16848 (row 13 36 36 P) 269 16176 = block16176n269 :=
  PivotSteps.join 16848 (row 13 36 36 P) 134 135 16176 block16176n134 block16310n135 block16176n134eq block16310n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16445n67 := eval% (catRows 16848 (row 13 36 36 P) 67 16445)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16445n67eq : catRows 16848 (row 13 36 36 P) 67 16445 = block16445n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16512n68 := eval% (catRows 16848 (row 13 36 36 P) 68 16512)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16512n68eq : catRows 16848 (row 13 36 36 P) 68 16512 = block16512n68 := by decide +kernel
def block16445n135 := block16445n67 + (block16512n68 <<< 1128816)
theorem block16445n135eq : catRows 16848 (row 13 36 36 P) 135 16445 = block16445n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 16445 block16445n67 block16512n68 block16445n67eq block16512n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16580n67 := eval% (catRows 16848 (row 13 36 36 P) 67 16580)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16580n67eq : catRows 16848 (row 13 36 36 P) 67 16580 = block16580n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16647n68 := eval% (catRows 16848 (row 13 36 36 P) 68 16647)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16647n68eq : catRows 16848 (row 13 36 36 P) 68 16647 = block16647n68 := by decide +kernel
def block16580n135 := block16580n67 + (block16647n68 <<< 1128816)
theorem block16580n135eq : catRows 16848 (row 13 36 36 P) 135 16580 = block16580n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 16580 block16580n67 block16647n68 block16580n67eq block16647n68eq
def block16445n270 := block16445n135 + (block16580n135 <<< 2274480)
theorem block16445n270eq : catRows 16848 (row 13 36 36 P) 270 16445 = block16445n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 16445 block16445n135 block16580n135 block16445n135eq block16580n135eq
def block16176n539 := block16176n269 + (block16445n270 <<< 4532112)
theorem block16176n539eq : catRows 16848 (row 13 36 36 P) 539 16176 = block16176n539 :=
  PivotSteps.join 16848 (row 13 36 36 P) 269 270 16176 block16176n269 block16445n270 block16176n269eq block16445n270eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16715n67 := eval% (catRows 16848 (row 13 36 36 P) 67 16715)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16715n67eq : catRows 16848 (row 13 36 36 P) 67 16715 = block16715n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16782n68 := eval% (catRows 16848 (row 13 36 36 P) 68 16782)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16782n68eq : catRows 16848 (row 13 36 36 P) 68 16782 = block16782n68 := by decide +kernel
def block16715n135 := block16715n67 + (block16782n68 <<< 1128816)
theorem block16715n135eq : catRows 16848 (row 13 36 36 P) 135 16715 = block16715n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 16715 block16715n67 block16782n68 block16715n67eq block16782n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16850n67 := eval% (catRows 16848 (row 13 36 36 P) 67 16850)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16850n67eq : catRows 16848 (row 13 36 36 P) 67 16850 = block16850n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16917n68 := eval% (catRows 16848 (row 13 36 36 P) 68 16917)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16917n68eq : catRows 16848 (row 13 36 36 P) 68 16917 = block16917n68 := by decide +kernel
def block16850n135 := block16850n67 + (block16917n68 <<< 1128816)
theorem block16850n135eq : catRows 16848 (row 13 36 36 P) 135 16850 = block16850n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 16850 block16850n67 block16917n68 block16850n67eq block16917n68eq
def block16715n270 := block16715n135 + (block16850n135 <<< 2274480)
theorem block16715n270eq : catRows 16848 (row 13 36 36 P) 270 16715 = block16715n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 16715 block16715n135 block16850n135 block16715n135eq block16850n135eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16985n67 := eval% (catRows 16848 (row 13 36 36 P) 67 16985)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16985n67eq : catRows 16848 (row 13 36 36 P) 67 16985 = block16985n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17052n68 := eval% (catRows 16848 (row 13 36 36 P) 68 17052)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17052n68eq : catRows 16848 (row 13 36 36 P) 68 17052 = block17052n68 := by decide +kernel
def block16985n135 := block16985n67 + (block17052n68 <<< 1128816)
theorem block16985n135eq : catRows 16848 (row 13 36 36 P) 135 16985 = block16985n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 16985 block16985n67 block17052n68 block16985n67eq block17052n68eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17120n67 := eval% (catRows 16848 (row 13 36 36 P) 67 17120)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17120n67eq : catRows 16848 (row 13 36 36 P) 67 17120 = block17120n67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block17187n68 := eval% (catRows 16848 (row 13 36 36 P) 68 17187)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17187n68eq : catRows 16848 (row 13 36 36 P) 68 17187 = block17187n68 := by decide +kernel
def block17120n135 := block17120n67 + (block17187n68 <<< 1128816)
theorem block17120n135eq : catRows 16848 (row 13 36 36 P) 135 17120 = block17120n135 :=
  PivotSteps.join 16848 (row 13 36 36 P) 67 68 17120 block17120n67 block17187n68 block17120n67eq block17187n68eq
def block16985n270 := block16985n135 + (block17120n135 <<< 2274480)
theorem block16985n270eq : catRows 16848 (row 13 36 36 P) 270 16985 = block16985n270 :=
  PivotSteps.join 16848 (row 13 36 36 P) 135 135 16985 block16985n135 block17120n135 block16985n135eq block17120n135eq
def block16715n540 := block16715n270 + (block16985n270 <<< 4548960)
theorem block16715n540eq : catRows 16848 (row 13 36 36 P) 540 16715 = block16715n540 :=
  PivotSteps.join 16848 (row 13 36 36 P) 270 270 16715 block16715n270 block16985n270 block16715n270eq block16985n270eq
def block16176n1079 := block16176n539 + (block16715n540 <<< 9081072)
theorem block16176n1079eq : catRows 16848 (row 13 36 36 P) 1079 16176 = block16176n1079 :=
  PivotSteps.join 16848 (row 13 36 36 P) 539 540 16176 block16176n539 block16715n540 block16176n539eq block16715n540eq
def block15098n2157 := block15098n1078 + (block16176n1079 <<< 18162144)
theorem block15098n2157eq : catRows 16848 (row 13 36 36 P) 2157 15098 = block15098n2157 :=
  PivotSteps.join 16848 (row 13 36 36 P) 1078 1079 15098 block15098n1078 block16176n1079 block15098n1078eq block16176n1079eq
def block12941n4314 := block12941n2157 + (block15098n2157 <<< 36341136)
theorem block12941n4314eq : catRows 16848 (row 13 36 36 P) 4314 12941 = block12941n4314 :=
  PivotSteps.join 16848 (row 13 36 36 P) 2157 2157 12941 block12941n2157 block15098n2157 block12941n2157eq block15098n2157eq
def block8627n8628 := block8627n4314 + (block12941n4314 <<< 72682272)
theorem block8627n8628eq : catRows 16848 (row 13 36 36 P) 8628 8627 = block8627n8628 :=
  PivotSteps.join 16848 (row 13 36 36 P) 4314 4314 8627 block8627n4314 block12941n4314 block8627n4314eq block12941n4314eq
def block0n17255 := block0n8627 + (block8627n8628 <<< 145347696)
theorem block0n17255eq : catRows 16848 (row 13 36 36 P) 17255 0 = block0n17255 :=
  PivotSteps.join 16848 (row 13 36 36 P) 8627 8628 0 block0n8627 block8627n8628 block0n8627eq block8627n8628eq
def initialWord := block0n17255
theorem initialEq : catRows 16848 (row 13 36 36 P) 17255 0 = initialWord := block0n17255eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 16848 mask 29 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 16848 mask 29 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 16848 mask 29 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 16848 mask 29 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 16848 mask 29 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 16848 mask 29 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 16848 mask 29 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 16848 mask 29 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 16848 mask 29 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 16848 mask 29 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 16848 mask 29 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 16848 mask 29 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 16848 mask 29 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 16848 mask 29 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 16848 mask 29 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 16848 mask 29 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 16848 mask 29 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 16848 mask 29 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 16848 mask 29 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 16848 mask 29 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 16848 mask 29 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 16848 mask 29 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 16848 mask 29 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 16848 mask 29 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 16848 mask 29 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 16848 mask 29 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 16848 mask 29 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 16848 mask 29 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 16848 mask 30 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 16848 mask 30 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 16848 mask 30 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 16848 mask 30 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 16848 mask 30 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 16848 mask 30 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 16848 mask 30 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 16848 mask 30 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 16848 mask 30 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 16848 mask 30 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 16848 mask 30 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 16848 mask 30 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 16848 mask 30 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 16848 mask 30 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 16848 mask 30 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 16848 mask 30 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 16848 mask 30 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 16848 mask 30 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 16848 mask 30 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 16848 mask 30 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 16848 mask 30 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 16848 mask 30 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 16848 mask 30 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 16848 mask 30 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 16848 mask 30 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 16848 mask 30 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 16848 mask 30 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 16848 mask 30 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 16848 mask 30 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 16848 mask 30 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 16848 mask 30 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 16848 mask 30 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 16848 mask 30 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 16848 mask 30 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 16848 mask 30 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 16848 mask 30 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 16848 mask 30 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 16848 mask 30 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 16848 mask 31 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 16848 mask 31 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 16848 mask 31 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 16848 mask 31 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 16848 mask 31 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 16848 mask 31 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 16848 mask 31 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 16848 mask 31 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 16848 mask 31 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 16848 mask 31 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 16848 mask 31 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 16848 mask 31 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 16848 mask 31 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 16848 mask 31 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 16848 mask 31 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 16848 mask 31 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 16848 mask 31 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 16848 mask 31 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 16848 mask 31 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 16848 mask 31 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 16848 mask 31 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 16848 mask 31 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 16848 mask 31 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 16848 mask 31 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 16848 mask 31 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 16848 mask 31 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 16848 mask 31 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 16848 mask 31 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 16848 mask 31 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 16848 mask 31 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 16848 mask 31 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 16848 mask 31 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 16848 mask 32 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 16848 mask 32 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 16848 mask 32 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 16848 mask 32 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 16848 mask 32 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 16848 mask 32 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 16848 mask 32 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 16848 mask 32 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 16848 mask 32 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 16848 mask 32 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 16848 mask 32 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 16848 mask 32 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 16848 mask 32 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 16848 mask 32 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 16848 mask 32 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 16848 mask 32 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 16848 mask 32 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 16848 mask 32 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 16848 mask 32 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 16848 mask 32 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 16848 mask 32 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 16848 mask 32 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 16848 mask 32 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 16848 mask 32 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 16848 mask 32 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 16848 mask 32 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 16848 mask 32 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 16848 mask 32 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 16848 mask 32 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 16848 mask 32 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 16848 mask 33 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 16848 mask 33 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 16848 mask 33 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 16848 mask 33 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 16848 mask 33 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 16848 mask 33 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 16848 mask 33 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 16848 mask 33 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 16848 mask 33 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 16848 mask 33 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 16848 mask 33 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 16848 mask 33 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 16848 mask 33 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 16848 mask 33 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 16848 mask 33 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 16848 mask 33 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 16848 mask 33 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 16848 mask 33 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 16848 mask 33 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 16848 mask 33 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 16848 mask 33 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 16848 mask 33 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 16848 mask 33 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 16848 mask 33 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 16848 mask 33 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 16848 mask 33 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 16848 mask 33 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 16848 mask 33 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 16848 mask 34 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 16848 mask 34 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 16848 mask 34 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 16848 mask 34 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 16848 mask 34 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 16848 mask 34 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 16848 mask 34 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 16848 mask 34 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 16848 mask 34 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 16848 mask 34 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 16848 mask 34 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 16848 mask 34 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 16848 mask 34 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 16848 mask 34 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 16848 mask 34 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 16848 mask 34 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 16848 mask 34 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 16848 mask 34 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 16848 mask 34 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 16848 mask 34 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 16848 mask 34 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 16848 mask 34 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 16848 mask 34 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 16848 mask 34 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 16848 mask 35 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 16848 mask 35 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 16848 mask 35 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 16848 mask 35 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 16848 mask 35 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 16848 mask 35 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 16848 mask 35 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 16848 mask 35 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 16848 mask 35 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 16848 mask 35 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 16848 mask 35 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 16848 mask 35 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 16848 mask 35 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 16848 mask 35 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 16848 mask 35 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 16848 mask 35 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 16848 mask 35 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 16848 mask 35 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 16848 mask 35 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 16848 mask 35 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 16848 mask 35 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 16848 mask 35 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 16848 mask 35 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 16848 mask 35 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 16848 mask 36 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 16848 mask 36 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 16848 mask 36 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 16848 mask 36 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 16848 mask 36 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 16848 mask 36 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 16848 mask 36 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 16848 mask 36 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 16848 mask 36 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 16848 mask 36 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 16848 mask 36 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 16848 mask 36 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 16848 mask 36 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 16848 mask 36 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 16848 mask 36 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 16848 mask 36 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 16848 mask 36 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 16848 mask 36 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 16848 mask 36 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 16848 mask 36 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 16848 mask 37 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 16848 mask 37 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 16848 mask 37 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 16848 mask 37 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 16848 mask 37 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 16848 mask 37 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 16848 mask 37 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 16848 mask 37 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 16848 mask 37 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 16848 mask 37 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 16848 mask 37 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 16848 mask 37 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 16848 mask 37 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 16848 mask 37 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 16848 mask 37 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 16848 mask 37 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 16848 mask 37 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 16848 mask 37 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 16848 mask 37 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 16848 mask 37 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 16848 mask 38 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 16848 mask 38 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 16848 mask 38 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 16848 mask 38 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 16848 mask 38 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 16848 mask 38 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 16848 mask 38 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 16848 mask 38 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 16848 mask 38 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 16848 mask 38 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 16848 mask 38 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 16848 mask 38 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 16848 mask 38 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 16848 mask 38 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 16848 mask 38 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 16848 mask 38 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 16848 mask 38 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 16848 mask 38 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 16848 mask 39 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 16848 mask 39 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 16848 mask 39 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 16848 mask 39 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 16848 mask 39 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 16848 mask 39 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 16848 mask 39 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 16848 mask 39 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 16848 mask 39 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 16848 mask 39 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 16848 mask 39 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 16848 mask 39 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 16848 mask 39 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 16848 mask 39 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 16848 mask 39 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 16848 mask 39 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 16848 mask 40 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 16848 mask 40 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 16848 mask 40 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 16848 mask 40 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 16848 mask 40 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 16848 mask 40 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 16848 mask 40 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 16848 mask 40 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 16848 mask 40 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 16848 mask 40 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 16848 mask 40 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 16848 mask 40 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 16848 mask 40 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 16848 mask 40 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 16848 mask 40 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 16848 mask 40 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 16848 mask 41 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 16848 mask 41 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 16848 mask 41 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 16848 mask 41 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 16848 mask 41 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 16848 mask 41 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 16848 mask 41 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 16848 mask 41 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 16848 mask 41 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 16848 mask 41 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 16848 mask 41 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 16848 mask 41 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 16848 mask 41 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 16848 mask 41 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 16848 mask 42 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 16848 mask 42 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 16848 mask 42 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 16848 mask 42 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 16848 mask 42 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 16848 mask 42 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 16848 mask 42 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 16848 mask 42 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 16848 mask 42 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 16848 mask 42 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 16848 mask 42 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 16848 mask 42 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 16848 mask 42 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 16848 mask 42 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 16848 mask 43 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 16848 mask 43 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 16848 mask 43 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 16848 mask 43 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 16848 mask 43 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 16848 mask 43 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 16848 mask 43 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 16848 mask 43 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 16848 mask 43 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 16848 mask 43 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 16848 mask 43 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 16848 mask 43 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 16848 mask 44 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 16848 mask 44 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 16848 mask 44 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 16848 mask 44 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 16848 mask 44 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 16848 mask 44 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 16848 mask 44 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 16848 mask 44 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 16848 mask 44 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 16848 mask 44 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 16848 mask 44 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 16848 mask 44 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 16848 mask 45 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 16848 mask 45 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 16848 mask 45 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 16848 mask 45 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 16848 mask 45 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 16848 mask 45 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 16848 mask 45 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 16848 mask 45 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 16848 mask 45 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 16848 mask 45 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 16848 mask 46 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 16848 mask 46 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 16848 mask 46 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 16848 mask 46 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 16848 mask 46 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 16848 mask 46 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 16848 mask 46 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 16848 mask 46 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 16848 mask 46 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 16848 mask 46 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 16848 mask 47 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 16848 mask 47 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 16848 mask 47 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 16848 mask 47 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 16848 mask 47 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 16848 mask 47 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 16848 mask 47 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 16848 mask 47 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 16848 mask 47 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 16848 mask 47 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 16848 mask 48 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 16848 mask 48 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 16848 mask 48 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 16848 mask 48 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 16848 mask 48 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 16848 mask 48 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 16848 mask 48 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 16848 mask 48 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 16848 mask 48 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 16848 mask 48 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 16848 mask 49 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 16848 mask 49 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 16848 mask 49 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 16848 mask 49 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 16848 mask 49 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 16848 mask 49 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 16848 mask 49 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 16848 mask 49 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 16848 mask 50 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 16848 mask 50 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 16848 mask 50 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 16848 mask 50 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 16848 mask 50 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 16848 mask 50 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 16848 mask 50 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 16848 mask 50 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 16848 mask 51 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 16848 mask 51 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 16848 mask 51 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 16848 mask 51 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 16848 mask 51 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 16848 mask 51 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 16848 mask 51 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 16848 mask 51 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 16848 mask 52 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 16848 mask 52 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 16848 mask 52 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 16848 mask 52 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 16848 mask 52 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 16848 mask 52 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 16848 mask 53 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 16848 mask 53 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 16848 mask 53 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 16848 mask 53 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 16848 mask 53 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 16848 mask 53 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 16848 mask 54 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 16848 mask 54 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 16848 mask 54 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 16848 mask 54 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 16848 mask 54 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 16848 mask 54 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 16848 mask 54 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 16848 mask 54 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 16848 mask 55 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 16848 mask 55 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 16848 mask 55 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 16848 mask 55 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 16848 mask 55 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 16848 mask 55 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 16848 mask 56 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 16848 mask 56 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 16848 mask 56 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 16848 mask 56 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 16848 mask 57 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 16848 mask 57 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 16848 mask 57 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 16848 mask 57 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 16848 mask 57 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 16848 mask 57 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 16848 mask 58 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 16848 mask 58 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 16848 mask 58 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 16848 mask 58 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 16848 mask 58 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 16848 mask 58 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 16848 mask 59 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 16848 mask 59 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 16848 mask 59 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 16848 mask 59 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 16848 mask 60 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 16848 mask 60 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 16848 mask 60 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 16848 mask 60 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 16848 mask 61 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 16848 mask 61 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 16848 mask 61 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 16848 mask 61 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 16848 mask 61 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 16848 mask 61 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 16848 mask 62 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 16848 mask 62 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 16848 mask 62 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 16848 mask 62 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 16848 mask 63 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 16848 mask 63 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 16848 mask 63 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 16848 mask 63 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 16848 mask 64 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 16848 mask 64 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 16848 mask 64 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 16848 mask 64 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 16848 mask 65 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 16848 mask 65 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 16848 mask 66 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 16848 mask 66 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 16848 mask 66 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 16848 mask 66 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 16848 mask 67 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 16848 mask 67 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 16848 mask 67 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 16848 mask 67 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 16848 mask 68 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 16848 mask 68 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 16848 mask 69 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 16848 mask 69 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 16848 mask 69 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 16848 mask 69 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 16848 mask 70 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 16848 mask 70 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 16848 mask 71 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 16848 mask 71 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 16848 mask 71 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 16848 mask 71 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 16848 mask 72 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 16848 mask 72 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 16848 mask 73 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 16848 mask 73 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 16848 mask 74 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 16848 mask 74 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 16848 mask 74 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 16848 mask 74 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 16848 mask 75 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 16848 mask 75 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 16848 mask 76 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 16848 mask 76 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 16848 mask 77 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 16848 mask 77 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 16848 mask 78 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 16848 mask 78 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 16848 mask 79 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 16848 mask 79 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 16848 mask 80 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 16848 mask 80 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 16848 mask 81 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 16848 mask 81 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 16848 mask 82 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 16848 mask 82 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 16848 mask 83 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 16848 mask 83 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 16848 mask 84 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 16848 mask 84 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 16848 mask 85 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 16848 mask 85 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 16848 mask 87 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 16848 mask 87 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 16848 mask 88 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 16848 mask 88 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 16848 mask 89 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 16848 mask 89 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 16848 mask 91 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 16848 mask 91 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 16848 mask 92 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 16848 mask 92 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 16848 mask 94 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 16848 mask 94 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 16848 mask 96 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 16848 mask 96 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 16848 mask 97 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 16848 mask 97 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 16848 mask 99 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 16848 mask 99 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 16848 mask 101 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 16848 mask 101 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 16848 mask 103 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 16848 mask 103 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 16848 mask 106 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 16848 mask 106 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 16848 mask 108 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 16848 mask 108 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 16848 mask 111 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 16848 mask 111 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 16848 mask 113 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 16848 mask 113 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 16848 mask 116 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 16848 mask 116 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 16848 mask 120 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 16848 mask 120 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 16848 mask 123 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 16848 mask 123 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 16848 mask 127 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 16848 mask 127 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 16848 mask 131 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 16848 mask 131 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 16848 mask 136 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 16848 mask 136 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 16848 mask 141 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 16848 mask 141 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 16848 mask 147 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 16848 mask 147 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 16848 mask 153 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 16848 mask 153 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 16848 mask 161 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 16848 mask 161 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 16848 mask 170 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 16848 mask 170 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 16848 mask 180 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 16848 mask 180 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 16848 mask 192 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 16848 mask 192 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 16848 mask 208 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 16848 mask 208 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 16848 mask 227 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 16848 mask 227 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 16848 mask 253 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 16848 mask 253 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 16848 mask 290 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 16848 mask 290 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 16848 mask 348 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 16848 mask 348 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 16848 mask 458 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 16848 mask 458 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 16848 mask 644 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 16848 mask 644 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 16848 mask 1 z300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 36 36 203 P 17254 ops=true :=
  PivotSteps.verify_of_pass 13 36 36 203 P 17254 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 16848 mask 29 17225 z0 z1 step0 (PivotSteps.append 16848 mask 29 17196 z1 z2 step1 (PivotSteps.append 16848 mask 29 17167 z2 z3 step2 (PivotSteps.append 16848 mask 29 17138 z3 z4 step3 (PivotSteps.append 16848 mask 29 17109 z4 z5 step4 (PivotSteps.append 16848 mask 29 17080 z5 z6 step5 (PivotSteps.append 16848 mask 29 17051 z6 z7 step6 (PivotSteps.append 16848 mask 29 17022 z7 z8 step7 (PivotSteps.append 16848 mask 29 16993 z8 z9 step8 (PivotSteps.append 16848 mask 29 16964 z9 z10 step9 (PivotSteps.append 16848 mask 29 16935 z10 z11 step10 (PivotSteps.append 16848 mask 29 16906 z11 z12 step11 (PivotSteps.append 16848 mask 29 16877 z12 z13 step12 (PivotSteps.append 16848 mask 29 16848 z13 z14 step13 (PivotSteps.append 16848 mask 30 16818 z14 z15 step14 (PivotSteps.append 16848 mask 30 16788 z15 z16 step15 (PivotSteps.append 16848 mask 30 16758 z16 z17 step16 (PivotSteps.append 16848 mask 30 16728 z17 z18 step17 (PivotSteps.append 16848 mask 30 16698 z18 z19 step18 (PivotSteps.append 16848 mask 30 16668 z19 z20 step19 (PivotSteps.append 16848 mask 30 16638 z20 z21 step20 (PivotSteps.append 16848 mask 30 16608 z21 z22 step21 (PivotSteps.append 16848 mask 30 16578 z22 z23 step22 (PivotSteps.append 16848 mask 30 16548 z23 z24 step23 (PivotSteps.append 16848 mask 30 16518 z24 z25 step24 (PivotSteps.append 16848 mask 30 16488 z25 z26 step25 (PivotSteps.append 16848 mask 30 16458 z26 z27 step26 (PivotSteps.append 16848 mask 30 16428 z27 z28 step27 (PivotSteps.append 16848 mask 30 16398 z28 z29 step28 (PivotSteps.append 16848 mask 30 16368 z29 z30 step29 (PivotSteps.append 16848 mask 30 16338 z30 z31 step30 (PivotSteps.append 16848 mask 30 16308 z31 z32 step31 (PivotSteps.append 16848 mask 30 16278 z32 z33 step32 (PivotSteps.append 16848 mask 31 16247 z33 z34 step33 (PivotSteps.append 16848 mask 31 16216 z34 z35 step34 (PivotSteps.append 16848 mask 31 16185 z35 z36 step35 (PivotSteps.append 16848 mask 31 16154 z36 z37 step36 (PivotSteps.append 16848 mask 31 16123 z37 z38 step37 (PivotSteps.append 16848 mask 31 16092 z38 z39 step38 (PivotSteps.append 16848 mask 31 16061 z39 z40 step39 (PivotSteps.append 16848 mask 31 16030 z40 z41 step40 (PivotSteps.append 16848 mask 31 15999 z41 z42 step41 (PivotSteps.append 16848 mask 31 15968 z42 z43 step42 (PivotSteps.append 16848 mask 31 15937 z43 z44 step43 (PivotSteps.append 16848 mask 31 15906 z44 z45 step44 (PivotSteps.append 16848 mask 31 15875 z45 z46 step45 (PivotSteps.append 16848 mask 31 15844 z46 z47 step46 (PivotSteps.append 16848 mask 31 15813 z47 z48 step47 (PivotSteps.append 16848 mask 31 15782 z48 z49 step48 (PivotSteps.append 16848 mask 32 15750 z49 z50 step49 (PivotSteps.append 16848 mask 32 15718 z50 z51 step50 (PivotSteps.append 16848 mask 32 15686 z51 z52 step51 (PivotSteps.append 16848 mask 32 15654 z52 z53 step52 (PivotSteps.append 16848 mask 32 15622 z53 z54 step53 (PivotSteps.append 16848 mask 32 15590 z54 z55 step54 (PivotSteps.append 16848 mask 32 15558 z55 z56 step55 (PivotSteps.append 16848 mask 32 15526 z56 z57 step56 (PivotSteps.append 16848 mask 32 15494 z57 z58 step57 (PivotSteps.append 16848 mask 32 15462 z58 z59 step58 (PivotSteps.append 16848 mask 32 15430 z59 z60 step59 (PivotSteps.append 16848 mask 32 15398 z60 z61 step60 (PivotSteps.append 16848 mask 32 15366 z61 z62 step61 (PivotSteps.append 16848 mask 32 15334 z62 z63 step62 (PivotSteps.append 16848 mask 32 15302 z63 z64 step63 (PivotSteps.append 16848 mask 33 15269 z64 z65 step64 (PivotSteps.append 16848 mask 33 15236 z65 z66 step65 (PivotSteps.append 16848 mask 33 15203 z66 z67 step66 (PivotSteps.append 16848 mask 33 15170 z67 z68 step67 (PivotSteps.append 16848 mask 33 15137 z68 z69 step68 (PivotSteps.append 16848 mask 33 15104 z69 z70 step69 (PivotSteps.append 16848 mask 33 15071 z70 z71 step70 (PivotSteps.append 16848 mask 33 15038 z71 z72 step71 (PivotSteps.append 16848 mask 33 15005 z72 z73 step72 (PivotSteps.append 16848 mask 33 14972 z73 z74 step73 (PivotSteps.append 16848 mask 33 14939 z74 z75 step74 (PivotSteps.append 16848 mask 33 14906 z75 z76 step75 (PivotSteps.append 16848 mask 33 14873 z76 z77 step76 (PivotSteps.append 16848 mask 33 14840 z77 z78 step77 (PivotSteps.append 16848 mask 34 14806 z78 z79 step78 (PivotSteps.append 16848 mask 34 14772 z79 z80 step79 (PivotSteps.append 16848 mask 34 14738 z80 z81 step80 (PivotSteps.append 16848 mask 34 14704 z81 z82 step81 (PivotSteps.append 16848 mask 34 14670 z82 z83 step82 (PivotSteps.append 16848 mask 34 14636 z83 z84 step83 (PivotSteps.append 16848 mask 34 14602 z84 z85 step84 (PivotSteps.append 16848 mask 34 14568 z85 z86 step85 (PivotSteps.append 16848 mask 34 14534 z86 z87 step86 (PivotSteps.append 16848 mask 34 14500 z87 z88 step87 (PivotSteps.append 16848 mask 34 14466 z88 z89 step88 (PivotSteps.append 16848 mask 34 14432 z89 z90 step89 (PivotSteps.append 16848 mask 35 14397 z90 z91 step90 (PivotSteps.append 16848 mask 35 14362 z91 z92 step91 (PivotSteps.append 16848 mask 35 14327 z92 z93 step92 (PivotSteps.append 16848 mask 35 14292 z93 z94 step93 (PivotSteps.append 16848 mask 35 14257 z94 z95 step94 (PivotSteps.append 16848 mask 35 14222 z95 z96 step95 (PivotSteps.append 16848 mask 35 14187 z96 z97 step96 (PivotSteps.append 16848 mask 35 14152 z97 z98 step97 (PivotSteps.append 16848 mask 35 14117 z98 z99 step98 (PivotSteps.append 16848 mask 35 14082 z99 z100 step99 (PivotSteps.append 16848 mask 35 14047 z100 z101 step100 (PivotSteps.append 16848 mask 35 14012 z101 z102 step101 (PivotSteps.append 16848 mask 36 13976 z102 z103 step102 (PivotSteps.append 16848 mask 36 13940 z103 z104 step103 (PivotSteps.append 16848 mask 36 13904 z104 z105 step104 (PivotSteps.append 16848 mask 36 13868 z105 z106 step105 (PivotSteps.append 16848 mask 36 13832 z106 z107 step106 (PivotSteps.append 16848 mask 36 13796 z107 z108 step107 (PivotSteps.append 16848 mask 36 13760 z108 z109 step108 (PivotSteps.append 16848 mask 36 13724 z109 z110 step109 (PivotSteps.append 16848 mask 36 13688 z110 z111 step110 (PivotSteps.append 16848 mask 36 13652 z111 z112 step111 (PivotSteps.append 16848 mask 37 13615 z112 z113 step112 (PivotSteps.append 16848 mask 37 13578 z113 z114 step113 (PivotSteps.append 16848 mask 37 13541 z114 z115 step114 (PivotSteps.append 16848 mask 37 13504 z115 z116 step115 (PivotSteps.append 16848 mask 37 13467 z116 z117 step116 (PivotSteps.append 16848 mask 37 13430 z117 z118 step117 (PivotSteps.append 16848 mask 37 13393 z118 z119 step118 (PivotSteps.append 16848 mask 37 13356 z119 z120 step119 (PivotSteps.append 16848 mask 37 13319 z120 z121 step120 (PivotSteps.append 16848 mask 37 13282 z121 z122 step121 (PivotSteps.append 16848 mask 38 13244 z122 z123 step122 (PivotSteps.append 16848 mask 38 13206 z123 z124 step123 (PivotSteps.append 16848 mask 38 13168 z124 z125 step124 (PivotSteps.append 16848 mask 38 13130 z125 z126 step125 (PivotSteps.append 16848 mask 38 13092 z126 z127 step126 (PivotSteps.append 16848 mask 38 13054 z127 z128 step127 (PivotSteps.append 16848 mask 38 13016 z128 z129 step128 (PivotSteps.append 16848 mask 38 12978 z129 z130 step129 (PivotSteps.append 16848 mask 38 12940 z130 z131 step130 (PivotSteps.append 16848 mask 39 12901 z131 z132 step131 (PivotSteps.append 16848 mask 39 12862 z132 z133 step132 (PivotSteps.append 16848 mask 39 12823 z133 z134 step133 (PivotSteps.append 16848 mask 39 12784 z134 z135 step134 (PivotSteps.append 16848 mask 39 12745 z135 z136 step135 (PivotSteps.append 16848 mask 39 12706 z136 z137 step136 (PivotSteps.append 16848 mask 39 12667 z137 z138 step137 (PivotSteps.append 16848 mask 39 12628 z138 z139 step138 (PivotSteps.append 16848 mask 40 12588 z139 z140 step139 (PivotSteps.append 16848 mask 40 12548 z140 z141 step140 (PivotSteps.append 16848 mask 40 12508 z141 z142 step141 (PivotSteps.append 16848 mask 40 12468 z142 z143 step142 (PivotSteps.append 16848 mask 40 12428 z143 z144 step143 (PivotSteps.append 16848 mask 40 12388 z144 z145 step144 (PivotSteps.append 16848 mask 40 12348 z145 z146 step145 (PivotSteps.append 16848 mask 40 12308 z146 z147 step146 (PivotSteps.append 16848 mask 41 12267 z147 z148 step147 (PivotSteps.append 16848 mask 41 12226 z148 z149 step148 (PivotSteps.append 16848 mask 41 12185 z149 z150 step149 (PivotSteps.append 16848 mask 41 12144 z150 z151 step150 (PivotSteps.append 16848 mask 41 12103 z151 z152 step151 (PivotSteps.append 16848 mask 41 12062 z152 z153 step152 (PivotSteps.append 16848 mask 41 12021 z153 z154 step153 (PivotSteps.append 16848 mask 42 11979 z154 z155 step154 (PivotSteps.append 16848 mask 42 11937 z155 z156 step155 (PivotSteps.append 16848 mask 42 11895 z156 z157 step156 (PivotSteps.append 16848 mask 42 11853 z157 z158 step157 (PivotSteps.append 16848 mask 42 11811 z158 z159 step158 (PivotSteps.append 16848 mask 42 11769 z159 z160 step159 (PivotSteps.append 16848 mask 42 11727 z160 z161 step160 (PivotSteps.append 16848 mask 43 11684 z161 z162 step161 (PivotSteps.append 16848 mask 43 11641 z162 z163 step162 (PivotSteps.append 16848 mask 43 11598 z163 z164 step163 (PivotSteps.append 16848 mask 43 11555 z164 z165 step164 (PivotSteps.append 16848 mask 43 11512 z165 z166 step165 (PivotSteps.append 16848 mask 43 11469 z166 z167 step166 (PivotSteps.append 16848 mask 44 11425 z167 z168 step167 (PivotSteps.append 16848 mask 44 11381 z168 z169 step168 (PivotSteps.append 16848 mask 44 11337 z169 z170 step169 (PivotSteps.append 16848 mask 44 11293 z170 z171 step170 (PivotSteps.append 16848 mask 44 11249 z171 z172 step171 (PivotSteps.append 16848 mask 44 11205 z172 z173 step172 (PivotSteps.append 16848 mask 45 11160 z173 z174 step173 (PivotSteps.append 16848 mask 45 11115 z174 z175 step174 (PivotSteps.append 16848 mask 45 11070 z175 z176 step175 (PivotSteps.append 16848 mask 45 11025 z176 z177 step176 (PivotSteps.append 16848 mask 45 10980 z177 z178 step177 (PivotSteps.append 16848 mask 46 10934 z178 z179 step178 (PivotSteps.append 16848 mask 46 10888 z179 z180 step179 (PivotSteps.append 16848 mask 46 10842 z180 z181 step180 (PivotSteps.append 16848 mask 46 10796 z181 z182 step181 (PivotSteps.append 16848 mask 46 10750 z182 z183 step182 (PivotSteps.append 16848 mask 47 10703 z183 z184 step183 (PivotSteps.append 16848 mask 47 10656 z184 z185 step184 (PivotSteps.append 16848 mask 47 10609 z185 z186 step185 (PivotSteps.append 16848 mask 47 10562 z186 z187 step186 (PivotSteps.append 16848 mask 47 10515 z187 z188 step187 (PivotSteps.append 16848 mask 48 10467 z188 z189 step188 (PivotSteps.append 16848 mask 48 10419 z189 z190 step189 (PivotSteps.append 16848 mask 48 10371 z190 z191 step190 (PivotSteps.append 16848 mask 48 10323 z191 z192 step191 (PivotSteps.append 16848 mask 48 10275 z192 z193 step192 (PivotSteps.append 16848 mask 49 10226 z193 z194 step193 (PivotSteps.append 16848 mask 49 10177 z194 z195 step194 (PivotSteps.append 16848 mask 49 10128 z195 z196 step195 (PivotSteps.append 16848 mask 49 10079 z196 z197 step196 (PivotSteps.append 16848 mask 50 10029 z197 z198 step197 (PivotSteps.append 16848 mask 50 9979 z198 z199 step198 (PivotSteps.append 16848 mask 50 9929 z199 z200 step199 (PivotSteps.append 16848 mask 50 9879 z200 z201 step200 (PivotSteps.append 16848 mask 51 9828 z201 z202 step201 (PivotSteps.append 16848 mask 51 9777 z202 z203 step202 (PivotSteps.append 16848 mask 51 9726 z203 z204 step203 (PivotSteps.append 16848 mask 51 9675 z204 z205 step204 (PivotSteps.append 16848 mask 52 9623 z205 z206 step205 (PivotSteps.append 16848 mask 52 9571 z206 z207 step206 (PivotSteps.append 16848 mask 52 9519 z207 z208 step207 (PivotSteps.append 16848 mask 53 9466 z208 z209 step208 (PivotSteps.append 16848 mask 53 9413 z209 z210 step209 (PivotSteps.append 16848 mask 53 9360 z210 z211 step210 (PivotSteps.append 16848 mask 54 9306 z211 z212 step211 (PivotSteps.append 16848 mask 54 9252 z212 z213 step212 (PivotSteps.append 16848 mask 54 9198 z213 z214 step213 (PivotSteps.append 16848 mask 54 9144 z214 z215 step214 (PivotSteps.append 16848 mask 55 9089 z215 z216 step215 (PivotSteps.append 16848 mask 55 9034 z216 z217 step216 (PivotSteps.append 16848 mask 55 8979 z217 z218 step217 (PivotSteps.append 16848 mask 56 8923 z218 z219 step218 (PivotSteps.append 16848 mask 56 8867 z219 z220 step219 (PivotSteps.append 16848 mask 57 8810 z220 z221 step220 (PivotSteps.append 16848 mask 57 8753 z221 z222 step221 (PivotSteps.append 16848 mask 57 8696 z222 z223 step222 (PivotSteps.append 16848 mask 58 8638 z223 z224 step223 (PivotSteps.append 16848 mask 58 8580 z224 z225 step224 (PivotSteps.append 16848 mask 58 8522 z225 z226 step225 (PivotSteps.append 16848 mask 59 8463 z226 z227 step226 (PivotSteps.append 16848 mask 59 8404 z227 z228 step227 (PivotSteps.append 16848 mask 60 8344 z228 z229 step228 (PivotSteps.append 16848 mask 60 8284 z229 z230 step229 (PivotSteps.append 16848 mask 61 8223 z230 z231 step230 (PivotSteps.append 16848 mask 61 8162 z231 z232 step231 (PivotSteps.append 16848 mask 61 8101 z232 z233 step232 (PivotSteps.append 16848 mask 62 8039 z233 z234 step233 (PivotSteps.append 16848 mask 62 7977 z234 z235 step234 (PivotSteps.append 16848 mask 63 7914 z235 z236 step235 (PivotSteps.append 16848 mask 63 7851 z236 z237 step236 (PivotSteps.append 16848 mask 64 7787 z237 z238 step237 (PivotSteps.append 16848 mask 64 7723 z238 z239 step238 (PivotSteps.append 16848 mask 65 7658 z239 z240 step239 (PivotSteps.append 16848 mask 66 7592 z240 z241 step240 (PivotSteps.append 16848 mask 66 7526 z241 z242 step241 (PivotSteps.append 16848 mask 67 7459 z242 z243 step242 (PivotSteps.append 16848 mask 67 7392 z243 z244 step243 (PivotSteps.append 16848 mask 68 7324 z244 z245 step244 (PivotSteps.append 16848 mask 69 7255 z245 z246 step245 (PivotSteps.append 16848 mask 69 7186 z246 z247 step246 (PivotSteps.append 16848 mask 70 7116 z247 z248 step247 (PivotSteps.append 16848 mask 71 7045 z248 z249 step248 (PivotSteps.append 16848 mask 71 6974 z249 z250 step249 (PivotSteps.append 16848 mask 72 6902 z250 z251 step250 (PivotSteps.append 16848 mask 73 6829 z251 z252 step251 (PivotSteps.append 16848 mask 74 6755 z252 z253 step252 (PivotSteps.append 16848 mask 74 6681 z253 z254 step253 (PivotSteps.append 16848 mask 75 6606 z254 z255 step254 (PivotSteps.append 16848 mask 76 6530 z255 z256 step255 (PivotSteps.append 16848 mask 77 6453 z256 z257 step256 (PivotSteps.append 16848 mask 78 6375 z257 z258 step257 (PivotSteps.append 16848 mask 79 6296 z258 z259 step258 (PivotSteps.append 16848 mask 80 6216 z259 z260 step259 (PivotSteps.append 16848 mask 81 6135 z260 z261 step260 (PivotSteps.append 16848 mask 82 6053 z261 z262 step261 (PivotSteps.append 16848 mask 83 5970 z262 z263 step262 (PivotSteps.append 16848 mask 84 5886 z263 z264 step263 (PivotSteps.append 16848 mask 85 5801 z264 z265 step264 (PivotSteps.append 16848 mask 87 5714 z265 z266 step265 (PivotSteps.append 16848 mask 88 5626 z266 z267 step266 (PivotSteps.append 16848 mask 89 5537 z267 z268 step267 (PivotSteps.append 16848 mask 91 5446 z268 z269 step268 (PivotSteps.append 16848 mask 92 5354 z269 z270 step269 (PivotSteps.append 16848 mask 94 5260 z270 z271 step270 (PivotSteps.append 16848 mask 96 5164 z271 z272 step271 (PivotSteps.append 16848 mask 97 5067 z272 z273 step272 (PivotSteps.append 16848 mask 99 4968 z273 z274 step273 (PivotSteps.append 16848 mask 101 4867 z274 z275 step274 (PivotSteps.append 16848 mask 103 4764 z275 z276 step275 (PivotSteps.append 16848 mask 106 4658 z276 z277 step276 (PivotSteps.append 16848 mask 108 4550 z277 z278 step277 (PivotSteps.append 16848 mask 111 4439 z278 z279 step278 (PivotSteps.append 16848 mask 113 4326 z279 z280 step279 (PivotSteps.append 16848 mask 116 4210 z280 z281 step280 (PivotSteps.append 16848 mask 120 4090 z281 z282 step281 (PivotSteps.append 16848 mask 123 3967 z282 z283 step282 (PivotSteps.append 16848 mask 127 3840 z283 z284 step283 (PivotSteps.append 16848 mask 131 3709 z284 z285 step284 (PivotSteps.append 16848 mask 136 3573 z285 z286 step285 (PivotSteps.append 16848 mask 141 3432 z286 z287 step286 (PivotSteps.append 16848 mask 147 3285 z287 z288 step287 (PivotSteps.append 16848 mask 153 3132 z288 z289 step288 (PivotSteps.append 16848 mask 161 2971 z289 z290 step289 (PivotSteps.append 16848 mask 170 2801 z290 z291 step290 (PivotSteps.append 16848 mask 180 2621 z291 z292 step291 (PivotSteps.append 16848 mask 192 2429 z292 z293 step292 (PivotSteps.append 16848 mask 208 2221 z293 z294 step293 (PivotSteps.append 16848 mask 227 1994 z294 z295 step294 (PivotSteps.append 16848 mask 253 1741 z295 z296 step295 (PivotSteps.append 16848 mask 290 1451 z296 z297 step296 (PivotSteps.append 16848 mask 348 1103 z297 z298 step297 (PivotSteps.append 16848 mask 458 645 z298 z299 step298 (PivotSteps.append 16848 mask 644 1 z299 z300 step299 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex16848

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness16848 : BoundedSquare 13 36 :=
  LiftTwo.bounded 13 36 Ex16848.P 17254 Ex16848.ops (by decide) (by decide) Ex16848.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness16848
