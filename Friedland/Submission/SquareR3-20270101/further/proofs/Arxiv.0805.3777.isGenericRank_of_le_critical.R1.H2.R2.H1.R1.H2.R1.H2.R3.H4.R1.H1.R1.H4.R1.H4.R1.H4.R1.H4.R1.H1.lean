import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
    let j := ops % 16384
    if j < w then
      (word w x 0).testBit j &&
      sweep w mask m (clean w mask x j >>> w) (ops >>> 14) (used ||| (1 <<< j))
    else sweep w mask m (x >>> w) (ops >>> 14) used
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
    let j := ops % 16384
    if j < w then
      if (word w x 0).testBit j then
        advance w mask n (clean w mask x j >>> w,ops >>> 14,used ||| (1 <<< j))
      else none
    else advance w mask n (x >>> w,ops >>> 14,used)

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
    by_cases hj : op % 16384 < w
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
    (hw : 0 < a*(b*c)) (hm : m ≤ r*(a+(b+c))) (startWord : ℕ)
    (he : catRows (a*(b*c)) (row a b c P) (r*(a+(b+c))) 0 = startWord)
    (hp : pass (a*(b*c)) (geometric (a*(b*c)) (r*(a+(b+c)))) m
      (startWord,op,0) = true) :
    verify a b c r P m op = true := by
  rw [← of_short a b c r P m op hw]
  simp only [short,grouped,he]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex14112
def P : Array Point := #[(121375,27667492,182014259),(160751,138916479,109994757),(97862,210479914,109166386),(70028,14807899,157989446),(36318,6815869,18512582),(48797,102376403,21672806),(227164,209573287,50758478),(177379,150440525,9156585),(1687,216775005,163239887),(88691,115061700,202038410),(131802,133501168,48670835),(121562,92899784,22659424),(235484,190440973,17415168),(158519,208784540,8016277),(21186,66642011,95239350),(87563,151941571,167664718),(145299,198002492,126229552),(245468,17791940,146838766),(161652,114086953,143765749),(183527,173906707,127406122),(10721,61996062,6971714),(190892,25709408,188856294),(99358,258791852,208191585),(44411,204209369,20217080),(184414,107616855,89611634),(248045,136869124,22709726),(118495,100118221,210136859),(249371,256581666,86295730),(190072,230828052,2300619),(110779,150448324,124513607),(41198,99149316,256098025),(44153,37348967,120569694),(62394,179182110,158442749),(13457,77926126,39884087),(29085,45918504,262090996),(34715,185930626,103640263),(132716,226364564,264761868),(228518,235019798,128375045),(242177,69501177,223548858),(259781,7885107,37019222),(154778,13556998,28517321),(16601,252187362,239629297),(202955,261794081,93620479),(180471,217321641,180183771),(100576,46373877,62093544),(206988,70587990,121194145),(195585,254079315,209375518),(232591,44080999,34734385),(26653,264721947,51583297),(240899,32282661,260029102),(76331,162821580,59365704),(53730,39814163,29199068),(176747,3187601,29690667),(58800,13106730,14154799),(190240,16350595,32236703),(207880,120913486,20034287),(110561,55996134,251827587),(233198,211145687,173226640),(22994,104388818,262044901),(202528,78984152,22159521),(69923,164161349,99972853),(238913,3971213,27815316),(55022,259424962,198925761),(103952,214395666,6295897),(73711,95168720,125496068),(89565,76506892,168189440),(212209,37753973,140126936),(11324,129095059,53869560),(52294,150842513,99183776),(185808,74551691,234700422),(232365,36856082,170379659),(1382,258173610,21779657),(230523,23243359,63391884),(107791,200655207,1468760),(14363,149239306,68817361),(234832,79459671,204911731),(99305,186827904,139003160),(221724,31656863,183282986),(128900,17608532,52977776),(36476,112723374,4155678),(6156,121171885,117911838),(62059,38257574,67985214),(111340,188936656,253376748),(193000,150840723,163948426),(237611,205130390,5968381),(223015,213376740,257886363),(29373,102811016,27716973),(252711,157886590,139437345),(156460,238149673,214740388),(1016,215485319,111978742),(31781,45387032,15516449),(200374,178023261,241298212),(151703,192056573,67440704),(51819,73592990,127661982),(234699,207152909,228610280),(223399,160333383,84582532),(53230,236291847,162471404),(86565,163337708,234839786),(2164,132724104,59243974),(233958,93649329,171514956),(21890,26635900,15732813),(34914,247816722,182856295),(141498,13008282,73869038),(240559,74316713,35495224),(4579,141958793,80570561),(131283,34452125,10439874),(22240,46527566,214823332),(150203,214321884,50112795),(130218,169029440,261873341),(140926,220219259,94876267),(241416,22621673,211067770),(51951,43546902,263496093),(110129,209419668,242061620),(18041,211969674,108236976),(104369,59702158,249827741),(50375,230615390,1947064),(167436,3493477,235303933),(200514,54463970,262373352),(24489,47204521,246953880),(183724,127140656,81264074),(151992,122593804,259721611),(38105,158785801,230624977),(45235,150121271,25344380),(246341,146433213,7910060),(159617,104229196,85276146),(188649,22332908,117929133),(251220,46452691,66352719),(10801,147268935,111824207),(14202,129402442,162180773),(70778,159163873,86368782),(145506,254057309,131991078),(179104,70447877,151233912),(158960,143728346,93131446),(223344,17873295,236445249),(39140,252674907,224708419),(195337,174768622,239569455),(70337,7723777,107130383),(193170,155965511,115449797),(260803,266597715,56084862),(150807,157106061,21087158),(261611,238637544,74192467),(8976,116970577,80768941),(31808,146123839,123949978),(227715,82882490,125254750),(184935,140524734,163871507),(105479,141463113,248197049),(249279,144183119,152589007),(237540,172232359,122382323),(62073,244151290,118093684),(42400,213706777,103353807),(160204,17603767,50018848),(132360,235531614,88443029),(11281,172553120,107955570),(192937,154048509,15805060),(95931,145532635,87247981),(221687,256472867,24649262),(176718,80616043,45786412),(136855,17265608,85232109),(154733,194596166,145997107),(148173,60207983,7211017),(203064,193455045,50616758),(180281,36897221,56665894),(22739,27705243,191019334),(227377,26741187,97872765),(91016,187776130,176835241),(28827,131980811,240690138),(226502,121743999,36961802),(231135,16226077,253328218),(153129,131591277,167871801),(95832,238611351,23062649),(118306,170929387,90689980),(55059,195286956,261700682),(105427,14213137,120011160),(52107,182212096,258321186),(258493,161844540,162821049),(248226,7839289,160930011),(150585,100164744,204441452),(195481,65401996,252472889),(4815,235883369,237182749),(99338,123115762,179916091),(209551,62036853,196910938),(159318,99651405,103310681),(86170,220955008,56702518),(162,258376442,187101541),(113659,195847710,145475685),(29284,153860245,207065543),(55949,167768402,90025200),(58119,133122722,20364528),(116396,235109031,5132938),(70684,65258220,179790860),(85121,9663396,148300040),(213569,167087580,113232379),(23283,160245022,126324943),(80519,22718173,61028396),(165023,164624476,232708633),(74682,12592479,195215438)]
def ops : ℕ := 0xc002001000600040070020005002800b002400d0030011003801a003c0150058010004c014004801b005c0180070019007401efffc022007c024008c02000a00290084025009c02b00a802600b402c00bc02e00c003100d803200cc03400d403900e003a00dc03e00ec03c00fc04000f4042010404501100430118047fffc0480128049012c04e013404c013c050014c0540154051014805601600590168057016c05c017805d017c0630188061fffc0640180065019806701a006901a806d01b806c01ac07301c006f01c807101dc07501d007601e007a01f007b01fc07901f808001f4081022008302100820214087022c08a021808c023c089023808d0240091fffc092024c0940258095026409a026c097027409c02600a0027809f02840a2028c0a4029c0a502a00aa02a40ab02b40a602b3fff02b80b002bc0b302c40b502c80b602e00b702e80b402ec0c002f40bc02f80c102e40c402fc0c2030c0c703140cd032c0c803280c603400c903300d103380d2033c0d4034c0d503580d90363fff035c0da036c0dd03700df03780e003880e503840ea038c0e4039c0e803980e903ac0ee03c00ec03bc0ed03c40f2fffc0f303d00f503d80f703e40f803f40fb03e80fc04000fe03fc10404041020414103041c1090420106043410c042810f042c111044010e044c1120454116045c1140460119047c11a046c11d047011e0497fff0484120048c12804a812204a4124049812704b012d04c412e04bc12b04d413004c813304d813704e813b04d013dfffc13804e413e04f014104fc1430500144050814505181470524148052814c052c14f053814d0540151054815305501550560156055c15b056415c057815d058815a0580161058c1650598164059c15ffffc16805a816c05a416b05bc16e05b417005c817105cc17405d417605ec17705e018005e417a05f017d05f8181060817f061c183061018afffc186061418b0620189063818c0634190064418f0648193065419406601960664197066819b067019d06781a1067c1a006881a406ac1a306981a806a41ac06941aa069c1ae06bc1b0fffc1b106b41b706c81b406cc1b506e01b606e41ba06f01be06f41c107001bb07081bf070c1c5071c1c807281c407181cb07241cdfffc1cc07401ce073c1d107481d8074c1d407541d6075c1da07701d9076c1de077c1e007741e607841e207901e307941e807a41eb07a81e707b41ec07bc1ee07c01f107cc1f507c81f407d81f707e41fb07e01fa07fbfff07f01fd07fc200081420108082030818204081c20c082020b082420d082820e0844210084c212fffc20f085c2150850216086c21a086021d087021e086421f08802210890222089422c088c226089c22908a022a08b822b08c022d08bc23108cc23208d423608d023908dc23808e823c08f823b08fc240090c23d0907fff0908244091424709182480928249092c24c0934253094824e094425409403120c443130c503100c583150c6bfff0c5c31c0c643180c7831d0c6c31f0c803210c8c3240ca03220c943260c9c3290ca832f0cac32c0cc032d0cc43340cb83330cdc3320cd43360ce03390ce833f0cf03440cec33d0d0033e0d042550d17fff0d183480d1c3430d243420d2834b0d3034f0d343510d383500d4c3520d503570d543560d6c3580d6435c0d78360fffc35a0d743610d7c3620d983630d943670d903680dac36a0db43690dc036c0db836f0dcc3710dd03720dd43760de037b0ddc3790df837a0df037d0e1c3800e1037f0e083830e143860e043880e2c256fffc38a0e3038d0e2438e0e3c3910e4c3940e403920e603950e583970e6839b0e6439d0e7839f0e703a20e943a30e903a7fffc3a90ea03a00e843a60eb03aa0eac3ad0ec43ae0ec83b30ebc3b40edc3b90ed83b00ed43bb0ee83b80ef43bc0efc3c10f0c3c00f143c20ef83c40f1c3c60f203c90f303ca0f343cb0f383d00f3c24ffffc3d30f483d10f503d90f783d50f583d80f5c3dd0f6c3dc0f843df0f803da0f883e40f983e30f9c3e90f943e80fb03eafffc3eb0fb83ed0fc03f10fbc3f20fcc3f80fd43f70fd03fb0fe43fa10044020fd83fd0ff0400100c4040ffc3fe1014408101840c1024407102840f102c41110384101050413105440d10484191058258fffc4171068418107041d1078422107c42010904251084426106c428109c42310ac42c10a442d10a843010c442e10bc432fffc43310d043510dc43610e043910ec43a10fc43c10f444010f8442110c4411110446111c4481114449112844e113c44d112c4521130450114c457114445411544581164456116845e117c45c118c257118045bfffc45d1188464118446611ac468119c46911b046511a846d11bc46e11cc47111c847611c047411dc47511e047bfffc47911f047a11fc47d121447e1200484120448212184871224483122c48a122048c123848d124048f124c49112484961254494126449a126049b1274497128049e12884a1127c4a3129049c1294259129bfff12a04a712a84ae12a44ab12b04ad12bc4b012c44b212cc4b412e84b512d84c012dc4b812f04b913044c312ec4bf12fbfff13144c212f44c713104c613204ca13304d1132c4c913344d213384cf134c4d013504d513684d813644db135c4dc13744d6137c4e113804de13884e413944e6139c4e313a04ea13ac4ef13b425afffc4f513b84e913c04ec13c44f413d84f213e04fc13cc4f713e44fb13e84fd13f84ff1400503140450514205021410506141c50afffc509142c50c143450e143c5101448511144c514145451c145851a145c519146c518147451e147c520148c52414845261488529149452b149c52814a852c14b853214c452f14c053414e025bfffc52d14ec53314dc53614d453a14f853d14f053914fc540150c542150454615105491520545152c54a151c54c15345501547fff153c5531538552156055415545591558557157455a157055b1578561157c562158056315985641594568159c56915ac620188856a188c62118a062418a4625189862c189c62a18ac62e15b025cfffc63018b463318d462f18d063118c863618e063718ec63c18f463a190463918f864318fc64219106401914646192c64afffc6471920649193c64c1938652193465519446501950653195c658196465d195865a196c65c1978660199065f198466219ac6651998668199c66d19a466319a866e19bc67119b067519c067315b425dfffc67219d067619dc67a19ec67819f867919f06811a006831a1067d1a1468219fc6861a1c6881a2c68d1a306891a3868f1a4068afffc6921a4c6981a506911a5469c1a586991a6c6971a7c69a1a846a21a8c6a01a746a41a9c6a91a786a61ac06aa1a946a81ab46ab1ab06ae1ad86b21abc6b11ae86b51ae46b31ad06b815b825efffc6b71aec6bc1af46c01afc6c41af86c11b086c31b146c71b386c61b246cb1b286c81b3c6cc1b406cd1b446d21b506d51b4ffff1b606db1b586d71b646dd1b786dc1b686df1b806e11b886e31b946e41b986e71ba06e91bc46eb1bb06ef1bb46ea1bc86f31bb86f41bc06f61bd46f71be06fb1be86f91bf07011bf470015bc25ffffc6fe1c086ff1c0c7051c107071c207061c2470b1c3070e1c2870f1c407121c4c70d1c447151c5c71a1c507161c6071b1c7871f1c6471c1c77fff1c807211c887231c947241c987281ca47271ca872d1cb072b1cbc7311cc87331cb87301cd07381cd87351ce87391cfc7371cec73d1cf07401cf87421d147411d1074715c0260fffc7431d2474b1d287481d1874d1d307501d3c7511d387531d587521d507571d547581d7075a1d7c75b1d6475e1d74760fffc7641d847631d947621d9c7691da87661db07681dac76d1db87701dcc7771dc47751dbc7721dd07781dd877b1df47791de877c1df87801e0477f1e207831e2c7821e187841e147871e2478a15c4261fffc78e1e3078d1e3c7901e4c7911e507921e547981e5c7961e6479a1e7079d1e6c79f1e787a01e887a41e8c7a61e847a7fffc7a51ea87a91eb07a81eac7ae1ec07ad1ec47b31ebc7b21ed07b61edc7b51ee87bc1ee07bd1ee47bf1eec7c51f047c21f007be1f0c7c41f187c81f1c7ca1f2c7ce1f307cd1f247d11f3c7d415d42651f4bfff1f547d01f587d31f5c7d81f647db1f687dd1f807e21f7c7dc1f787e11f8c7e41f9c7ea1f947e61fa47e81fc47ef1fac7f01fc87edfffc7f71fb07f41fd47ee1fcc7f61fe47f81ffc7fb1ff07fa1ff480220007fe2010801200c80820148062024807202c80f202880c20388102044814204c8122034815205881815cc263fffc81a205c819206c81e207c81c20748202084824209882220a88232094829209c82f20ac82820b482e20b083520c0832fffc83120cc83420dc83620e083b20f083a20e483f20f883d2100841210c8462108844212484521288482138847213484b21308502150851213c853214885621608552164857216885c217c85b15d82662177fff218085e218c866218486421a4862219c86521a886821ac86c21b486e21c086f21cc87821c487221e887421d4876fffc87c21e487721ec88021f487f220487e220c885221893024c893324d093524dc93124d893b24e493c24e893824f493e24fc9402508941250c946251094925289472514948252c94c255088a15e826a253894d2543fff254494f25489532554956255c9592568958257095f256c95e2588960259095d258c9612594966259c968fffc96925bc96c25ac96d25c096a25b897125c897325d097725d497825d897925ec97e25e898125f497c25fc9832600982261498426189882628987262498b26309942638990264898d263c88d15f426dfffc9912654993265c99826689962670999266c99e267c9a026749a126889a326909a626949a9269c9a826a89ae26ac9ad26bffff26c09ac26c49b326c89b626d09b526dc9b926ec9b826f89ba26f09c027109bd26fc9c227049c327149c6271c9c827249ca27349ce272c9d127309cf274c9d027489d627509db275c88815e0268fffc9d927609d527809dd27709da27849de277c9e227949e6278c9e4279c9e827ac9ec27a49ed27c09ea27b89f127bc9f327c89f427d49f6fffc9f827dc9f927e89fb27f89fc28009ff27f4a012808a05280ca042820a06281ca0b2828a092834a0c283ca0e2840a112848a132858a152850a17286ca192870a1e286088e15f826e2874a1ffffca212880a242868a232894a282898a292888a2b289ca2c28b8a2a28b4a3128bca3028d0a3228cca3528d8a3728ebfff28e0a3b28e4a3d2900a3e2904a3f28f0a42290ca452918a472910a482924a4a292ca4c293ca4d294ca512938a502950a522958a58296ca572968a5d2954a5c297ca592988a60297888915e4269fffca652998a612990a63299ca6929a8a6b29b0a6829bca6e29c4a7029c8a6d29d0a7529cca7629e8a7929e0a7b2a00a7729f3fff29f4a7f2a04a7e2a0ca842a18a882a14a822a24a8a2a2ca872a34a8e2a3ca942a44a8c2a54a932a5ca902a58a922a60a9a2a64a9c2a6caa02a74aa12a78aa22a7caa42a8caa52aa088b15ec26bfffcaa72aa4aa62aa8aab2ab0aae2abcaad2ac0ab12accab52ad8ab22ae0ab92ad0ab72af4aba2aecabc2afcabe2b04ac0fffcac22b0cac42b1caca2b14ac62b20acc2b24acd2b2cad12b3cad02b48ad32b38ad52b58ad72b50ad82b64ada2b70adb2b80ade2b74ae32b7cae12b88ae42b94ae62b9cae82ba4aea2bac89116042712bb7fff2bbcaec2bc0af12bb8af22bccaf52bd0af62be4af72becaf82bf4afa2bfcafc2bf8b002c08b012c20b032c10b052c40b062c1ffff2c24b0a2c2cb0d2c30b0e2c3cb122c44b152c80b192c50b132c58b182c5cb1b2c68b1c2c84b222c94b1d2c78b1f2c90b272c8cb282c98b2d2ca4b2e2cacb2f2ca8b2c2cc488c15f026cfffcb302cc8b352cd0b3a2cccb362ce0b372ce4b3b2cfcb402cf0b3d2cf8b442d08b412d38b452d0cb462d28b472d30b492d20b4b2d3ffff2d44b4d2d40b522d4cb542d60b552d58b5c2d64b572d6cb5e2d74b612d7cb602d68b622d90b672d8cb6a2d98b652dacb682da4b6c2db4b6f2dc0b712dc8b6e2dccb742dd489016002702dd8b77fffcb782de8b7b2de4b7c2df4b7f2df8b802e08b812e0cb862e1cb892e20b842e28b8b2e14b912e34b8e2e30b932e3cb96fffcb982e54b902e68b9b2e64b9d2e78b9c2e80c402e84c423104c433110c453128c473120c493118c4b3138c4d3130c4f3140c52315cc543144c533160c553158c593174c5a2e888921608272316cc5efffcc5f319cc603198c633170c623190c653184c6831a8c6b31bcc6931b4c6c31b8c7131d4c7031dcc7231d0c7afffcc7b31e0c7631ccc7931f0c7d31f8c833200c7f3210c823204c853220c893218c8f3228c873238c8b3230c903260c8d3244c943248c93325cc95326cc993268c9d3258c9f3270ca02e9089416102743288ca43298c9e3287fff329cca8328cca532a4caa32b0cab32bccae32c0cb232b4cb132cccb432d8cba32e0cb932d4cb732eccc3fffccbd32f0cc53300cbf3310cbe3324cc13308cc73320cc6332cccf3330cca3338cd03334cd23344cd33354cd63350cd73368cdb3360cde3364cdc3374ce03384cdf3388ce42e8c893160c273fffcce53398ce733a0ce933a8ceb338ccee33b4cec33bccf133d8cf033d4cf233e0cf333d0cf733e4cfa33f0cfb33f4cfffffcd003404cfe340cd043414d023420d06341cd09342cd0e3428d0c343cd0d3440d11344cd123450d15345cd163468d193460d1b3470d213474d1e3488d1f348cd203490d2534a4d262e98896161827634abfff349cd2b34b4d2c34b8d2834bcd3134ccd3234d0d3634c0d3934ecd3534e8d3734f8d3f34e0d3d34f0d403504d443508d49350ffff3514d4b3520d463528d4c351cd4f3534d513538d523550d503560d533564d573554d563584d5b3568d5c3574d5e3588d60357cd633598d653590d6835a4d6735b8d6a2e9c897161c27735b0d6dfffcd7535c0d6b35bcd7435ccd7235e4d7135dcd7a35ecd7635e0d8135f4d7e3600d823610d7c3620d7f3614d83361bfff361cd893628d8b3654d8c3634d913640d8e363cd92364cd943658d973674d983664d9b3678d9f3670d9a3680da1368cda53690da636a4da236a8da736a0dab36b0dad36b8db22e7c88f15fc26f36c4daf36c3fff36d0db636dcdb336d4db836e4dba36ecdbf36f4dc036f0dc1370cdc23714dc4371cdbe3718dc9372cdccfffcdcd3720dca3744dcf3738dd03748dd43754dd6374cdda3764ddb375cdde3760ddc3774ddf3780de43794dea378cde637b4de73784de237acde837a4df037bcdec37b8df237ccdf12e94895161427537dbfff37d0dfc37dcdf837f8dfa37d4df937f4dfb37fce003804e023818e033814e073824e043828e0c382ce083834e10fffce0f3838e12384ce143858e173844e1c3868e153860e19387ce1b3878e20388ce223874e213894e263890e2738a4e2b38a0e2a38b0e2e38b4e2f38c0e3238cce3438c4e3638dce352eb089c163027c38e0e3938ece3afffce3f38f8e3d38f0e403904e44390ce423920e453918e473928e49392ce4d3930e4e3948e4f3940e51fffce533954e573950e583958e593974e5a3970e5e396ce603988e66397ce613990e6339a4e65399ce6839ace6e39b0e7039bce6a39b4e7139c8e7339dce7539e0e7439ece7639f0e7a2ea889a162827a39f7fff39e4e7f39f8e813a00e823a0ce863a1ce8a3a14e883a24e843a34e903a30e8b3a38e8f3a44e963a4ce943a48e99fffce953a5ce983a70e9d3a68e9e3a6ce9f3a80ea13a8cea53aa8ea63aa0ea93aaceb13ab8eac3ac0ead3ad4eb33ad0eaf3ae8eb73d40f513d4ceb63d54f593d48f563d60f5a3d5ceb22ea489916242793d53fff3d7cf5b3d74f5c3d78f653d80f613d8cf623d98f643d9cf693dacf6a3da0f6e3dbcf6c3db4f743dc4f703dc8f78fffcf733dd8f753e00f773de4f7d3decf7c3df8f7f3e08f7a3e28f813e10f833e14f883e18f873e2cf8c3e24f8d3e38f913e3cf903e50f923e58f983e4cf973e54f9b3e64f9a3e78eb92eac89b162c27b3e70f9dfffcfa33e7cfa03e88fa53e84fa63e90fa73ea4faa3ea0fac3eb4fab3ebcfb03ec8fae3eccfb13ed0fb53edcfb63ee0fb93eebfff3ef8fc33eecfbc3ef4fc53f08fc03efcfc13f18fc43f1cfcc3f20fc93f28fcb3f34fce3f3cfd33f40fd13f50fd53f58fd23f5cfd83f64fda3f78fdb3f74fdc3f84eb82ea089816202783f8bfff3f7cfe33f80fe63f90fe53f9cfea3fa0fe93fb8ff33facfec3fc4fed3fbcff03fd4ff43fdcffb3fd8ffc3fc8ff8fffcffa4000ffe3ff4ff93ffd00140090034019004401d0084015009402d012402900c403500e404100f404501340550144059017406901b406101d4065022407101f4079020408cebb2ebc89f163c27f4087fff3af10264091025409d02840a902940b502b40b102f40b903240c503440c103540d903340dd03840e503a40ed043fffd03c3afd04140f903d40fd04441010424115047411904d4121049412904b414104c4139052413d054414d0554145056415d05a4161059416d05c417d05e41810614175062418cec32ecc8a3164c2834197fff4191066419d06841a506b41a907041b106d41b906f41d107341c907641e507741d507c41c507b41e907d41f907ffffd082422108341e108142010844215086421d08a4231089423d08b423908d42410914251092425509342590984279097426509b426909c428509d427d0a0428d0a442890a54298ebd2eb489d163427dfffd0a842b10a742a50ab42b50aa42b90af42c10b142d10b342c90b542dd0b642f50b842e90b942f90c042ed0bc42fd0c2fffd0c4430d0c543050c743210c643290c943350cc43390cb43410cf43450d343490d4435d0d543590d843650db43690dc43790e343810e143910dd43950df43890ec43a10eb43a4ec42ed08a41650284fffd0ea43b50e743bd0e643b90f043d10f143d50f343d90f243dd0f943e10fa43f10fb43f50fe43fd10144091034415104fffd100441d109442110a441910b4435110443d10c444510e4451112445d113445511a4459119446111b4471123448111d448511f4491122447912544a112644a512a449d12e44acebe2eb889e163827efffd12c44bd12d44cd13044c513244d513444dd13644ed13944f113844e913e44fd13d45011414509145450d1484511149fffd146451d14a452d14e453114d4549150454514f454d1544555156455d158456515a456d161457115d457915f4589160458d1644599167459516845a916945b516f45ad16c45b8ec52ed48a5165428545c7fff45c117345c917645d117545e117745e517a45ed18045f517c45f918345fd184460518c4609185461d18a4619188462ffff462518d4639191463d190464d19446491954661196466519b4669197467519c467d19e46811a146891a346911a946991a746a91a546a11ac46ad1b046b51ae46c51b846bcec92ee48a9166428946e7fff46e91b346d51bb47091b646f11be46f51c047051c546fd1c347191c447211c747251cb47351ca47391cf47311d3fffd26047511d549851d94995262498d26449a1266499d26a49ad26d49a526f49c126c49b927449c527349d527749c927649e127949e927b49f527e49fd27c4a012854a09284475cec72edc8a7165c2874a0ffff4a052864a1d28b4a2128d4a2528a4a3928c4a452904a3d2944a492974a592934a652954a6129c4a6929d4a7929b4a7ffff4a852a04a892a44aa12a64a8d2a94a9d2aa4a952ac4aad2b04ac92ad4ad12ae4ad52b14acd2af4ad92b74ae12ba4ae52bb4af12bd4af92c04afd2c14b092c34b212c44758ec62ed88a616582864b2bfff4b152c64b1d2c94b2d2cf4b412cc4b352d14b492d34b392d44b592d54b5d2d84b692d94b6d2dc4b792dd4b7d2e2fffd2e54b812e14b9d2e84b8d2e44b992e94bad2ea4bb12ed4bb92ef4bc12f14bcd2f54be12fa4bd92f24bdd2fb4bd12f94bf12ff4bf53004c092fe4c153014c1d3034c193084760ec82ee08a816602884c2530a4c37fff4c2d30e4c313044c453124c3d3104c513154c593174c6131e4c6531a4c753134c6d31c4c7d3214c81322fffd3244c9d3254c8d32a4ca53284c9932b4cb132f4cd132e4cb53304ccd3314cd53324cd93394cdd33f4ced33a4cf133e4cf53414d153404ce13474d0d3424d1934b4d113494768eca2ee88aa166828a4d3534afffd34e4d3134f4d213534d493514d413554d513564d6135a4d8135b4d653574d7135d4d793634d853624d7d368fffd3644d993674d9536a4da536c4dad36d4db93704dbd3734dc93714de93744dd537b4dd93774df13824df537f4de13804de537e4e153814e0d3864e113894e2938c4e1d388476cecb2eec8ab166c28b4e3ffff4e3538b4e393914e493944e4d3904e593954e5d39b4e653984e6939e4e7d39c4e753a04e853a34e893a44eb53a6fffd3a54ea13a74ea93ab4eb13ae4ebd3b14ea53b04ecd3b24ed53b64edd3b84ee53b44eed3c44ef13ba4efd3be4f053bd4f013c24f193c34f253c54f1d3ce4f213ca4f2d3cc4770ecc2ef08ac167028c4f43fff4f353cf4f5d3d14f4d3d44f493d54f593d94f613de4f693df4f713dd4f6d3e24f813e14f913e54f8d3e64fa93e74fad3e84fb53e94fbbfff4fb13ef4fc13f14fd13f24fcd3f54fe53f74fe13f64ff13fa4fed3fd4ff940050053ff5009407500d40450154065029408502d409503141250394104748ec22ec88a21648282fffd40d503d411504d4145055418505d41a505941b506541c507541e507d42150814245089423509542750a142a509942cfffd42b50a542e50b543050c943350c542f50d143850d943550e943950dd43b50f944050f143d511544150fd444510944351194475121449512944b5139450513144d51494544774ecd2ef48ad167428dfffd44f51454555159457514d458516545a516d45c517545f518145e518d4645189466518546a519546751ad46851a546dfffd46c51c547051bd47251b947351d947451dd47551e547b51e147a51f147d51f947f5211480521548152254825221486521d483522948c522d48e5241491525148f52354924778ece2ef88ae167828efffd493526149552714965265497527949d527d49a526d4a052954a152894a352914a6529d4a852a54aa52b14ab52b54af52cd4ae52c3fff52c54b952d54b452dd4ba52c94bb52d94bc52e14bf52f54be53014c153154c653214c3532d4ca53254cf53314d153394cd53494d0534d4d653514d5535d4d84780ed02f008b016802905367fff53694db53714de53754df53954e353914e253a14ea53994e753a54ec53ad57253c14ed53b957355c157755e1574fffd57155d557655f157955e957b55fd57d561158255f958156015835619585561d58a562558b5635588563958f56495905631591564d5945655599565959b56615a0565d4ef477cecf2efc8af167c28ffffd59c566959d567d5a256795a556855a456bd5a356a55a6569d5a856a95ab56c15ae56c55ac56c95ad56d15b856e55ba56cffff56d55bd56f95bf56d95bb56f15b757055c3571d5c057095c557115c957195c857295cb57455cc57355ce573d5d257415d7574d5d557595d457615dc57655db57694f24788ed22f088b21688292577bfff577d5dd57895e157815e457955e8578d5e657a95e957b15e757ad5ed57bd5f757b95f157c95f857cd5f057d15f6fffd5fb57e55fe57d55fa57f15fd580960357fd6005805605581160858256075829606582d60c583560e584960f584561358416145855616585d61b5861619587161a58814f3478ced32f0c8b3168c2935877fff587961f588d622589162a589962158a1627589562958b162b58bd62d58c562e58c163258d163358e563558d963cfffd63858ed63f58f5637590563a591164258f96435919645590164b5921647592564a593164d59396505945655593d65359496545965658595965a597165b5975657597d4f14784ed12f048b11684291fffd66459816625985666598d665599d66859a565e59a966b59b166f59b567159b967259cd67059dd67459d567859e567659effff59f167a59f567f59f96805a056825a0d6845a156865a1d6885a2968d5a2568c5a2d68f5a4568e5a416925a616935a596975a556945a716995a7969a5a6d69d5a7d4f54794ed52f148b516942955a83fff5a856a45a996a75a896a85aa96ac5a8d6ab5a956ad5aa56ae5abd6b05ad16b15acd6b25ad56b75ad96bc5ae16b9fffd6bd5afd6ba5aed6c15b116c85b016be5b096c75b156c65b256ca5b0d6cc5b2d6cd5b3d6ce5b456d55b416d25b4d6d75b516d95b696d65b756d85b796db5b7d6e15b7150047c0ee02f408c016c02a05b816e3fffd6e45b956e25b996e95b9d6e85bbd6ed5bb16f85ba96fc5bb96f45bc16f35bc56eb5bd56f75bc96fb5bd96fa5be5705fffd7005bf57025bfd6fe5c057035c1d7065c217095c1170c5c3970a5c2d70d5c3d7105c457125c4d7145c5d7165c557185c6571a5c7971b5c717205c9171d5c8d4f64798ed62f188b616982965c87fff5c7d7255c897265c9d7295ca972c5ca172b5cb972d5cc572f5ccd7325cc17345cd57365ce17395ce97375cf173b5cf973f5d03fff5d0573d5d097435d157445d197475d2174c5d2574a5d3d74e5d2d7515d357505d497535d617565d517555d6575b5d5d75e5d7175d5d6975f5d817615d8d4f7479ced72f1c8b7169c2975d9bfff5d897655d917685d9d7695da976d5dad76f5db97705dc576c5dd17765dc97755de17735ddd77b5de977c5df97805dfffff5de57815e0978b5e0d7845e1577d5e257865e297875e3178d5e2178f5e417925e397945e457935e557965e5d79b5e697985e757995e8179c5e9579f5e9179e5e894f847a0ed82f208b816a02985e997a35ea17ab5e87fff5ea97a75ea57ad5ebd7ac5eb97b05ec97b45ec57b55ecd7ba5ee17b95ed97b75eed7bd5ef17bffffd7be5f097c05f057c35f117c55f197c95f1d7ce5f217cb5f317d05f297d15f357d85f3d7d35f657db5f557d65f717da5f7d7de5f757e05f857e65f957e35fa57e45f894f44790ed42f108b416902945fa17ee5fabfff5fad7ed5fbd7f25fd17f65f9d7ec5fd57f35fe57f85fed7f75fe97fd60097fc5ffd7fe62098006005881fffd803620188562218836211887622588c621988b622988e625d88f62358906245892624d8946255896626d898627d89a627189d628d899629189e62898a062958a160194fd47b4edd2f348bd16b429dfffd8a662a58a762a98ab62a18ad62b98b162b18af62c18b362c98b662e18b462ed8b562e58b762e98bd62f98bc62fd8c1fffd8c063098c363118cd63158c663218c763258d0633d8ca63318cb63498d863458ce63518d363598dc635d8db63658dd63798d5637d8da63818e363898e163918e560114f947a4ed92f248b916a4299fffd8e763998ea63ad8e963a18ec63b98f263cd8f163bd8f063b58f763d18f663d58fb63e58f863f58fc63e98fe63fd9006407fff640d906641190564099076421909642990b644190c643590e643d9116449914644d9156459917646d91c646591d646991e647d918648592064899236491926603550147c4ee12f448c116c42a16497fff64a192764a992c64a592d64b992f64ad93064c593364c993564e193664d193764e993964ed93c64f993d65019426507fff64fd944650d9456519948651d949652994b653594c653d9506539951654d95465499566561955656d9596579957656995c658195d657d961658d9626599965601550247c8ee22f488c216c82a2fffd96865a5964659d96a65ad96c65bd96d65b997165c197465cd97265dd97565e197665f197965e997b65fd97d660d98165f9980fffd982661598466299866621987662598b663198d663998f66419916671992664d9966651995665d99d6665998667d99b66799a066859a366699a266999a4602150347ccee32f4c8c316cc2a3fffd9a766a19a566a59aa66b19ab66b99b066c99ad66c59af66cd9b666d19b766d59b966e19bb66e99be66f19bd66fd9c067059c2fffd9c367119c667159c967299c767399cf67219cb67499cc67359d067519d367559d667459d767619da67719dd67659de67819e2677d9e4676d9e367999e7604550547d4ee52f548c516d42a5fffd9e567859e867a59ea67b99eb67b19ed67bd9f067d19f267c59f367d59f667dd9f967e99f868059fb67f59fc67fd9fe6801a02681da036815a08fffda066811a0b6835a0a6839a09683da106831a136845a126855a166851a186869a19686da206875a1c685da1e6889a23687da21689da255f5d4c746dcea72e5c88715dc2676891a2668a1a2968ada2d68bbfff68bda3068b1a2a68c5a3368d9a3268d1a3968e1a3a68d5a3768f5a3b68f1a3f6909a3efffda406905a436915a476911a496935a466929a48693da4b6939a4c6949a536941a516951a556959a57696da596969a586971a5f6979a616975a60698da666989a65601d50647d8ee62f588c616d82a6fffda64699da6969ada6c69a1a6a69b9a6f69c9a7169b5a7369c1a7469d5a7769e5a7869d9a7a69eda7d69f1a8469f9a8269fda85fffda876a05a806a2da836a19a8a6a3da886a25a8c6a39a8d6a41a916a4da966a55a926a61a9c6a5da946a69a9d6a7da9b6a65a9e6a8daa56a85aa06a89aa7604d50747dcee72f5c8c716dc2a76a9bfff6a91aa86aa5aad6aa9aab6ac9aac6ac1ab36abdab46ab9ab16ae1ab76ad5ab96ae9abc6aedab66af5abe6b01ac6fffdac36afdac56b09ac46b1dac86b25acb6b31ac16b29acd6b39acf6b41ad16b51ad26b59ad56b4dad76b61ad96b71ade6b75adb6b69ae36b81adf6b85ae56ba1ae6604950447d0ee42f508c416d02a4fffdae76badae96bb1aea6bb9aef6bb5af06bc5af46bc9af66bcdaf56bddaf96be1afa6bedaff6bf5afc6bf9b066c1db04fffdb026c0db056c21b096c29b0c6c39b0b6c45b0d6c3db106c49b136c51b166c55b1d6c61b176c81b926e45b906e55b946e4db966e5db9d6e69b986e65b9b6e79b23604150947e4ee92f648c916e42a9fffd8146e89b9f6e85b9c6e81ba56e9dba36e91bac6e99ba86ea5bad6eadbae6ed5baf6ec9bb06ed1bb86ee9bb16ecdbb66eed817fffdbbc6eddbbd6ee5bbe6f01bc16f15bc26efdbc46f21bc96f0dbc76f29bcd6f2dbce6f31bcf6f45bd36f55bd46f41bd66f49bda6f61bd76f65bdb6f71b22605950847e0ee82f608c816e02a8fffdbde6f81bdd6f91bdf6f95be96f8dbe66f9dbe86f85beb6fa9bec6fb9bed6fc1bf36fc5bf46fc9bef6fd5bf86fd9bf96fddbfa6feffff6ffdbfd6ff1c027001c01700dc057011c067025c0a701dc0b7031c0e7021c0d7041c0f7045c127055c137059c177051c187065c1b7071c1d7079b24606150a47e8eea2f688ca16e82aa7087fff707dc237081c277089c257091c2670a9c2970a1c2b70b1c2d70b9c2f70c1c3270c5c3370d1c3570e9c3870ddc3bfffdc3d70e5c4170f9c3f70f1c40711dc467111c42710dc497115c4c7121c4b7129c547139c4d713dc537141c587155c5c7145c5b7159c5a715dc597175c5e7181b26606d50b47eceeb2f6c8cb16ec2abfffdc62717dc61718dc647195c66719dc6871a9c6c71adc6971b5c7271c1c6f71cdc7471c5c7671d5c7971e1c7a71edc77fffdc7f71f1c8071f5c8271f9c81720dc847215c867221c8d7225c877245c8c7249c8e723dc8b725dc937241c947259c957269c99726dc9c7261c9d7281c9e7285b21606950c47f0eec2f708cc16f02ac727dca2fffdcaa728dca57291ca772a1ca972b1cae72b5cb372bdcab72c1cb272d9cb172d5cb472e5cb872ddcba72f5cbffffdcbb72f1cbe7301cc17311cc37315cc77329cc97319ccd7321cce7349ccb7331ccf7341cd57351cd1734dcd77361cdb7365cda7359cdc7375cdf7381ce17389b25605550f47fceef2f7c8cf16fc2affffdce373a5ce67391ce873a9ce573adce773b5cec73b9cf273c1cf173cdcf673d1cf573bdcfc73e1cf773e5cfb73f5cfe73fdd01fffdd007409d04740dd057419d077421d097429d0b7431d117439d0d7441d0f7451d12744dd15745dd197469d1c7461d1d7481d1b7479d217489d1f748db28606550d47f4eed2f748cd16f42ad7491d2574a1d27fffdd2674a5d2a74add2c74b5d2f74b9d3074c5d3474e1d3574cdd3774d9d3974f5d3b74e9d3c74f9d3f7501d42fffdd41750dd467511d457531d477521d4a7525d4b7541d4d753dd547549d51754dd557561d5a7559d577571d59756dd5e7575d5f7581d657591d61758db2960715114804ef12f848d117042b175a7fff7599d6275add6775a1d6c75b9d6f75cdd6d75d1d7175c1d7675f1d7275ddd7b75d5d7a75e5d7875f5d7e75fdd82fffdd81760dd807611d85761dd8a7625d917631d8d7621d907639d8f7651d92762dd937659d957665d9a765dd987675d9e767dd9c766dda1768dda07699da576a5b2a60755124808ef22f888d217082b27691da7fffddaa76a1dab76b5dac76b9daf76c5db276c1db376d9db776d1db576e1dba76eddb976f5dbc7709dc5770ddc17713fff7701dbf7719dc77721dc97739dca772ddcc7735dcf7741dd37745dd47749dd57765ddb7775dd8775dde07779ddf7771de2778dde47795de97799de777a1b2b607d513480cef32f8c8d3170c2b377affff77fddea77b1de177b9ded77bddf077e1df977c5dfa77f1dfd77ede0277f9e017801e067811e05780de087825e177829e0e781de14fffdea37a85ea47855ea07a95ea27a99ea87a9dea97ab5eaa7ab9eaf7ab1eb27ac1eb17aadeb37ad5eb47ad9ebc7addeba7ae5ebe7af5ec07859b1e60254fe47b8ede2f388be16b829efffdec37b09ebf7b05ec67b11ec57b1dec87b2dec97b35ecc7b41eca7b55ece7b45ecf7b65ed27b59ed37b61edc7b69eddfffdede7b6dee37b7dee07b89ee47b85ee77b99ee87b95eea7ba5eeb7bb1eee7bbdeed7bc5efa7bd1ef27bd5ef67be5efb7be1efc7bddefd7c01efe7bfdf027875b2d608551e4838efe2fb88de17382be7c05f037c11f08fffdf067c25f057c1df0a7c2df0e7c41f0d7c4df117c49f147c5df167c55f1a7c71f187c65f1b7c75f227c79f207c87fff7c7df237c91f267c9df257ca9f297cc1f2d7cb1f327cb9f2f7cd9f317cd1f337cd5f377ce5f387cf1f3b7ce9f3f7d05f3e7cf5f487d0df427861b2c60815104800ef02f808d017002b0fffdf457d19f407d29f497d2df4f7d35f4e7d41f517d31f537d49f567d55f547d6df577d61f597d79f5c7d69f5d7d85f5f7d9ffff7d95f687d91f627dadf667db5f697dc1f6a7db9f6f7dc5f6c7dc9f737dd5f777dd9f797dd1f7a7e01f787e05f7b7df5f7e7e09f857e21f867e0df847865b2760895144810ef42f908d417102b47e1df89fffdf8b7e35f907e31f8a7e39f927e4df947e45f967e3df957e5df9d7e65f9a7e71f9e7e7dfa37e81fa27e99fa87e87fff7e91fa57e9dfaa7eadfae7ea5fad7eb1faf7ec9fb07ed9fb17ee5fb37ed5fb87ef1fbb7ef9fba7efdfbd7f01fc27f05fc37f11fc87f15fc67f25fca787db2f608d51f483ceff2fbc8df173c2bffffdfc77f2dfcd7f45fcc7f39fd27f3dfd57f51fd67f61fd77f69fdb7f65fdd7f7dfe07f71fde7f89fe17f95fe47f99fe3fffdfe77fa1fe97fa9fed7fb9feb7fc5ff27fd1ff37fc1ff87fd5ff77fe9ff97fedfff7fd9ffc8001ffd7ffa0038006002801a004801600a803600780320097869b2e607950e47f8eee2f788ce16f82aefffde1b803a00f804a01380420178046015805a018805201d806601b8072020807a025806a021807e02680aa02280a2023fffde2180a602d80ae02c80c202e80c602f80d203280ce03780d603980e203680ea03d810a03c80fa03b80fe0448116041811a048811e04b812604a813604c788db3060b151c4830efc2fb08dc17302bc813ffff813a05181520538156052814205681660578162064816a05b817a0618176060818e06581a2067818a06681a606bfffe06c81aa06d81ca07181be07081ba07481ce07581da07981ea07781f607c81fa081820a07f82160808212087820e086822608b8232088822a08f82360937871b3360b551d4834efd2fb48dd17342bdfffe0998245b31789208e8262090824a095826a09c826e09d827a09f825a0a0828e0a182920a282960a8829a0aa82a60acfffdb3c787a0a782ae0ae82b60af82d60b282c60b482e20b782e60bb82f20ba82da0bd83020be83060c3831e0c283460c482fe0c9832a0c5831a0cd83220d07889b3e60b95214844f012fc48e117442c1834bfff834e0d883560d9835a0d7836a0dc83520db83760de837e0e183aa0e0838a0e4838e0e683ba0ec83b60f683de0ef83c3fff83d20f183d60f883ca0f384261b086d60f986c61b386d21b686e61b286ee1b886ea1b786fa1c086f21bf870a1bd870e1c587261c1871e1c8871a0fb7899b3460bd5204840f002fc08e017402c08713fff872e1ca87361d187321ce87421cf874e1d487621d5874a1d6875e1d9876a1db87721e5877a1e0877e1dd878a1e8fffe1e187ae1e6878e1e487a61e787b21ed87aa1ef87ba1f087c61f287ce1f487d61fa87ee1f787e61f887f21fe87fe1f687f62038802204880a205881a10a7881b3d60c15224848f022fc88e217482c2fffe2078822201882620c882a20d883e211884a20b883a210885a21788622138852215886621b887221e886a21d888221ffffe2228886224889e223889622688a622888aa22b88b622e88b222f88c223188ce23288d223688e223588e623a88f623788ee23e88fe23c8902241890a10b78c1b3260c55244850f042fd08e417502c489122438916246fffe249891e24a893a24b892224c8936251894a24f894e25589422548962257896625b8976256897e25a8972261fffe25e8982264899e262898e26c89a2265899a26989ae26a89b626e89c227189be27289d627389d227889da27789ea27989f627b89f227e89fe0fc78a1b4060c9523484cf032fcc8e3174c2c377dffff77d5df3783ddd67831e0b789de137895e2d78a5e3778c9e3378d9e3178e5e3478ede3a78f1e3578e1e4278f5e3ffffde4078f9e4178b9e1277d9dda76f9da27619d6a7539d327459cfa7379cc27299c8a71b9c5270d9c1a6ff9be26f19baa8a022818a0e2848a162828a220fa790db4160d95264858f062fd88e617582c6fffe2868a1e28a8a2e2898a3228d8a3a2908a462958a4a2948a3e2978a4e29b8a5a2998a6229f8a7229a8a7a29d8a822a2fffe2a38a922a18a962a68aae2a98a9e2a88aaa2ac8ad22af8ac62ad8aba2b38ad62b08ada2b28ae62b78ae22ba8af22bb8af62be8afe2c18b022c58b0a10c7911b3f60cd5284860f082fe08e817602c8fffe2c38b1a2c88b1e2c48b2a2c98b362ce8b2e2cc8b422d48b3e2d18b4a2d58b4e2d68b5e2de8b662dc8b622db8b6a2e0fffe2df8b762e28b862e38b922e78b962e88b9a2e98bb62ea8bb22ef8bae2ee8bd62f18bce2f08bca2f48bde2f68be22f98bfe2fb8c0a2fa8bf62fc8c0210d7935b4360e15294864f092fe48e917642c9793e2fe8c07fff8c323068c0e3078c163048c223138c2630b8c2a30f8c3630e8c463108c5e3128c523158c5a3188c6a31b8c67fff793231d8c7231f8c7a3218c823238c8a3258c9a32c8ca23278cae3248caa3308cc63298cba32d8cbe3338cca3378cd23368cea3358ce63388cee1117939b4860f552d4874f0d2ff48ed17742cdfffe10e8cf233e8cf633f8d023418d0e3458d1e3428d223468d123498d3234d8d2e3508d3e34a8d3a3518d4a3538d52355fffe3598d5a1138d5e35a8d6235b8d7635e8d823628d723658d863668d7e3638d923678da636e8dae3688daa3708db236d8dce36f8dc63758dda3788dde108794db4260d15254854f052fd48e517542c58dca3798dd210f8deffff8dea37e8df237d8dfe3818e023828e0e3848e163878e1a3888e2638a8e3638b8e3e38c8e3a393fffe3928e563908e5a39b84063918e5e3988e723948e763998e6a39f8e823a18e7a3a58e8e3a28e923a68e9e3aa8ea63ab8eb23a88eba3ad8ebe3b08eca1107945b4560dd527485cf072fdc8e7175c2c7fffe3b18ed23b38ee23b58ede3ba8eda3bc8ee63bd8efa3bb8efe3c18f0e3c48f023c28f163c88f1a3c78f2a3c98f363ccfffe3cb8f3e3ce8f423d88f463d28f4e3d58f5a3d78f523d98f6a3df8f6e3de8f763e38f8a3e58f863e48f723e68f823e78fa63e88fae3ea8fba3ec8fb61177941b4a60d552a4868f0a2fe88ea17682cafffde528fbe3f18fc23f48fe63f58fca3f38fde3f68fe23fa8fee3fc8ffa4018ffe3fd9002403901240290164069022407fffe409796640a902e40c904240e903640f905a411906e413906241a9066415907241d907a421907e4229082425908e4279092428909a42990be42b90aa1127955b44612d53b48acf1b302c8fb17ac2db6d1ffff90b642c90ce42e90d643690d243890de43990ea43d90fa43b90f2447910a43f91064c0910e444931e4c191224c36d264cafffe4c293124c5931a4cc932e4c893264cd933a4d0934a4d1933e4d3935e4d593524d693624d9936e4dc93764de93864df93824e2938e4e591261147951b4b60e552b486cf0b2fec8eb176c2cb939ffff93a24eb939a4e493b64e993aa4ee93c24ec93be4f293c64f593e24f493ce4fd93e64fa93de4fb93f250093fe4fe940ffff940650294125079416508941a50c942650d943a50b944250f942a5139452515946a5119462517945a51293da4da946651b947651c947e52191421157961b4d60e953c48b0f1c30308fc17b02dc947a4409481e56948e522fffe524949652794aa52694a252b94ba52994c252c94b652f94ce53194ca53494d653794e65369117fff94ea53894ede0d94f253d94fa53f9506542950e54495025469516547952a549952254b954254c953e54d954654e9552552954e55c955655d914a118795db58612153848a0f1830208f817a02d89562556fffe55e955e559956a55b958655f958a5609592565959a563959e56895ba56a95a656f95b257195ae57595c257295b657395dbfff95d257795ea57895f257b95e657e95fe58295f6581960258896165839612586961e58a962e58c962658d963a58f9642592964e5919146126791db376091517481cef72f9c8d7171c2b7fffe59696525959662597966659b966a59c967a59f968259d968e5a296865a496965a7969a5a896a65ae96aa5ab96b65af96c25ac96d7fff96ce5b496ca5b196da5b796e25bc96ea5b996ee5be96fe5bd970e5c0970a5c197125c697165c797265c8972e5cc97365ca97425d1914e1167915b3560955154814ef52f948d517142b5fffe12491565ce974a5cf974e5d597525d797625d697665da976e5dc97765de97825e3977e5e4978a5e597a25e797b65e1fffe0cb915a5ea979a5e997ae5ee97be5f097c65ec97ce5f497e25fb97e65f297da5f797ea5f597fa5fc97f65ff9802601980a604981e6039822605915e127796db5161055314884f1130048f117842d1fffe6069825e6b983260a983a60b9836612984e611984260f9852615985a617986661b986261c987e61d9886624986a62379a3fff988a61e9896620989a62798a262998aa62b98b262d98c263198de62e98ca62f98ce63598da63498e663e98ee63a98f6638991263c990a63f915212979b5b5b60ed53d48b4f1d30348fd17b42dd9917fff916a640990664399226469926647992e64c993a64f992a650994e64d994a654995a6589946655996a657996e65cfffe45d996665e9976660997e66299866679992665998e668999a66999b666b99b267199be67099aa67299ba67599ce67499de67899ea67b99da679917211b79c1b5c613154048c0f20304090017c02e0916e67c9a0267e99f66869a0ffff9a066849a0a67f9a166879a2a68b9a226899a3268e9a3e68d9a426929a466939a52698fffe69991626969a5669b9a7a6979a8269d9a6a69c9a866a29a7e6a49a8e6a59aa26a69a9e6a99aae6aa9ab26ad9abe6ae9ac26b49ac66b39aca6b6917e12b79c9b60614954248c8f22304890217c82e2919e6b5fffe45e9ae24619ade6bc9ae66ba9aee6bf9af66be9b066c29b1a6c09b166c39b226c49b266c79b2a6cb9b3a6cd91b26cf9183fff911a6d69b426cc9b466d29b566d49b5e6db9b4e6d99b6a6dc9b626e09b766df9b866de9b8e6e29b966e49baa6e79b9a6e89ba66eb916612a7919b3660995164818ef62f988d617182b679860ce8397fff839e0fe846a1008416106846612884b211c84b612584ba12f850213e84c614784ca13484ce141850e146fffe142796a14984c211d83f60e883320b08252078817204080920087fb1fd07ed1f987df1f607d11f287c31ef07b51eb89bb26ed9bba6f09bbe6f191b614479a9b5a612953a48a8f1a30288fa17a82dafffe6f284d66f59bce1489be26f69bd26f79bea6fb9bf66f99bf26fe9c067009bfe7049c0a7039c167069c2a7079c2e708847a709fffe71184e27129c3670c9c427139c3a7149c3e7159c5e7189c6a7169c6671b9c7271d9c7e7209c8671e9c8e7259ca272c9ca672a9cae72e91be1457975b4660f952e4878f0e2ff88ee17782cefffe14a9cbe7329cb67309cc67339cea73c9cda7359cd27399ce273f9cf673b9cde7429d1a7479d127459d2a7489d2674c9d37fff853274b9d3a74f9d467509f427539d867d29f4e7d19f527d69f5e7d59f667da9f627db9f827dc9f867e29f9e7de9f927df9f767e39f9675991ca14b79b1b5d614554148c4f21304490117c42e19d83fff9faa7529fae7ec9fba7ed9fbe7f19fc27f29fce7f49fe27f69fe67f79fd67fa9ffe7fea00e7fb9ff2807a0027fdfffe7629d5e801a02280ba01a80aa03280ea036809a042811a03e812a04e814a056818a05a819a06a81fa076817a06e823a072824a096822a09a763918e14d79a5b59612553948a4f1930248f917a42d9a0a2827fffe754a0d614ea0a682da0aa82ba0ba82fa0b2830a0c6832a0d2833a0e2836a0de83fa10a83ba0e6840a0fa845a107fff85468489d9a843a112847a126851a12a84ea152846a12e84ca13684fa142853a14a855a15e858a0f2820a0127e8a16a85ba17285da17a76491ba17879b9b5e613953e48b8f1e30388fe17b82defffe765a182769a17e862a18e861a192867a19686fa19a86ca1a286da1aa86ba1c2869a1d286ea1c6873a1da877a1e2879a1ea767fffe768a1fa87da1ee87ca20a888a1fe883a202884a216881a21e88ba22a889a21a88ca23688fa24a896a24e890a252897a256898a26a76b91c214f7971b4c60f152c4870f0c2ff08ec17702ccfffe15f91ce899a27689ba27289ea27e8a2a2868a0a28e8a4a2968a7a29a8a8a2ca8aba2b28a9a2c28afa2ba8b1a2ce8b491c7fff854e8b5a2da8b7a2e28b9a2ea8bca2fa8bba2fe8c3a2f68c0a3128c1a30a8c7a3168c8a32a8cca32e8cda33a8cfa3428d1a3568d4a34a76c91d215e79bdb5f613553f48bcf1f303c8ff17bc2df91d7fff91e28d3a35a8daa3628dba35e8dca3668dea3768e4a3828dfa38e8e6a3868eba39e8e8a3a68eaa3b28efa3ca8ee91dffffa3b68f4913a8f1a3c28f5a3ce8f7a3da8f9a3e28fba40a8fca3f68faa3fe903a41a908a402909a412907a41690aa42e90fa43290ea43676d91ea16379c5b62613d54448d0f24305090417d02e49daa9119dba910a44ffffa45a912a462914a46691ba472915a45e91ea49691fa48e920a49a922a486928a492927a4a692afffe92c9dc276fa4ba92da4c292ba4be932a4c6933a4d6934a4e2937a4fe93ba4f293aa4f6944a506940a50e942a4fa945a51e946a526948a52e77391da0ff79d1b6461a15584920f3830a091818202f8fffe94aa546152a53294da53a94fa542954a54e956a55e959a56295aa57a95ba57295fa596960a576967a58a961a592963fffe9668542968a5ae96ca5a696aa5b6970a5be973a5ca974a5f2975a5e2976a5de979a5ee97aa5fa97da5fe980a606983a612986a616982a62277191e615d79d5b61615554548d4f25305490517d42e5905e7269c9ffffa61e989a63a98ba65698ca63e992a642991a65a993a652998a66699ba65e99aa67299da67e9a0a6869a2a68e780a6964629dca99efffe9a4a69e9a8a6aa9ada6ae9afa6ba9b2a6b29b1a6d69b3a6c29b4a6da9b9a6de9baa70e9b8a6f29bfa6ee9c0a6f6722904a10277c9ae25f494c246c8ea22e4888215c82626143fffa6fa9c1a7129c6a7229c7a7329cba7269cda7469caa73a9d0a73e9d4a74a9d6a75e9d3a7569d8a7729d9a76e9dafffe9dfa78a9e0603a9e6a78e9e4a7769e5a79e9e8a7a69eaa7ba9eba7b69eca7be9f2ab86ae4ab8aae5ab82ae3ab9eae6aba6aeaabb2ae8a7c277e922216079e5b65615154948e4f29306490917e42e9abb648fa7cffffabae9f1abbeaeeabc6af2abd2af5abdeafcabceaf6ac06affac02afeac0aafdac12b07ac0eb06ac22b05922bfffa7e2b0da7d2b0aac3ab09ac2eb11ac3eb10ac66b18ac4ab1cac6ab13ac6eb1eac76b1fac82b22ac92b25ac9eb2aac8eb21aca6b26a7fe784923615c79d9b66615954648d8f26305890617d82e6fffe489a7da77facaeb2cacd2b3aacbab2facb6a00acd6b36acdeb39acf2b38ad02b3daceeb3eacfeb41ad0ab47ad0eb489df7fff91f29f5a7eeb46ad16b50ad2ab52ad52b49ad2eb53ad46b56ad6ab55ad5eb58ad66b5bad72b5ead12b28ac32af0ad76b61ad82b5fa7de781924216279f5b69616554d48f4f2d307490d17f42edfffea037a22783a7f2b62a806b63ad96b66ad92b67adbeb6dadc6b6cadbab76adcab70adceb74ade2b77ade6b75adeab7bfffe77c797aa02a81ea05adf6b7cadfeb81ae22b7eae26b80ae0ab8bae3ab83ae2ab90ae36b8cae3eb91ae4ab95ae5ab97ae52b98ae66b9ba81a785922e11f7a11b7461915544910f34309091418102f4fffe782a812b93a822b9cae6aba4ae7aba7ae96b9dae9ab9faeaaba8aea6babaebebacaec2bb2aecebaeaeb6bb1aed2bb59e72a09fffea0baedabb7af02bb8af0abb9af06bbbaf12bbaaf16bc3af1abc9af22bc7af32bcbaf2abcdaf3ebd0af46bceaf4abd3af52bd6a83278691ee166797db4f60fd52f487cf0f2ffc8ef177c2cfaf76164a84bfffaf56bd7af86bdcaf7ebdeaf82be2af9abe8af8ebe7af92be9af96bedafaabecafaebeeafc2bf2afcebefa83bfff8596bf9afe2bf1afeebfaaff2bfeaff6c00b00abffb012c06b006c03b01ec05b026c0bb02ac0fb032c17b036c0eb062c08b06ac19a82a789923a17979e1b68616154848e0f28306090817e02e89136756a7fbfffa836c146c66a11b056c1bb072c1db05ac1eb082c1fb08ac23b0a6c24b086c26b096c27b0aec28b0c2c2a6db6a0f9e62466fffea18a84ec32b0cec34b0c6c35b0dac37b0e2c3cb0e6c3ab102c3fb0eec46b0f6c41b112c42b11ec45b0fac4db13ec4ca84275a912a13778a9b1a60294fa47a8eda2f288ba16a829a9d56c50b13aa1afffec53b146c5fb10ec52b156c54b162c57b15ac59b172c69b16ec5db16ac61b182c5eb18ac68b1aec6a9e6ac6ca856c63fffec70b1bac6db1bec71b1cac75b1e2c74b1cec76b1dec79b1eac7bb1f6c7fb1f2c7eb212c85b21ac89b21ec88b232c8ba85e75b912e13678adb1b602d4fb47acedb2f2c8bb16ac29bb22ac8db23ffff840ec8eb242c92b24ec91b25ac94b256c9bb262c97b26aca0b266ca2b29aca3b292ca1b296ca7b7c2ca885eaca9b2b2cabb2aacaefffedf2b7c6df3b7d6cadb7d2df6b7dedfab7e6df8b7eedfdb7f2dffb83adfeb832e0fb802e09b80ee0db846cb2a872724905210477d1ae45f514c446d0ea42e5088415d0264a87ecb0b807fffb2f6cbcb2c6cbeb84acc1b85ee10b84ee14b862e15b866e1db86ee1ab872e16b87ee25b8aae2bb8a2e2da876caffffecc0b2fecc4b8c6cc3b30ae2fb8b2e29b8cae2eb8c2e33b8dee34b8d6e38b8e6e36b8eee44b91ae3fb88ee07b916e4bb906cc7a87a78791fa1617981b5061015304880f1030008f017802d0a886cc8fffee47b31acc9b922e49b936e4eb932e4ab942e4fb94ae51b94ee55b952e60b96ee57b977102b986e63c402e62fffeccfb32ee64a88acd8b9a6e65b99ae67b9a2e6bb9aae6cb9b6e73b9bae70b9fae6fc406e71c40ee77b9e7104c47310ab9f7126b9f2cd9a88279b929a17b7a19b7661995564918f36309891618182f6fffe7589dd2a27b36acc5a892ccab9fee81ba02e84ba0ae83ba16e86ba1f11dba22e89ba2ae8cba3f11ec48313cc4e313aa896799a88ffff9d76cdfb36ee8bb372e93ba36e95ba62e99ba6ee9cba7ee9eba6b170c5cae9dc4eeea1ba8b13ec48b106ba83171ba8ecdda89a77691921567929b3a60a951a4828efa2fa88da17282ba9e7aa28fffea54b2cecb6b2d6cb4b332cdeb382ce1b34ece2b3a2ce4b38ece5b39ace7b3a6cf4b3aecf7b3d6cecb3dacf8fffecf99e2aa29a8aacfeb3eecfab3f2cf1b336cb7b276c81b196c49b0b6c11afd6bd9aef6ba1ae16b69ad36b31ac56af9ba9718cba92cfda8b67a092321677a15b7561955554914f35309491518142f5a86ea30fffe788b402d01b3feea6ba9eea9baa2eabbac6eafbad6eb4baff139badeebbbaeb15abae7142c47f156c5571549e76a2cfffea14b40ed02b442ebcbadaeb8bb02ebebaf6ec5bb42ed1bb4aed3bb5b173c5daed4c5eb158bb5f13fc48f107c427157bb56d12a8ba78b91fe168798db53610d533488cf13300c8f3178c2d3fffe7b5a8aea38a8beed99e3eed8b4baedcbb6aedbbb76edebb9eedfbb82ee9bbb2eefbbb6ee1c423105c493127c42f49cfffea719e36775a8eaa3bb446ec1bbbaef2bb8eef0bbceef1bbd2ef5c432ef8bbdb18dbbdf121c49742cc57b128c5d318ec5df1c4bbe6d13a8f27b492461697a25b7961a55594924f3930a491918242f9bbeffffa8f6d16b456efabbf6efcbbfef09bc16f0bbc36f08bc0f18fc643196c647193d043192c663194d047413d0b7466a8fbfffb462d06bc3af0cbc2af0fbc46f15c43af10bc4af13bc5f12ac5e71c6c5771e0c717195d197417d193141d0c3412d203218bc52d14a8fe7a5925217d79e9b6a616954a48e8f2a306890a17e82ea9202a39fffed17b46ed19bc5af19bc62f1bbc86f24bca315bbc7f160c57f1b2c6c715cc6bf1aec5671acc6af1aac6a71a8924aa40fffed1ab4b2cb9bc96f2abca6f27bcb2f26c65ef2bc437129c71f19ac5871e4c7271adc667175c58b13dc4af10fd0531b0bd82d1ca95678c91f616c7991b4e61115344890f1430108f417902d4fffe4999d7aa33b3aaf30a906f2ebcb6f37bcbef32bcc6f41bccef34c6d31c8c6cf1cbd0cf1e6c72b44cd0bb44ad127448fffe496b476a429e7ea57bcd6ec4bd0312cbceef3dbd0ef42bd1b19cc443164bd131cdd1a31b5d27b481d1ab1d2d0cb416d12f1fcbd22cefa8de7a192920e97a1db77619d557491cf37309c917181c2f7bd17fffb47ad21bd26f47bd7af5cbd2af5dc73af68c7331cfc7871d3c7971e9c78b1e7d1af482c7f7483d0bf467d27f4a3fffef5fb47ed23bd8af61bd92f63bd9712dc446f67c5e3140c59719dc7531ffc66f1e3d2771b7d287484d1a744dd0c7415d21f1febd9ad20a95a7b6929616a7a2db7861ad55b492cf3b30ac91b182c2fbfffe7b8b426a43b42eceeb3b6d08b41ed26b416d04b4c6d22b492d2fb4b6d30b4ced35b4cad34b4e6d3cb4eed37b4ead38fffed489e3aa45b4dad3eb506d25b432cf0b33acb8b272c80b192c48b0b2c10afd2bd8aef2ba0ae12b68ad32b30ac52af8d28b204bdaad4aa9667b792a616e7a31b7b61b155c4930f3c30b091c18302fca96aa46b527fffb512a5cbb1ed4bbb0aec3bb2eecdc516f69c50f144c51f148c51b149d2eb44fd2e74b8d2834bbd353560a962a49a9cacd1fffed4db5a2f4bbdaf12ebdb6f78bdf3112c58f19ec52b1b8c80b1d1d3574bcd29744ed1b7451d0d7419d587219be5ad4ea97e75c913213978b1b1c60314fc47b0edc2f308bc16b029cb4f6a48fffea44b532d4fbd371e8c8031d0c59af6cc82b208c7ab203c87b21ad35f21bd2ff4bed2f74d6d3cf4f2d3674f0a97a9f9b542d3fc5f3fffb5931ecbdbf205c6daf7ac87721cc947562c81b235ca2726dd36b4c1d29b485d1bb452d0db41ad3d7220bde6d54a91e74190c61217845b015fc54e14744ec12ec48a11644281fffe495bdcea5bb502d67bdef20bc827234c87f201c8db238c88b237c8f74ded36323ad36f4f1d3d3564d58f566d667598a977fffb50a46ac5eef7eb5a71ebc88f207c942f7fc8ef239c9c3565c9b32a4c9bb4f7d37f4c3d29f486d1bf453d0df41bd5a7288be06d6aa9827a3924e17c79cdb63614d54348ccf23304c90317cc2e3bdf7fff9212f80be0ef95c8f3255c94f252c953240c95b257c96725ad2274f6d377258d3eb4f9d527548d51f546d517544fffefb09206f98c5f6f94c6eb241c7b7225c8fafb1c97359ac9cb568ca2b25bc9c74f8d3734c0d293488d1b3450d0d3418d5332a5bfa2d65a9ce7ba929e16b7a29b7a61a955a4928f3a30a891a18282fafffea708552cd0b352cd2be1ef82be771d5be12f99c91323fc6e71d6d3ef532d4c7530d4bf52ed4b752cd4af52ad4a7528fffe181b42aa74bd32d51b5b6f9abe1720ebed2f97ca9b59bcb07567d52b28bc9d34fdd3874c2d2a748dd1c7455d0e741dd4cf26fbe22d6cab1e7bf92a215a7a3db7c61bd55f493cf3f30bc91f183c2ffab17fffbd664aabd5ea66a8c6a75bd4ecd5bd3ef50be7af4ebe1af89be72fb2be3efb8bf32fb5bedefd0bf36fd1c086fd2fffea36a92ea77a98a432beced6bbedaf9bbf52fbbbe7ef8cbdc2f51bce2f1cbc02ee4bb22eacba42e74b962e3cb882e04d53b2dcbf3adb9ab227b992ae17f7a35b7d61b555d4934f3d30b491d18342fdfffea76b4a6d28b49ed53b54ad43b556d6eb55ad57b59ad70b5bed71b5cad73b5d2d88b61ed86b616d84b5d6d82b606d80b626db8fffea4ab5e6d58b51ed2bb436cf3b35ecbbb27ec83b19ec4bb0bec13afdebdbaefeba3ae1eb6bad3eb33ac5eafbd6732dfbf3ed8ea9e2791920e171799db57611d537489cf17301c8f7179c2d7a986a65fffea6ca9ae7a9a9a6a68a99ea79a9eea64a98ea7aa9f6a7caa02a81a9faab0aabeaaeaab6aacaaaeaaaaaa6aa8ab13fff9e4ea7fa9b6a4fa8d6a19a7f69e1a7169a9a636971a556939a476901a3968c9a2b6891a1d6859a0f6821a0167e9d677330c012dbaaac67a2925e17e79ddb67615d54748dcf27305c90717dc2e7fffedbbbeb6dbcbe82d83b6f6f54be2edd4be86fa4be8efa2be96fbcbefafbabee6fbfbf02fbdbf26fd6bf4efd5bfab020fffedc1b43ed8fb5dad5abf5efe9c01afedbf62fc1be9af8abdbaf52bcdaf1abbfaee2bb1aeaaba3ae72b95ae3ab87ae02d5472a7c016dd6ab1a7bb92b21807a39b7e61b955e4938f3e30b891e18382fe921ffffbdd5b54be46777aa12fc3be9efc2bf12febbfc2fdabfbafefbfcb007c08b023c09703dc257026c0fb075c2470906dfe498fffe7a6c1d2a51c103027c02eff3bf6efc7beaef92bddaf5abcfaf22bc1aeeabb3aeb2ba5ae7ab97ae42b89ae0ad67b2c0c24ad8aaa0a795921616d7995b5561155354894f1530148f517942d5fffefcabf6649abf72794a8d2fa8bf7efdebf76fe0bf9afecbfc6ff4c022ff7c02b009c1ef011c0f3078c1df076c24f07c92bffff9e5f096c1faa53c113024c032ff5bf8efcbbebef93bddef5bbcfef23bc1eeebbb3eeb3ba5ee7bb97ee43b89ee0bd67f2c3c2b6dc2aaca7a4927a18379f9b6e617954e48f8f2e307890e17f82eeaacffffbffed8bb636dc0c0ff041c10f22ac8a720cc89f226c977224c90b276c887275c9cf277caa7279cbef2c2cb772f8fffeab4b6fad8cc036d5bc1e72f9c253045cb7b2c4caa328cc9ef25fc90f228c83f1efc75f1bbc67f17fc59f14bc4bf113d22b2fcc2b2dd5ab367bc92b61847a41b8061c15604940f4030c0920184030092baab5ab2b00eb577013ffff00fbf971eec0431f1c7c31f3d3171f2d45f516d457514d44f512d447510d43f50ed43750cfffeab7b6fe465c1eaa83c10aff6c0a328dcab30aecbeb5a2cb1756ad52f534ccc74fcd3834c4d2a348bd1c3454d0e341cd4632e0c262dd9ab267bd92c21557a45b8161c55614944f4130c49211844301b717fffc0aa16fca3adc4c9e328fca4b291ca43295ca5f293d46756bd4d7586d5b3584d60f582d607580d5ff57ed5f757cfffe185b70ed91c5fb046c97b22bca5b2e1cbff2abcccb5a6c9eb56ed54b536d46b4fed38b4c6d2ab48cd1cb456d0eb41ed6172c7c2beddbab3a7be92ce1737a4db8361cd563494cf4330cc923184c303fffe7a7bfe673eb57efe7c057029c60f182c607180cab72aacac72aecb9f2e3cb972e4cd4f2e2cbf7334cd3f335cd3734cb763fffc11e77ac052743c1f7336c0bb2fecb9b2c6cabf294c9ff263c91f22cc8431f4c7631bcc683184c5a314cc4c3114d23b350c2c2dc8aada7a8926e18779edb6b616d54b48ecf2b306c90b17ec2ebb76b2e9c2cffffcac2d77cba3352cd3b355cd47356cd53587d62754dd53f5a0d6875bcd6975bad6e75b8d6df5b6d6d75b4ffff048b5f2d92c917260cc132b2c9f32eccccf298cb335a7d62356dd543537d46f4ffd38f4c7d2af48fd1cf457d0ef41fd6ef35cc2d2dd7ab2e7c092c61897a59b8661d95664958f4630d89261858306aaebfff9eb702bb71b02cc0befaec0b7248c91b20dd54f58bd70b5a4d6ff5bed7d75f4d7cf5f2d7c75f0d7bf5eed7b75ec9f07fffb776a85c1ff04acb27097c04b2eaccdf0b1d6f75a3d62b56fd557539d477501d3974c9d2b7491d1d7459d0f7421d7ef301c0cadc9aae27ab927e18279fdb6f617554f48fcf2f307c90f17fc2efc00f002c007fffc05e7c6ab32ffcbfeeffac07aff8c0cf016c127030c0df04cc12f082c207080c3a70e8c39f0e6c3970e4fffe7aac2d7099c216a4cc13b035c066ffdbf86fc5bea6f8dbdc6f55bce6f1dbc06ee5bb26eadba46e75b966e3db886e05d637339c3aede0ab4e7c392d613c7a55b8561d55654954f4530d49251854305fffeddec0e6ddcc3ab0edc0c72b3cb4f2cac9872c8cb3f2cecb3733ccb2f302cdc7300cd63357cdb736ccdaf36acda7368fffedcbc0eed90c20f04dcd6b33dc2df305cbbb2d0cadb29ac9fb262c92722dc8471f5c7671bdc687185c5a714dc4c7115d7e736fc3cade2ab427c292ca1707a49b8261c95624948f4230c89221848302fffea8ac07709ab5e309cc26f034ca03281d5c727dd7175ded7035dcd76f5dad7675d8d75f5d6d7575d4d74f5d2d7475d0ab5701fb77ffffc21b04fcdbb0b2cc2b338d7db0eed7075a9d63f573d55f53bd47f503d39f4cbd2bf493d1df45bd0ff423d777359c276d98aa1e77891a21577921b38609d5184820ef82fa08d817202b8aa9ea52a9baaa4aa8ffffaa86aa0aa7ea9eaa76a9caa6ea9aaa66a98aa5ea96aa56a94aa4ea92aa46a90aa3ea8eaa36a8cab46ab9fffea86a9aaa4da8caa16a7ea9dea70a9a6a62a96ea54a936a46a8fea38a8c6a2aa88ea1ca856a0ea81ea00a7e6d77f2ebc2dad59aa8a790920a1727989b5261095324888f1230088f217882d2c2e3fffc2ef0b9b64f051ca7309ed6af264d71f299d7eb616d7875f8d84f612d847610d83f60ed83760cd82f60ad827608ffff03ab6530a0c213056cdc30bccc1b33ad7df5e2d71b5aad63b572d55b53ad47b502d39b4cad2bb492d1db45ad0fb422d8532d2c3b2de3ab3e7c592e21867a61b8861e15684960f4830e09281860308fffe175b65ed95c06e792c9972b7d78f615d85f2b4d93f64ed86b64cd92f64ad927648d91f646d917644d90f642d90764085d3fff9f22d96c3bede1cdcf303cad7619d7f75e5d70f5add647575d56753dd487505d3a74cdd2c7495d1e745dd107425d93733bc226dcaaaf67af927618d7a09b72617d5524908f32308891218082f2ffff307c156a88cae330bd72730dd947601d877308d94b6bedaf76bcdaef6badae76b8dadf6b6dad76b4dacf6b2dac76b0ab4b0f1cae7fffcbc32d4cd7b653ccfb623d7fb5ebd73f5b3d65f57bd57f543d49f50bd3bf4d3d2df49bd1ff463d11f42bdb07376c28ad99aa2677991a61587925b3960a55194824ef92fa48d917242b9d81ffffab62d5cc14ed5ed9572d5d7ff65bd9b72d1d9af66ad9a7668d99f666d997664d98f662d987660d97f65ed97765cfffeabbb5876c0c2eadc7cddf650ccff618d7f35e0d7135a8d633570d553538d473500d3934c8d2b3490d1d3458d0f3420d9b335bc3d2de4ab527c492d21887a51b8461d15644950f4430d09241850304fffe4b6aa97018b58f0bdca7730cca6f326cc97324cc8f322cc87320cc7f31ecc7731ccc6f31acc67318cc5f316cc57314fffe4a2aaff09fb5eb372cd87342c2ff30fcbc72d7caef29fca0f267c92f22fc84f1f7c76f1bfc68f187c5af14fc4cf117daff327c3c2de5ab5a7c992e618a7a65b8961e55694964f4930e49291864309b6dffffb516db4b6cedb2b6c6db0b6bedaeb6b6dacb6aedaab6a6da8b69eda6b696da4b68eda2b686da0b67ed9eb676d9cb79adcffffed9ab5eed62b51ad2ab43acf2b35acbab27ac82b19ac4ab0bac12afdabdaaefaba2ae1ab6aad3ab32ac5aafad9bb375c2fadb6aa9a796921a1767999b5661195364898f1630188f617982d6d8fe7b2b6d7309c30ffffd8e7328d86f636d8d7634d8cf632d8c7630d8bf62ed8b762cd8af62ad8a7628d89f626d897624fffe7aeb7376c2c307374d9c3654cca761cd8035e4d7235acd643574d56353cd483504d3a34ccd2c3494d1e345cd103424d8df344c3d6de8ab6a7ca92ea13a7a69b8a61e956a4968f4a30e892a186830ad9c7378c297fffccaf35fda37638d9bf68ada27688da1f686da17684da0f682da07680d9ff67ed9f767cd9ef67ad9e7678ffff0a3cbb76c3cd0335dd9cb656d8eb61ed80b5e6d72b5aed64b576d56b53ed48b506d3ab4ced2cb496d1eb45ed10b426da33379c3cede9ab727cc92f218e7a71b8c61f156c4970f4c30f092c187030c618b0c6c317fffcbcf0c7cdeb3d0cbbf3cecf373cccf2f3cacf273c8cf1f3c6cf173c4cf0f3c2cf073c0ceff3becef73bcc3dbfffc141828c22337bcd83341ccb3310cbd32d8caf32a0ca13268c933230c8531f8c7731c0c693188c5b3150c4d3118db133d4c302dccaaf27ac927218b79f1b6c617154c48f0f2c307090c17f02ecdb1adceffff363c29f6e2db176e0db7f6dedb776dcdb6f6dadb676d8db5f6d6db576d4db4f6d2db476d0db3f6cedb376ccb7b3fffcd236c8c3e368ed9d3658d8f3620d8135e8d7335b0d653578d573540d493508d3b34d0d2d3498d1f3460d113428db8737cc292dd1ab067b1928618c7a05b7161855514904f31308491118042f1fffeac2b74b364cf4f057cf473eccf3f3eacfa73e8cf9f3e6cf973e4cf8f3e2cf873e0cf7f3decf773dccf6f3dacf673d8ab67fffcf4b0a1b5f737dcd8b346ccab30ecbcb2d6caeb29eca0b266c92b22ec84b1f6c76b1bec68b186c5ab14ec4cb116db9f3eec21edd3ab0e7b3928e1917a0db73618d553490cf33308c913180c2f3fffe12284f61ac863e1aa86a61a8864a1a686961a4868e1a286861a0867e19e867619c866e19a8666198865e1968656194fffe19385de15984ee123841e0eb833e0b3825e07b817e043809e00b7fbdfd37eddf9b7dfdf637d1df2b7c3def37b5debbd9df37ec3e6deaab7e7cf92fe1af7a7db8f61fd56f497cf4f30fc92f187c30fda4f08ecdff6acffff6aadaa76a8da2f6a6da976a4da8f6a2da876a0da7f69eda7769cda6f69ada67698da5f696da57694ffff345db8f6c7c22f68fd9cf657d8ef61fd80f5e7d72f5afd64f577d56f53fd48f507d3af4cfd2cf497d1ef45fd10f427daaf3edc3eedebab6e7cb92ee1ab7a6db8b61ed56b496cf4b30ec92b186c30bdc0f343ffff6e4dbff6fedbf76fcda9f6fadbe76f8dbdf6f6dbd76f4dbcf6f2dbc76f0dbbf6eedbb76ecdbaf6eadba76e8ffff3efdb976c9dab7691d9d7659d8f7621d8175e9d7375b1d657579d577541d497509d3b74d1d2d7499d1f7461d117429dc07347c3f6dedab767cd92f61ad7a75b8d61f556d4974f4d30f492d187430dc38f0e2c387fffc37eabec3770dcc36f0dac3670d8c35f0d6c3570d4c34f0d2c3470d0c33f0cec3370ccc32f0cac3270c8c3ebfffc30b0a6c22aa4ec14b036c06affebf8afc6beaaf8ebdcaf56bceaf1ebc0aee6bb2aeaeba4ae76b96ae3eb88ae06dc033f0c37add0ab027b092821907a01b7061815504900f30308091018002f0c1cf072c1c7fffc1bf06ec1b706cc1af06ac1a7068c19f066c197064c18f062c187060c17f05ec17705cc16f05ac167058c3f30e0c3130a8c233fffc153038c073000bf92fc8beb2f90bdd2f58bcf2f20bc12ee8bb32eb0ba52e78b972e40b892e08da43380c1c2d60a94274090c21207841b005fc14e04740ec02ec08a01640280fffed7ec23739cce6f39ace67398ce5f396ce57394ce4f392ce47390ce3f38ece3738cce2f38ace27388ce1f386ce17384b7bf3f1cf570a9ffff381cd97349ccb7311cbd72d9caf72a1ca17269c937231c8571f9c7771c1c697189c5b7151c4d7119dabf39dc23ed7fa9be75f913e13f78bdb1f603d4ff47bcedf2f3c8bf16bc29fc3fffffd03740cd02f40ad027408cfaf406d017404d00f402d007400cfff3fecff73fccfef3facfe73f8cfdf3f6cfd73f4ffff3f2cf5b0aace7b382cd9b34accbb312cbdb2dacafb2a2ca1b26ac93b232c85b1fac77b1c2c69b18ac5bb152c4db11adbef407c3dede7ab5e7c792de1a77a5db8761dd567495cf4730dc927185c307dc7ffffdc7771cdc6f71adc67718dc5f716dc57714dc4f712dc47710dc3f70edc3770cdc2f70adc27708dc1f706dc17704ffff702db9b6cadabb692d9db65ad8fb622d81b5ead73b5b2d65b57ad57b542d49b50ad3bb4d2d2db49ad1fb462d11b42adc7b40ec3fadeeab7a7ce92fa1ae7a79b8e61f956e4978f4e30f892e187830effff3bacee73b8cedf3b6ced73b4cecf3b2cec73b0cebf3aeceb73acceaf3aacea73a8ce9f3a6ce973a4ce8f3a2ce873a0d03f3f3cf5ffffce7f383cd9f34bccbf313cbdf2dbcaff2a3ca1f26bc93f233c85f1fbc77f1c3c69f18bc5bf153c4df11bdb2f3bbc2aed9baa2e77b91ae15b792db3b60ad51b482cefb2fac8db172c2bb
open Friedland.Binary.PivotSteps
def mask := geometric 14112 14504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n113 := eval% (catRows 14112 (row 18 28 28 P) 113 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n113eq : catRows 14112 (row 18 28 28 P) 113 0 = block0n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block113n113 := eval% (catRows 14112 (row 18 28 28 P) 113 113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block113n113eq : catRows 14112 (row 18 28 28 P) 113 113 = block113n113 := by decide +kernel
def block0n226 := block0n113 + (block113n113 <<< 1594656)
theorem block0n226eq : catRows 14112 (row 18 28 28 P) 226 0 = block0n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 0 block0n113 block113n113 block0n113eq block113n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block226n113 := eval% (catRows 14112 (row 18 28 28 P) 113 226)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block226n113eq : catRows 14112 (row 18 28 28 P) 113 226 = block226n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block339n114 := eval% (catRows 14112 (row 18 28 28 P) 114 339)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block339n114eq : catRows 14112 (row 18 28 28 P) 114 339 = block339n114 := by decide +kernel
def block226n227 := block226n113 + (block339n114 <<< 1594656)
theorem block226n227eq : catRows 14112 (row 18 28 28 P) 227 226 = block226n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 226 block226n113 block339n114 block226n113eq block339n114eq
def block0n453 := block0n226 + (block226n227 <<< 3189312)
theorem block0n453eq : catRows 14112 (row 18 28 28 P) 453 0 = block0n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 0 block0n226 block226n227 block0n226eq block226n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block453n113 := eval% (catRows 14112 (row 18 28 28 P) 113 453)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block453n113eq : catRows 14112 (row 18 28 28 P) 113 453 = block453n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block566n113 := eval% (catRows 14112 (row 18 28 28 P) 113 566)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block566n113eq : catRows 14112 (row 18 28 28 P) 113 566 = block566n113 := by decide +kernel
def block453n226 := block453n113 + (block566n113 <<< 1594656)
theorem block453n226eq : catRows 14112 (row 18 28 28 P) 226 453 = block453n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 453 block453n113 block566n113 block453n113eq block566n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block679n113 := eval% (catRows 14112 (row 18 28 28 P) 113 679)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block679n113eq : catRows 14112 (row 18 28 28 P) 113 679 = block679n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block792n114 := eval% (catRows 14112 (row 18 28 28 P) 114 792)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block792n114eq : catRows 14112 (row 18 28 28 P) 114 792 = block792n114 := by decide +kernel
def block679n227 := block679n113 + (block792n114 <<< 1594656)
theorem block679n227eq : catRows 14112 (row 18 28 28 P) 227 679 = block679n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 679 block679n113 block792n114 block679n113eq block792n114eq
def block453n453 := block453n226 + (block679n227 <<< 3189312)
theorem block453n453eq : catRows 14112 (row 18 28 28 P) 453 453 = block453n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 453 block453n226 block679n227 block453n226eq block679n227eq
def block0n906 := block0n453 + (block453n453 <<< 6392736)
theorem block0n906eq : catRows 14112 (row 18 28 28 P) 906 0 = block0n906 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 453 0 block0n453 block453n453 block0n453eq block453n453eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block906n113 := eval% (catRows 14112 (row 18 28 28 P) 113 906)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block906n113eq : catRows 14112 (row 18 28 28 P) 113 906 = block906n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1019n113 := eval% (catRows 14112 (row 18 28 28 P) 113 1019)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1019n113eq : catRows 14112 (row 18 28 28 P) 113 1019 = block1019n113 := by decide +kernel
def block906n226 := block906n113 + (block1019n113 <<< 1594656)
theorem block906n226eq : catRows 14112 (row 18 28 28 P) 226 906 = block906n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 906 block906n113 block1019n113 block906n113eq block1019n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1132n113 := eval% (catRows 14112 (row 18 28 28 P) 113 1132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1132n113eq : catRows 14112 (row 18 28 28 P) 113 1132 = block1132n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1245n114 := eval% (catRows 14112 (row 18 28 28 P) 114 1245)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1245n114eq : catRows 14112 (row 18 28 28 P) 114 1245 = block1245n114 := by decide +kernel
def block1132n227 := block1132n113 + (block1245n114 <<< 1594656)
theorem block1132n227eq : catRows 14112 (row 18 28 28 P) 227 1132 = block1132n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 1132 block1132n113 block1245n114 block1132n113eq block1245n114eq
def block906n453 := block906n226 + (block1132n227 <<< 3189312)
theorem block906n453eq : catRows 14112 (row 18 28 28 P) 453 906 = block906n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 906 block906n226 block1132n227 block906n226eq block1132n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1359n113 := eval% (catRows 14112 (row 18 28 28 P) 113 1359)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1359n113eq : catRows 14112 (row 18 28 28 P) 113 1359 = block1359n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1472n114 := eval% (catRows 14112 (row 18 28 28 P) 114 1472)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1472n114eq : catRows 14112 (row 18 28 28 P) 114 1472 = block1472n114 := by decide +kernel
def block1359n227 := block1359n113 + (block1472n114 <<< 1594656)
theorem block1359n227eq : catRows 14112 (row 18 28 28 P) 227 1359 = block1359n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 1359 block1359n113 block1472n114 block1359n113eq block1472n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1586n113 := eval% (catRows 14112 (row 18 28 28 P) 113 1586)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1586n113eq : catRows 14112 (row 18 28 28 P) 113 1586 = block1586n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1699n114 := eval% (catRows 14112 (row 18 28 28 P) 114 1699)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1699n114eq : catRows 14112 (row 18 28 28 P) 114 1699 = block1699n114 := by decide +kernel
def block1586n227 := block1586n113 + (block1699n114 <<< 1594656)
theorem block1586n227eq : catRows 14112 (row 18 28 28 P) 227 1586 = block1586n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 1586 block1586n113 block1699n114 block1586n113eq block1699n114eq
def block1359n454 := block1359n227 + (block1586n227 <<< 3203424)
theorem block1359n454eq : catRows 14112 (row 18 28 28 P) 454 1359 = block1359n454 :=
  PivotSteps.join 14112 (row 18 28 28 P) 227 227 1359 block1359n227 block1586n227 block1359n227eq block1586n227eq
def block906n907 := block906n453 + (block1359n454 <<< 6392736)
theorem block906n907eq : catRows 14112 (row 18 28 28 P) 907 906 = block906n907 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 454 906 block906n453 block1359n454 block906n453eq block1359n454eq
def block0n1813 := block0n906 + (block906n907 <<< 12785472)
theorem block0n1813eq : catRows 14112 (row 18 28 28 P) 1813 0 = block0n1813 :=
  PivotSteps.join 14112 (row 18 28 28 P) 906 907 0 block0n906 block906n907 block0n906eq block906n907eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1813n113 := eval% (catRows 14112 (row 18 28 28 P) 113 1813)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1813n113eq : catRows 14112 (row 18 28 28 P) 113 1813 = block1813n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1926n113 := eval% (catRows 14112 (row 18 28 28 P) 113 1926)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1926n113eq : catRows 14112 (row 18 28 28 P) 113 1926 = block1926n113 := by decide +kernel
def block1813n226 := block1813n113 + (block1926n113 <<< 1594656)
theorem block1813n226eq : catRows 14112 (row 18 28 28 P) 226 1813 = block1813n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 1813 block1813n113 block1926n113 block1813n113eq block1926n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2039n113 := eval% (catRows 14112 (row 18 28 28 P) 113 2039)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2039n113eq : catRows 14112 (row 18 28 28 P) 113 2039 = block2039n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2152n114 := eval% (catRows 14112 (row 18 28 28 P) 114 2152)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2152n114eq : catRows 14112 (row 18 28 28 P) 114 2152 = block2152n114 := by decide +kernel
def block2039n227 := block2039n113 + (block2152n114 <<< 1594656)
theorem block2039n227eq : catRows 14112 (row 18 28 28 P) 227 2039 = block2039n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 2039 block2039n113 block2152n114 block2039n113eq block2152n114eq
def block1813n453 := block1813n226 + (block2039n227 <<< 3189312)
theorem block1813n453eq : catRows 14112 (row 18 28 28 P) 453 1813 = block1813n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 1813 block1813n226 block2039n227 block1813n226eq block2039n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2266n113 := eval% (catRows 14112 (row 18 28 28 P) 113 2266)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2266n113eq : catRows 14112 (row 18 28 28 P) 113 2266 = block2266n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2379n113 := eval% (catRows 14112 (row 18 28 28 P) 113 2379)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2379n113eq : catRows 14112 (row 18 28 28 P) 113 2379 = block2379n113 := by decide +kernel
def block2266n226 := block2266n113 + (block2379n113 <<< 1594656)
theorem block2266n226eq : catRows 14112 (row 18 28 28 P) 226 2266 = block2266n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 2266 block2266n113 block2379n113 block2266n113eq block2379n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2492n113 := eval% (catRows 14112 (row 18 28 28 P) 113 2492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2492n113eq : catRows 14112 (row 18 28 28 P) 113 2492 = block2492n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2605n114 := eval% (catRows 14112 (row 18 28 28 P) 114 2605)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2605n114eq : catRows 14112 (row 18 28 28 P) 114 2605 = block2605n114 := by decide +kernel
def block2492n227 := block2492n113 + (block2605n114 <<< 1594656)
theorem block2492n227eq : catRows 14112 (row 18 28 28 P) 227 2492 = block2492n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 2492 block2492n113 block2605n114 block2492n113eq block2605n114eq
def block2266n453 := block2266n226 + (block2492n227 <<< 3189312)
theorem block2266n453eq : catRows 14112 (row 18 28 28 P) 453 2266 = block2266n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 2266 block2266n226 block2492n227 block2266n226eq block2492n227eq
def block1813n906 := block1813n453 + (block2266n453 <<< 6392736)
theorem block1813n906eq : catRows 14112 (row 18 28 28 P) 906 1813 = block1813n906 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 453 1813 block1813n453 block2266n453 block1813n453eq block2266n453eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2719n113 := eval% (catRows 14112 (row 18 28 28 P) 113 2719)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2719n113eq : catRows 14112 (row 18 28 28 P) 113 2719 = block2719n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2832n113 := eval% (catRows 14112 (row 18 28 28 P) 113 2832)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2832n113eq : catRows 14112 (row 18 28 28 P) 113 2832 = block2832n113 := by decide +kernel
def block2719n226 := block2719n113 + (block2832n113 <<< 1594656)
theorem block2719n226eq : catRows 14112 (row 18 28 28 P) 226 2719 = block2719n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 2719 block2719n113 block2832n113 block2719n113eq block2832n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2945n113 := eval% (catRows 14112 (row 18 28 28 P) 113 2945)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2945n113eq : catRows 14112 (row 18 28 28 P) 113 2945 = block2945n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3058n114 := eval% (catRows 14112 (row 18 28 28 P) 114 3058)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3058n114eq : catRows 14112 (row 18 28 28 P) 114 3058 = block3058n114 := by decide +kernel
def block2945n227 := block2945n113 + (block3058n114 <<< 1594656)
theorem block2945n227eq : catRows 14112 (row 18 28 28 P) 227 2945 = block2945n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 2945 block2945n113 block3058n114 block2945n113eq block3058n114eq
def block2719n453 := block2719n226 + (block2945n227 <<< 3189312)
theorem block2719n453eq : catRows 14112 (row 18 28 28 P) 453 2719 = block2719n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 2719 block2719n226 block2945n227 block2719n226eq block2945n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3172n113 := eval% (catRows 14112 (row 18 28 28 P) 113 3172)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3172n113eq : catRows 14112 (row 18 28 28 P) 113 3172 = block3172n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3285n114 := eval% (catRows 14112 (row 18 28 28 P) 114 3285)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3285n114eq : catRows 14112 (row 18 28 28 P) 114 3285 = block3285n114 := by decide +kernel
def block3172n227 := block3172n113 + (block3285n114 <<< 1594656)
theorem block3172n227eq : catRows 14112 (row 18 28 28 P) 227 3172 = block3172n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 3172 block3172n113 block3285n114 block3172n113eq block3285n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3399n113 := eval% (catRows 14112 (row 18 28 28 P) 113 3399)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3399n113eq : catRows 14112 (row 18 28 28 P) 113 3399 = block3399n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3512n114 := eval% (catRows 14112 (row 18 28 28 P) 114 3512)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3512n114eq : catRows 14112 (row 18 28 28 P) 114 3512 = block3512n114 := by decide +kernel
def block3399n227 := block3399n113 + (block3512n114 <<< 1594656)
theorem block3399n227eq : catRows 14112 (row 18 28 28 P) 227 3399 = block3399n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 3399 block3399n113 block3512n114 block3399n113eq block3512n114eq
def block3172n454 := block3172n227 + (block3399n227 <<< 3203424)
theorem block3172n454eq : catRows 14112 (row 18 28 28 P) 454 3172 = block3172n454 :=
  PivotSteps.join 14112 (row 18 28 28 P) 227 227 3172 block3172n227 block3399n227 block3172n227eq block3399n227eq
def block2719n907 := block2719n453 + (block3172n454 <<< 6392736)
theorem block2719n907eq : catRows 14112 (row 18 28 28 P) 907 2719 = block2719n907 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 454 2719 block2719n453 block3172n454 block2719n453eq block3172n454eq
def block1813n1813 := block1813n906 + (block2719n907 <<< 12785472)
theorem block1813n1813eq : catRows 14112 (row 18 28 28 P) 1813 1813 = block1813n1813 :=
  PivotSteps.join 14112 (row 18 28 28 P) 906 907 1813 block1813n906 block2719n907 block1813n906eq block2719n907eq
def block0n3626 := block0n1813 + (block1813n1813 <<< 25585056)
theorem block0n3626eq : catRows 14112 (row 18 28 28 P) 3626 0 = block0n3626 :=
  PivotSteps.join 14112 (row 18 28 28 P) 1813 1813 0 block0n1813 block1813n1813 block0n1813eq block1813n1813eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3626n113 := eval% (catRows 14112 (row 18 28 28 P) 113 3626)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3626n113eq : catRows 14112 (row 18 28 28 P) 113 3626 = block3626n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3739n113 := eval% (catRows 14112 (row 18 28 28 P) 113 3739)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3739n113eq : catRows 14112 (row 18 28 28 P) 113 3739 = block3739n113 := by decide +kernel
def block3626n226 := block3626n113 + (block3739n113 <<< 1594656)
theorem block3626n226eq : catRows 14112 (row 18 28 28 P) 226 3626 = block3626n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 3626 block3626n113 block3739n113 block3626n113eq block3739n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3852n113 := eval% (catRows 14112 (row 18 28 28 P) 113 3852)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3852n113eq : catRows 14112 (row 18 28 28 P) 113 3852 = block3852n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3965n114 := eval% (catRows 14112 (row 18 28 28 P) 114 3965)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3965n114eq : catRows 14112 (row 18 28 28 P) 114 3965 = block3965n114 := by decide +kernel
def block3852n227 := block3852n113 + (block3965n114 <<< 1594656)
theorem block3852n227eq : catRows 14112 (row 18 28 28 P) 227 3852 = block3852n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 3852 block3852n113 block3965n114 block3852n113eq block3965n114eq
def block3626n453 := block3626n226 + (block3852n227 <<< 3189312)
theorem block3626n453eq : catRows 14112 (row 18 28 28 P) 453 3626 = block3626n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 3626 block3626n226 block3852n227 block3626n226eq block3852n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4079n113 := eval% (catRows 14112 (row 18 28 28 P) 113 4079)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4079n113eq : catRows 14112 (row 18 28 28 P) 113 4079 = block4079n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4192n113 := eval% (catRows 14112 (row 18 28 28 P) 113 4192)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4192n113eq : catRows 14112 (row 18 28 28 P) 113 4192 = block4192n113 := by decide +kernel
def block4079n226 := block4079n113 + (block4192n113 <<< 1594656)
theorem block4079n226eq : catRows 14112 (row 18 28 28 P) 226 4079 = block4079n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 4079 block4079n113 block4192n113 block4079n113eq block4192n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4305n113 := eval% (catRows 14112 (row 18 28 28 P) 113 4305)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4305n113eq : catRows 14112 (row 18 28 28 P) 113 4305 = block4305n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4418n114 := eval% (catRows 14112 (row 18 28 28 P) 114 4418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4418n114eq : catRows 14112 (row 18 28 28 P) 114 4418 = block4418n114 := by decide +kernel
def block4305n227 := block4305n113 + (block4418n114 <<< 1594656)
theorem block4305n227eq : catRows 14112 (row 18 28 28 P) 227 4305 = block4305n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 4305 block4305n113 block4418n114 block4305n113eq block4418n114eq
def block4079n453 := block4079n226 + (block4305n227 <<< 3189312)
theorem block4079n453eq : catRows 14112 (row 18 28 28 P) 453 4079 = block4079n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 4079 block4079n226 block4305n227 block4079n226eq block4305n227eq
def block3626n906 := block3626n453 + (block4079n453 <<< 6392736)
theorem block3626n906eq : catRows 14112 (row 18 28 28 P) 906 3626 = block3626n906 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 453 3626 block3626n453 block4079n453 block3626n453eq block4079n453eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4532n113 := eval% (catRows 14112 (row 18 28 28 P) 113 4532)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4532n113eq : catRows 14112 (row 18 28 28 P) 113 4532 = block4532n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4645n113 := eval% (catRows 14112 (row 18 28 28 P) 113 4645)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4645n113eq : catRows 14112 (row 18 28 28 P) 113 4645 = block4645n113 := by decide +kernel
def block4532n226 := block4532n113 + (block4645n113 <<< 1594656)
theorem block4532n226eq : catRows 14112 (row 18 28 28 P) 226 4532 = block4532n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 4532 block4532n113 block4645n113 block4532n113eq block4645n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4758n113 := eval% (catRows 14112 (row 18 28 28 P) 113 4758)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4758n113eq : catRows 14112 (row 18 28 28 P) 113 4758 = block4758n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4871n114 := eval% (catRows 14112 (row 18 28 28 P) 114 4871)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4871n114eq : catRows 14112 (row 18 28 28 P) 114 4871 = block4871n114 := by decide +kernel
def block4758n227 := block4758n113 + (block4871n114 <<< 1594656)
theorem block4758n227eq : catRows 14112 (row 18 28 28 P) 227 4758 = block4758n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 4758 block4758n113 block4871n114 block4758n113eq block4871n114eq
def block4532n453 := block4532n226 + (block4758n227 <<< 3189312)
theorem block4532n453eq : catRows 14112 (row 18 28 28 P) 453 4532 = block4532n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 4532 block4532n226 block4758n227 block4532n226eq block4758n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4985n113 := eval% (catRows 14112 (row 18 28 28 P) 113 4985)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4985n113eq : catRows 14112 (row 18 28 28 P) 113 4985 = block4985n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5098n114 := eval% (catRows 14112 (row 18 28 28 P) 114 5098)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5098n114eq : catRows 14112 (row 18 28 28 P) 114 5098 = block5098n114 := by decide +kernel
def block4985n227 := block4985n113 + (block5098n114 <<< 1594656)
theorem block4985n227eq : catRows 14112 (row 18 28 28 P) 227 4985 = block4985n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 4985 block4985n113 block5098n114 block4985n113eq block5098n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5212n113 := eval% (catRows 14112 (row 18 28 28 P) 113 5212)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5212n113eq : catRows 14112 (row 18 28 28 P) 113 5212 = block5212n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5325n114 := eval% (catRows 14112 (row 18 28 28 P) 114 5325)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5325n114eq : catRows 14112 (row 18 28 28 P) 114 5325 = block5325n114 := by decide +kernel
def block5212n227 := block5212n113 + (block5325n114 <<< 1594656)
theorem block5212n227eq : catRows 14112 (row 18 28 28 P) 227 5212 = block5212n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 5212 block5212n113 block5325n114 block5212n113eq block5325n114eq
def block4985n454 := block4985n227 + (block5212n227 <<< 3203424)
theorem block4985n454eq : catRows 14112 (row 18 28 28 P) 454 4985 = block4985n454 :=
  PivotSteps.join 14112 (row 18 28 28 P) 227 227 4985 block4985n227 block5212n227 block4985n227eq block5212n227eq
def block4532n907 := block4532n453 + (block4985n454 <<< 6392736)
theorem block4532n907eq : catRows 14112 (row 18 28 28 P) 907 4532 = block4532n907 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 454 4532 block4532n453 block4985n454 block4532n453eq block4985n454eq
def block3626n1813 := block3626n906 + (block4532n907 <<< 12785472)
theorem block3626n1813eq : catRows 14112 (row 18 28 28 P) 1813 3626 = block3626n1813 :=
  PivotSteps.join 14112 (row 18 28 28 P) 906 907 3626 block3626n906 block4532n907 block3626n906eq block4532n907eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5439n113 := eval% (catRows 14112 (row 18 28 28 P) 113 5439)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5439n113eq : catRows 14112 (row 18 28 28 P) 113 5439 = block5439n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5552n113 := eval% (catRows 14112 (row 18 28 28 P) 113 5552)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5552n113eq : catRows 14112 (row 18 28 28 P) 113 5552 = block5552n113 := by decide +kernel
def block5439n226 := block5439n113 + (block5552n113 <<< 1594656)
theorem block5439n226eq : catRows 14112 (row 18 28 28 P) 226 5439 = block5439n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 5439 block5439n113 block5552n113 block5439n113eq block5552n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5665n113 := eval% (catRows 14112 (row 18 28 28 P) 113 5665)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5665n113eq : catRows 14112 (row 18 28 28 P) 113 5665 = block5665n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5778n114 := eval% (catRows 14112 (row 18 28 28 P) 114 5778)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5778n114eq : catRows 14112 (row 18 28 28 P) 114 5778 = block5778n114 := by decide +kernel
def block5665n227 := block5665n113 + (block5778n114 <<< 1594656)
theorem block5665n227eq : catRows 14112 (row 18 28 28 P) 227 5665 = block5665n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 5665 block5665n113 block5778n114 block5665n113eq block5778n114eq
def block5439n453 := block5439n226 + (block5665n227 <<< 3189312)
theorem block5439n453eq : catRows 14112 (row 18 28 28 P) 453 5439 = block5439n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 5439 block5439n226 block5665n227 block5439n226eq block5665n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5892n113 := eval% (catRows 14112 (row 18 28 28 P) 113 5892)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5892n113eq : catRows 14112 (row 18 28 28 P) 113 5892 = block5892n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6005n113 := eval% (catRows 14112 (row 18 28 28 P) 113 6005)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6005n113eq : catRows 14112 (row 18 28 28 P) 113 6005 = block6005n113 := by decide +kernel
def block5892n226 := block5892n113 + (block6005n113 <<< 1594656)
theorem block5892n226eq : catRows 14112 (row 18 28 28 P) 226 5892 = block5892n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 5892 block5892n113 block6005n113 block5892n113eq block6005n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6118n113 := eval% (catRows 14112 (row 18 28 28 P) 113 6118)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6118n113eq : catRows 14112 (row 18 28 28 P) 113 6118 = block6118n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6231n114 := eval% (catRows 14112 (row 18 28 28 P) 114 6231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6231n114eq : catRows 14112 (row 18 28 28 P) 114 6231 = block6231n114 := by decide +kernel
def block6118n227 := block6118n113 + (block6231n114 <<< 1594656)
theorem block6118n227eq : catRows 14112 (row 18 28 28 P) 227 6118 = block6118n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 6118 block6118n113 block6231n114 block6118n113eq block6231n114eq
def block5892n453 := block5892n226 + (block6118n227 <<< 3189312)
theorem block5892n453eq : catRows 14112 (row 18 28 28 P) 453 5892 = block5892n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 5892 block5892n226 block6118n227 block5892n226eq block6118n227eq
def block5439n906 := block5439n453 + (block5892n453 <<< 6392736)
theorem block5439n906eq : catRows 14112 (row 18 28 28 P) 906 5439 = block5439n906 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 453 5439 block5439n453 block5892n453 block5439n453eq block5892n453eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6345n113 := eval% (catRows 14112 (row 18 28 28 P) 113 6345)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6345n113eq : catRows 14112 (row 18 28 28 P) 113 6345 = block6345n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6458n113 := eval% (catRows 14112 (row 18 28 28 P) 113 6458)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6458n113eq : catRows 14112 (row 18 28 28 P) 113 6458 = block6458n113 := by decide +kernel
def block6345n226 := block6345n113 + (block6458n113 <<< 1594656)
theorem block6345n226eq : catRows 14112 (row 18 28 28 P) 226 6345 = block6345n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 6345 block6345n113 block6458n113 block6345n113eq block6458n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6571n113 := eval% (catRows 14112 (row 18 28 28 P) 113 6571)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6571n113eq : catRows 14112 (row 18 28 28 P) 113 6571 = block6571n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6684n114 := eval% (catRows 14112 (row 18 28 28 P) 114 6684)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6684n114eq : catRows 14112 (row 18 28 28 P) 114 6684 = block6684n114 := by decide +kernel
def block6571n227 := block6571n113 + (block6684n114 <<< 1594656)
theorem block6571n227eq : catRows 14112 (row 18 28 28 P) 227 6571 = block6571n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 6571 block6571n113 block6684n114 block6571n113eq block6684n114eq
def block6345n453 := block6345n226 + (block6571n227 <<< 3189312)
theorem block6345n453eq : catRows 14112 (row 18 28 28 P) 453 6345 = block6345n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 6345 block6345n226 block6571n227 block6345n226eq block6571n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6798n113 := eval% (catRows 14112 (row 18 28 28 P) 113 6798)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6798n113eq : catRows 14112 (row 18 28 28 P) 113 6798 = block6798n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6911n114 := eval% (catRows 14112 (row 18 28 28 P) 114 6911)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6911n114eq : catRows 14112 (row 18 28 28 P) 114 6911 = block6911n114 := by decide +kernel
def block6798n227 := block6798n113 + (block6911n114 <<< 1594656)
theorem block6798n227eq : catRows 14112 (row 18 28 28 P) 227 6798 = block6798n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 6798 block6798n113 block6911n114 block6798n113eq block6911n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7025n113 := eval% (catRows 14112 (row 18 28 28 P) 113 7025)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7025n113eq : catRows 14112 (row 18 28 28 P) 113 7025 = block7025n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7138n114 := eval% (catRows 14112 (row 18 28 28 P) 114 7138)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7138n114eq : catRows 14112 (row 18 28 28 P) 114 7138 = block7138n114 := by decide +kernel
def block7025n227 := block7025n113 + (block7138n114 <<< 1594656)
theorem block7025n227eq : catRows 14112 (row 18 28 28 P) 227 7025 = block7025n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 7025 block7025n113 block7138n114 block7025n113eq block7138n114eq
def block6798n454 := block6798n227 + (block7025n227 <<< 3203424)
theorem block6798n454eq : catRows 14112 (row 18 28 28 P) 454 6798 = block6798n454 :=
  PivotSteps.join 14112 (row 18 28 28 P) 227 227 6798 block6798n227 block7025n227 block6798n227eq block7025n227eq
def block6345n907 := block6345n453 + (block6798n454 <<< 6392736)
theorem block6345n907eq : catRows 14112 (row 18 28 28 P) 907 6345 = block6345n907 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 454 6345 block6345n453 block6798n454 block6345n453eq block6798n454eq
def block5439n1813 := block5439n906 + (block6345n907 <<< 12785472)
theorem block5439n1813eq : catRows 14112 (row 18 28 28 P) 1813 5439 = block5439n1813 :=
  PivotSteps.join 14112 (row 18 28 28 P) 906 907 5439 block5439n906 block6345n907 block5439n906eq block6345n907eq
def block3626n3626 := block3626n1813 + (block5439n1813 <<< 25585056)
theorem block3626n3626eq : catRows 14112 (row 18 28 28 P) 3626 3626 = block3626n3626 :=
  PivotSteps.join 14112 (row 18 28 28 P) 1813 1813 3626 block3626n1813 block5439n1813 block3626n1813eq block5439n1813eq
def block0n7252 := block0n3626 + (block3626n3626 <<< 51170112)
theorem block0n7252eq : catRows 14112 (row 18 28 28 P) 7252 0 = block0n7252 :=
  PivotSteps.join 14112 (row 18 28 28 P) 3626 3626 0 block0n3626 block3626n3626 block0n3626eq block3626n3626eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7252n113 := eval% (catRows 14112 (row 18 28 28 P) 113 7252)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7252n113eq : catRows 14112 (row 18 28 28 P) 113 7252 = block7252n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7365n113 := eval% (catRows 14112 (row 18 28 28 P) 113 7365)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7365n113eq : catRows 14112 (row 18 28 28 P) 113 7365 = block7365n113 := by decide +kernel
def block7252n226 := block7252n113 + (block7365n113 <<< 1594656)
theorem block7252n226eq : catRows 14112 (row 18 28 28 P) 226 7252 = block7252n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 7252 block7252n113 block7365n113 block7252n113eq block7365n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7478n113 := eval% (catRows 14112 (row 18 28 28 P) 113 7478)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7478n113eq : catRows 14112 (row 18 28 28 P) 113 7478 = block7478n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7591n114 := eval% (catRows 14112 (row 18 28 28 P) 114 7591)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7591n114eq : catRows 14112 (row 18 28 28 P) 114 7591 = block7591n114 := by decide +kernel
def block7478n227 := block7478n113 + (block7591n114 <<< 1594656)
theorem block7478n227eq : catRows 14112 (row 18 28 28 P) 227 7478 = block7478n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 7478 block7478n113 block7591n114 block7478n113eq block7591n114eq
def block7252n453 := block7252n226 + (block7478n227 <<< 3189312)
theorem block7252n453eq : catRows 14112 (row 18 28 28 P) 453 7252 = block7252n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 7252 block7252n226 block7478n227 block7252n226eq block7478n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7705n113 := eval% (catRows 14112 (row 18 28 28 P) 113 7705)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7705n113eq : catRows 14112 (row 18 28 28 P) 113 7705 = block7705n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7818n113 := eval% (catRows 14112 (row 18 28 28 P) 113 7818)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7818n113eq : catRows 14112 (row 18 28 28 P) 113 7818 = block7818n113 := by decide +kernel
def block7705n226 := block7705n113 + (block7818n113 <<< 1594656)
theorem block7705n226eq : catRows 14112 (row 18 28 28 P) 226 7705 = block7705n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 7705 block7705n113 block7818n113 block7705n113eq block7818n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7931n113 := eval% (catRows 14112 (row 18 28 28 P) 113 7931)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7931n113eq : catRows 14112 (row 18 28 28 P) 113 7931 = block7931n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8044n114 := eval% (catRows 14112 (row 18 28 28 P) 114 8044)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8044n114eq : catRows 14112 (row 18 28 28 P) 114 8044 = block8044n114 := by decide +kernel
def block7931n227 := block7931n113 + (block8044n114 <<< 1594656)
theorem block7931n227eq : catRows 14112 (row 18 28 28 P) 227 7931 = block7931n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 7931 block7931n113 block8044n114 block7931n113eq block8044n114eq
def block7705n453 := block7705n226 + (block7931n227 <<< 3189312)
theorem block7705n453eq : catRows 14112 (row 18 28 28 P) 453 7705 = block7705n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 7705 block7705n226 block7931n227 block7705n226eq block7931n227eq
def block7252n906 := block7252n453 + (block7705n453 <<< 6392736)
theorem block7252n906eq : catRows 14112 (row 18 28 28 P) 906 7252 = block7252n906 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 453 7252 block7252n453 block7705n453 block7252n453eq block7705n453eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8158n113 := eval% (catRows 14112 (row 18 28 28 P) 113 8158)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8158n113eq : catRows 14112 (row 18 28 28 P) 113 8158 = block8158n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8271n113 := eval% (catRows 14112 (row 18 28 28 P) 113 8271)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8271n113eq : catRows 14112 (row 18 28 28 P) 113 8271 = block8271n113 := by decide +kernel
def block8158n226 := block8158n113 + (block8271n113 <<< 1594656)
theorem block8158n226eq : catRows 14112 (row 18 28 28 P) 226 8158 = block8158n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 8158 block8158n113 block8271n113 block8158n113eq block8271n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8384n113 := eval% (catRows 14112 (row 18 28 28 P) 113 8384)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8384n113eq : catRows 14112 (row 18 28 28 P) 113 8384 = block8384n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8497n114 := eval% (catRows 14112 (row 18 28 28 P) 114 8497)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8497n114eq : catRows 14112 (row 18 28 28 P) 114 8497 = block8497n114 := by decide +kernel
def block8384n227 := block8384n113 + (block8497n114 <<< 1594656)
theorem block8384n227eq : catRows 14112 (row 18 28 28 P) 227 8384 = block8384n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 8384 block8384n113 block8497n114 block8384n113eq block8497n114eq
def block8158n453 := block8158n226 + (block8384n227 <<< 3189312)
theorem block8158n453eq : catRows 14112 (row 18 28 28 P) 453 8158 = block8158n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 8158 block8158n226 block8384n227 block8158n226eq block8384n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8611n113 := eval% (catRows 14112 (row 18 28 28 P) 113 8611)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8611n113eq : catRows 14112 (row 18 28 28 P) 113 8611 = block8611n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8724n114 := eval% (catRows 14112 (row 18 28 28 P) 114 8724)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8724n114eq : catRows 14112 (row 18 28 28 P) 114 8724 = block8724n114 := by decide +kernel
def block8611n227 := block8611n113 + (block8724n114 <<< 1594656)
theorem block8611n227eq : catRows 14112 (row 18 28 28 P) 227 8611 = block8611n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 8611 block8611n113 block8724n114 block8611n113eq block8724n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8838n113 := eval% (catRows 14112 (row 18 28 28 P) 113 8838)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8838n113eq : catRows 14112 (row 18 28 28 P) 113 8838 = block8838n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8951n114 := eval% (catRows 14112 (row 18 28 28 P) 114 8951)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8951n114eq : catRows 14112 (row 18 28 28 P) 114 8951 = block8951n114 := by decide +kernel
def block8838n227 := block8838n113 + (block8951n114 <<< 1594656)
theorem block8838n227eq : catRows 14112 (row 18 28 28 P) 227 8838 = block8838n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 8838 block8838n113 block8951n114 block8838n113eq block8951n114eq
def block8611n454 := block8611n227 + (block8838n227 <<< 3203424)
theorem block8611n454eq : catRows 14112 (row 18 28 28 P) 454 8611 = block8611n454 :=
  PivotSteps.join 14112 (row 18 28 28 P) 227 227 8611 block8611n227 block8838n227 block8611n227eq block8838n227eq
def block8158n907 := block8158n453 + (block8611n454 <<< 6392736)
theorem block8158n907eq : catRows 14112 (row 18 28 28 P) 907 8158 = block8158n907 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 454 8158 block8158n453 block8611n454 block8158n453eq block8611n454eq
def block7252n1813 := block7252n906 + (block8158n907 <<< 12785472)
theorem block7252n1813eq : catRows 14112 (row 18 28 28 P) 1813 7252 = block7252n1813 :=
  PivotSteps.join 14112 (row 18 28 28 P) 906 907 7252 block7252n906 block8158n907 block7252n906eq block8158n907eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9065n113 := eval% (catRows 14112 (row 18 28 28 P) 113 9065)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9065n113eq : catRows 14112 (row 18 28 28 P) 113 9065 = block9065n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9178n113 := eval% (catRows 14112 (row 18 28 28 P) 113 9178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9178n113eq : catRows 14112 (row 18 28 28 P) 113 9178 = block9178n113 := by decide +kernel
def block9065n226 := block9065n113 + (block9178n113 <<< 1594656)
theorem block9065n226eq : catRows 14112 (row 18 28 28 P) 226 9065 = block9065n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 9065 block9065n113 block9178n113 block9065n113eq block9178n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9291n113 := eval% (catRows 14112 (row 18 28 28 P) 113 9291)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9291n113eq : catRows 14112 (row 18 28 28 P) 113 9291 = block9291n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9404n114 := eval% (catRows 14112 (row 18 28 28 P) 114 9404)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9404n114eq : catRows 14112 (row 18 28 28 P) 114 9404 = block9404n114 := by decide +kernel
def block9291n227 := block9291n113 + (block9404n114 <<< 1594656)
theorem block9291n227eq : catRows 14112 (row 18 28 28 P) 227 9291 = block9291n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 9291 block9291n113 block9404n114 block9291n113eq block9404n114eq
def block9065n453 := block9065n226 + (block9291n227 <<< 3189312)
theorem block9065n453eq : catRows 14112 (row 18 28 28 P) 453 9065 = block9065n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 9065 block9065n226 block9291n227 block9065n226eq block9291n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9518n113 := eval% (catRows 14112 (row 18 28 28 P) 113 9518)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9518n113eq : catRows 14112 (row 18 28 28 P) 113 9518 = block9518n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9631n113 := eval% (catRows 14112 (row 18 28 28 P) 113 9631)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9631n113eq : catRows 14112 (row 18 28 28 P) 113 9631 = block9631n113 := by decide +kernel
def block9518n226 := block9518n113 + (block9631n113 <<< 1594656)
theorem block9518n226eq : catRows 14112 (row 18 28 28 P) 226 9518 = block9518n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 9518 block9518n113 block9631n113 block9518n113eq block9631n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9744n113 := eval% (catRows 14112 (row 18 28 28 P) 113 9744)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9744n113eq : catRows 14112 (row 18 28 28 P) 113 9744 = block9744n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9857n114 := eval% (catRows 14112 (row 18 28 28 P) 114 9857)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9857n114eq : catRows 14112 (row 18 28 28 P) 114 9857 = block9857n114 := by decide +kernel
def block9744n227 := block9744n113 + (block9857n114 <<< 1594656)
theorem block9744n227eq : catRows 14112 (row 18 28 28 P) 227 9744 = block9744n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 9744 block9744n113 block9857n114 block9744n113eq block9857n114eq
def block9518n453 := block9518n226 + (block9744n227 <<< 3189312)
theorem block9518n453eq : catRows 14112 (row 18 28 28 P) 453 9518 = block9518n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 9518 block9518n226 block9744n227 block9518n226eq block9744n227eq
def block9065n906 := block9065n453 + (block9518n453 <<< 6392736)
theorem block9065n906eq : catRows 14112 (row 18 28 28 P) 906 9065 = block9065n906 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 453 9065 block9065n453 block9518n453 block9065n453eq block9518n453eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9971n113 := eval% (catRows 14112 (row 18 28 28 P) 113 9971)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9971n113eq : catRows 14112 (row 18 28 28 P) 113 9971 = block9971n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10084n113 := eval% (catRows 14112 (row 18 28 28 P) 113 10084)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10084n113eq : catRows 14112 (row 18 28 28 P) 113 10084 = block10084n113 := by decide +kernel
def block9971n226 := block9971n113 + (block10084n113 <<< 1594656)
theorem block9971n226eq : catRows 14112 (row 18 28 28 P) 226 9971 = block9971n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 9971 block9971n113 block10084n113 block9971n113eq block10084n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10197n113 := eval% (catRows 14112 (row 18 28 28 P) 113 10197)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10197n113eq : catRows 14112 (row 18 28 28 P) 113 10197 = block10197n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10310n114 := eval% (catRows 14112 (row 18 28 28 P) 114 10310)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10310n114eq : catRows 14112 (row 18 28 28 P) 114 10310 = block10310n114 := by decide +kernel
def block10197n227 := block10197n113 + (block10310n114 <<< 1594656)
theorem block10197n227eq : catRows 14112 (row 18 28 28 P) 227 10197 = block10197n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 10197 block10197n113 block10310n114 block10197n113eq block10310n114eq
def block9971n453 := block9971n226 + (block10197n227 <<< 3189312)
theorem block9971n453eq : catRows 14112 (row 18 28 28 P) 453 9971 = block9971n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 9971 block9971n226 block10197n227 block9971n226eq block10197n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10424n113 := eval% (catRows 14112 (row 18 28 28 P) 113 10424)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10424n113eq : catRows 14112 (row 18 28 28 P) 113 10424 = block10424n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10537n114 := eval% (catRows 14112 (row 18 28 28 P) 114 10537)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10537n114eq : catRows 14112 (row 18 28 28 P) 114 10537 = block10537n114 := by decide +kernel
def block10424n227 := block10424n113 + (block10537n114 <<< 1594656)
theorem block10424n227eq : catRows 14112 (row 18 28 28 P) 227 10424 = block10424n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 10424 block10424n113 block10537n114 block10424n113eq block10537n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10651n113 := eval% (catRows 14112 (row 18 28 28 P) 113 10651)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10651n113eq : catRows 14112 (row 18 28 28 P) 113 10651 = block10651n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10764n114 := eval% (catRows 14112 (row 18 28 28 P) 114 10764)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10764n114eq : catRows 14112 (row 18 28 28 P) 114 10764 = block10764n114 := by decide +kernel
def block10651n227 := block10651n113 + (block10764n114 <<< 1594656)
theorem block10651n227eq : catRows 14112 (row 18 28 28 P) 227 10651 = block10651n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 10651 block10651n113 block10764n114 block10651n113eq block10764n114eq
def block10424n454 := block10424n227 + (block10651n227 <<< 3203424)
theorem block10424n454eq : catRows 14112 (row 18 28 28 P) 454 10424 = block10424n454 :=
  PivotSteps.join 14112 (row 18 28 28 P) 227 227 10424 block10424n227 block10651n227 block10424n227eq block10651n227eq
def block9971n907 := block9971n453 + (block10424n454 <<< 6392736)
theorem block9971n907eq : catRows 14112 (row 18 28 28 P) 907 9971 = block9971n907 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 454 9971 block9971n453 block10424n454 block9971n453eq block10424n454eq
def block9065n1813 := block9065n906 + (block9971n907 <<< 12785472)
theorem block9065n1813eq : catRows 14112 (row 18 28 28 P) 1813 9065 = block9065n1813 :=
  PivotSteps.join 14112 (row 18 28 28 P) 906 907 9065 block9065n906 block9971n907 block9065n906eq block9971n907eq
def block7252n3626 := block7252n1813 + (block9065n1813 <<< 25585056)
theorem block7252n3626eq : catRows 14112 (row 18 28 28 P) 3626 7252 = block7252n3626 :=
  PivotSteps.join 14112 (row 18 28 28 P) 1813 1813 7252 block7252n1813 block9065n1813 block7252n1813eq block9065n1813eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10878n113 := eval% (catRows 14112 (row 18 28 28 P) 113 10878)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10878n113eq : catRows 14112 (row 18 28 28 P) 113 10878 = block10878n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10991n113 := eval% (catRows 14112 (row 18 28 28 P) 113 10991)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10991n113eq : catRows 14112 (row 18 28 28 P) 113 10991 = block10991n113 := by decide +kernel
def block10878n226 := block10878n113 + (block10991n113 <<< 1594656)
theorem block10878n226eq : catRows 14112 (row 18 28 28 P) 226 10878 = block10878n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 10878 block10878n113 block10991n113 block10878n113eq block10991n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11104n113 := eval% (catRows 14112 (row 18 28 28 P) 113 11104)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11104n113eq : catRows 14112 (row 18 28 28 P) 113 11104 = block11104n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11217n114 := eval% (catRows 14112 (row 18 28 28 P) 114 11217)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11217n114eq : catRows 14112 (row 18 28 28 P) 114 11217 = block11217n114 := by decide +kernel
def block11104n227 := block11104n113 + (block11217n114 <<< 1594656)
theorem block11104n227eq : catRows 14112 (row 18 28 28 P) 227 11104 = block11104n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 11104 block11104n113 block11217n114 block11104n113eq block11217n114eq
def block10878n453 := block10878n226 + (block11104n227 <<< 3189312)
theorem block10878n453eq : catRows 14112 (row 18 28 28 P) 453 10878 = block10878n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 10878 block10878n226 block11104n227 block10878n226eq block11104n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11331n113 := eval% (catRows 14112 (row 18 28 28 P) 113 11331)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11331n113eq : catRows 14112 (row 18 28 28 P) 113 11331 = block11331n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11444n113 := eval% (catRows 14112 (row 18 28 28 P) 113 11444)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11444n113eq : catRows 14112 (row 18 28 28 P) 113 11444 = block11444n113 := by decide +kernel
def block11331n226 := block11331n113 + (block11444n113 <<< 1594656)
theorem block11331n226eq : catRows 14112 (row 18 28 28 P) 226 11331 = block11331n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 11331 block11331n113 block11444n113 block11331n113eq block11444n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11557n113 := eval% (catRows 14112 (row 18 28 28 P) 113 11557)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11557n113eq : catRows 14112 (row 18 28 28 P) 113 11557 = block11557n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11670n114 := eval% (catRows 14112 (row 18 28 28 P) 114 11670)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11670n114eq : catRows 14112 (row 18 28 28 P) 114 11670 = block11670n114 := by decide +kernel
def block11557n227 := block11557n113 + (block11670n114 <<< 1594656)
theorem block11557n227eq : catRows 14112 (row 18 28 28 P) 227 11557 = block11557n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 11557 block11557n113 block11670n114 block11557n113eq block11670n114eq
def block11331n453 := block11331n226 + (block11557n227 <<< 3189312)
theorem block11331n453eq : catRows 14112 (row 18 28 28 P) 453 11331 = block11331n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 11331 block11331n226 block11557n227 block11331n226eq block11557n227eq
def block10878n906 := block10878n453 + (block11331n453 <<< 6392736)
theorem block10878n906eq : catRows 14112 (row 18 28 28 P) 906 10878 = block10878n906 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 453 10878 block10878n453 block11331n453 block10878n453eq block11331n453eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11784n113 := eval% (catRows 14112 (row 18 28 28 P) 113 11784)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11784n113eq : catRows 14112 (row 18 28 28 P) 113 11784 = block11784n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11897n113 := eval% (catRows 14112 (row 18 28 28 P) 113 11897)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11897n113eq : catRows 14112 (row 18 28 28 P) 113 11897 = block11897n113 := by decide +kernel
def block11784n226 := block11784n113 + (block11897n113 <<< 1594656)
theorem block11784n226eq : catRows 14112 (row 18 28 28 P) 226 11784 = block11784n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 11784 block11784n113 block11897n113 block11784n113eq block11897n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12010n113 := eval% (catRows 14112 (row 18 28 28 P) 113 12010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12010n113eq : catRows 14112 (row 18 28 28 P) 113 12010 = block12010n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12123n114 := eval% (catRows 14112 (row 18 28 28 P) 114 12123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12123n114eq : catRows 14112 (row 18 28 28 P) 114 12123 = block12123n114 := by decide +kernel
def block12010n227 := block12010n113 + (block12123n114 <<< 1594656)
theorem block12010n227eq : catRows 14112 (row 18 28 28 P) 227 12010 = block12010n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 12010 block12010n113 block12123n114 block12010n113eq block12123n114eq
def block11784n453 := block11784n226 + (block12010n227 <<< 3189312)
theorem block11784n453eq : catRows 14112 (row 18 28 28 P) 453 11784 = block11784n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 11784 block11784n226 block12010n227 block11784n226eq block12010n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12237n113 := eval% (catRows 14112 (row 18 28 28 P) 113 12237)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12237n113eq : catRows 14112 (row 18 28 28 P) 113 12237 = block12237n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12350n114 := eval% (catRows 14112 (row 18 28 28 P) 114 12350)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12350n114eq : catRows 14112 (row 18 28 28 P) 114 12350 = block12350n114 := by decide +kernel
def block12237n227 := block12237n113 + (block12350n114 <<< 1594656)
theorem block12237n227eq : catRows 14112 (row 18 28 28 P) 227 12237 = block12237n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 12237 block12237n113 block12350n114 block12237n113eq block12350n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12464n113 := eval% (catRows 14112 (row 18 28 28 P) 113 12464)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12464n113eq : catRows 14112 (row 18 28 28 P) 113 12464 = block12464n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12577n114 := eval% (catRows 14112 (row 18 28 28 P) 114 12577)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12577n114eq : catRows 14112 (row 18 28 28 P) 114 12577 = block12577n114 := by decide +kernel
def block12464n227 := block12464n113 + (block12577n114 <<< 1594656)
theorem block12464n227eq : catRows 14112 (row 18 28 28 P) 227 12464 = block12464n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 12464 block12464n113 block12577n114 block12464n113eq block12577n114eq
def block12237n454 := block12237n227 + (block12464n227 <<< 3203424)
theorem block12237n454eq : catRows 14112 (row 18 28 28 P) 454 12237 = block12237n454 :=
  PivotSteps.join 14112 (row 18 28 28 P) 227 227 12237 block12237n227 block12464n227 block12237n227eq block12464n227eq
def block11784n907 := block11784n453 + (block12237n454 <<< 6392736)
theorem block11784n907eq : catRows 14112 (row 18 28 28 P) 907 11784 = block11784n907 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 454 11784 block11784n453 block12237n454 block11784n453eq block12237n454eq
def block10878n1813 := block10878n906 + (block11784n907 <<< 12785472)
theorem block10878n1813eq : catRows 14112 (row 18 28 28 P) 1813 10878 = block10878n1813 :=
  PivotSteps.join 14112 (row 18 28 28 P) 906 907 10878 block10878n906 block11784n907 block10878n906eq block11784n907eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12691n113 := eval% (catRows 14112 (row 18 28 28 P) 113 12691)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12691n113eq : catRows 14112 (row 18 28 28 P) 113 12691 = block12691n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12804n113 := eval% (catRows 14112 (row 18 28 28 P) 113 12804)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12804n113eq : catRows 14112 (row 18 28 28 P) 113 12804 = block12804n113 := by decide +kernel
def block12691n226 := block12691n113 + (block12804n113 <<< 1594656)
theorem block12691n226eq : catRows 14112 (row 18 28 28 P) 226 12691 = block12691n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 12691 block12691n113 block12804n113 block12691n113eq block12804n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12917n113 := eval% (catRows 14112 (row 18 28 28 P) 113 12917)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12917n113eq : catRows 14112 (row 18 28 28 P) 113 12917 = block12917n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13030n114 := eval% (catRows 14112 (row 18 28 28 P) 114 13030)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13030n114eq : catRows 14112 (row 18 28 28 P) 114 13030 = block13030n114 := by decide +kernel
def block12917n227 := block12917n113 + (block13030n114 <<< 1594656)
theorem block12917n227eq : catRows 14112 (row 18 28 28 P) 227 12917 = block12917n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 12917 block12917n113 block13030n114 block12917n113eq block13030n114eq
def block12691n453 := block12691n226 + (block12917n227 <<< 3189312)
theorem block12691n453eq : catRows 14112 (row 18 28 28 P) 453 12691 = block12691n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 12691 block12691n226 block12917n227 block12691n226eq block12917n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13144n113 := eval% (catRows 14112 (row 18 28 28 P) 113 13144)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13144n113eq : catRows 14112 (row 18 28 28 P) 113 13144 = block13144n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13257n113 := eval% (catRows 14112 (row 18 28 28 P) 113 13257)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13257n113eq : catRows 14112 (row 18 28 28 P) 113 13257 = block13257n113 := by decide +kernel
def block13144n226 := block13144n113 + (block13257n113 <<< 1594656)
theorem block13144n226eq : catRows 14112 (row 18 28 28 P) 226 13144 = block13144n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 13144 block13144n113 block13257n113 block13144n113eq block13257n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13370n113 := eval% (catRows 14112 (row 18 28 28 P) 113 13370)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13370n113eq : catRows 14112 (row 18 28 28 P) 113 13370 = block13370n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13483n114 := eval% (catRows 14112 (row 18 28 28 P) 114 13483)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13483n114eq : catRows 14112 (row 18 28 28 P) 114 13483 = block13483n114 := by decide +kernel
def block13370n227 := block13370n113 + (block13483n114 <<< 1594656)
theorem block13370n227eq : catRows 14112 (row 18 28 28 P) 227 13370 = block13370n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 13370 block13370n113 block13483n114 block13370n113eq block13483n114eq
def block13144n453 := block13144n226 + (block13370n227 <<< 3189312)
theorem block13144n453eq : catRows 14112 (row 18 28 28 P) 453 13144 = block13144n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 13144 block13144n226 block13370n227 block13144n226eq block13370n227eq
def block12691n906 := block12691n453 + (block13144n453 <<< 6392736)
theorem block12691n906eq : catRows 14112 (row 18 28 28 P) 906 12691 = block12691n906 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 453 12691 block12691n453 block13144n453 block12691n453eq block13144n453eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13597n113 := eval% (catRows 14112 (row 18 28 28 P) 113 13597)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13597n113eq : catRows 14112 (row 18 28 28 P) 113 13597 = block13597n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13710n113 := eval% (catRows 14112 (row 18 28 28 P) 113 13710)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13710n113eq : catRows 14112 (row 18 28 28 P) 113 13710 = block13710n113 := by decide +kernel
def block13597n226 := block13597n113 + (block13710n113 <<< 1594656)
theorem block13597n226eq : catRows 14112 (row 18 28 28 P) 226 13597 = block13597n226 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 113 13597 block13597n113 block13710n113 block13597n113eq block13710n113eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13823n113 := eval% (catRows 14112 (row 18 28 28 P) 113 13823)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13823n113eq : catRows 14112 (row 18 28 28 P) 113 13823 = block13823n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13936n114 := eval% (catRows 14112 (row 18 28 28 P) 114 13936)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13936n114eq : catRows 14112 (row 18 28 28 P) 114 13936 = block13936n114 := by decide +kernel
def block13823n227 := block13823n113 + (block13936n114 <<< 1594656)
theorem block13823n227eq : catRows 14112 (row 18 28 28 P) 227 13823 = block13823n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 13823 block13823n113 block13936n114 block13823n113eq block13936n114eq
def block13597n453 := block13597n226 + (block13823n227 <<< 3189312)
theorem block13597n453eq : catRows 14112 (row 18 28 28 P) 453 13597 = block13597n453 :=
  PivotSteps.join 14112 (row 18 28 28 P) 226 227 13597 block13597n226 block13823n227 block13597n226eq block13823n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14050n113 := eval% (catRows 14112 (row 18 28 28 P) 113 14050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14050n113eq : catRows 14112 (row 18 28 28 P) 113 14050 = block14050n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14163n114 := eval% (catRows 14112 (row 18 28 28 P) 114 14163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14163n114eq : catRows 14112 (row 18 28 28 P) 114 14163 = block14163n114 := by decide +kernel
def block14050n227 := block14050n113 + (block14163n114 <<< 1594656)
theorem block14050n227eq : catRows 14112 (row 18 28 28 P) 227 14050 = block14050n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 14050 block14050n113 block14163n114 block14050n113eq block14163n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14277n113 := eval% (catRows 14112 (row 18 28 28 P) 113 14277)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14277n113eq : catRows 14112 (row 18 28 28 P) 113 14277 = block14277n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14390n114 := eval% (catRows 14112 (row 18 28 28 P) 114 14390)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14390n114eq : catRows 14112 (row 18 28 28 P) 114 14390 = block14390n114 := by decide +kernel
def block14277n227 := block14277n113 + (block14390n114 <<< 1594656)
theorem block14277n227eq : catRows 14112 (row 18 28 28 P) 227 14277 = block14277n227 :=
  PivotSteps.join 14112 (row 18 28 28 P) 113 114 14277 block14277n113 block14390n114 block14277n113eq block14390n114eq
def block14050n454 := block14050n227 + (block14277n227 <<< 3203424)
theorem block14050n454eq : catRows 14112 (row 18 28 28 P) 454 14050 = block14050n454 :=
  PivotSteps.join 14112 (row 18 28 28 P) 227 227 14050 block14050n227 block14277n227 block14050n227eq block14277n227eq
def block13597n907 := block13597n453 + (block14050n454 <<< 6392736)
theorem block13597n907eq : catRows 14112 (row 18 28 28 P) 907 13597 = block13597n907 :=
  PivotSteps.join 14112 (row 18 28 28 P) 453 454 13597 block13597n453 block14050n454 block13597n453eq block14050n454eq
def block12691n1813 := block12691n906 + (block13597n907 <<< 12785472)
theorem block12691n1813eq : catRows 14112 (row 18 28 28 P) 1813 12691 = block12691n1813 :=
  PivotSteps.join 14112 (row 18 28 28 P) 906 907 12691 block12691n906 block13597n907 block12691n906eq block13597n907eq
def block10878n3626 := block10878n1813 + (block12691n1813 <<< 25585056)
theorem block10878n3626eq : catRows 14112 (row 18 28 28 P) 3626 10878 = block10878n3626 :=
  PivotSteps.join 14112 (row 18 28 28 P) 1813 1813 10878 block10878n1813 block12691n1813 block10878n1813eq block12691n1813eq
def block7252n7252 := block7252n3626 + (block10878n3626 <<< 51170112)
theorem block7252n7252eq : catRows 14112 (row 18 28 28 P) 7252 7252 = block7252n7252 :=
  PivotSteps.join 14112 (row 18 28 28 P) 3626 3626 7252 block7252n3626 block10878n3626 block7252n3626eq block10878n3626eq
def block0n14504 := block0n7252 + (block7252n7252 <<< 102340224)
theorem block0n14504eq : catRows 14112 (row 18 28 28 P) 14504 0 = block0n14504 :=
  PivotSteps.join 14112 (row 18 28 28 P) 7252 7252 0 block0n7252 block7252n7252 block0n7252eq block7252n7252eq
def initialWord := block0n14504
theorem initialEq : catRows 14112 (row 18 28 28 P) 14504 0 = initialWord := block0n14504eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 14112 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 14112 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 14112 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 14112 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 14112 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 14112 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 14112 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 14112 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 14112 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 14112 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 14112 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 14112 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 14112 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 14112 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 14112 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 14112 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 14112 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 14112 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 14112 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 14112 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 14112 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 14112 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 14112 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 14112 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 14112 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 14112 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 14112 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 14112 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 14112 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 14112 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 14112 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 14112 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 14112 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 14112 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 14112 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 14112 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 14112 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 14112 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 14112 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 14112 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 14112 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 14112 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 14112 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 14112 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 14112 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 14112 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 14112 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 14112 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 14112 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 14112 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 14112 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 14112 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 14112 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 14112 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 14112 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 14112 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 14112 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 14112 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 14112 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 14112 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 14112 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 14112 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 14112 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 14112 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 14112 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 14112 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 14112 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 14112 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 14112 mask 10 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 14112 mask 10 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 14112 mask 10 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 14112 mask 10 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 14112 mask 10 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 14112 mask 10 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 14112 mask 10 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 14112 mask 10 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 14112 mask 10 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 14112 mask 10 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 14112 mask 10 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 14112 mask 10 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 14112 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 14112 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 14112 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 14112 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 14112 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 14112 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 14112 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 14112 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 14112 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 14112 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 14112 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 14112 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 14112 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 14112 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 14112 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 14112 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 14112 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 14112 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 14112 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 14112 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 14112 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 14112 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 14112 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 14112 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 14112 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 14112 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 14112 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 14112 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 14112 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 14112 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 14112 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 14112 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 14112 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 14112 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 14112 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 14112 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 14112 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 14112 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 14112 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 14112 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 14112 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 14112 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 14112 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 14112 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 14112 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 14112 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 14112 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 14112 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 14112 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 14112 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 14112 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 14112 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 14112 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 14112 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 14112 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 14112 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 14112 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 14112 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 14112 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 14112 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 14112 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 14112 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 14112 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 14112 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 14112 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 14112 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 14112 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 14112 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 14112 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 14112 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 14112 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 14112 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 14112 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 14112 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 14112 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 14112 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 14112 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 14112 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 14112 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 14112 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 14112 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 14112 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 14112 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 14112 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 14112 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 14112 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 14112 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 14112 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 14112 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 14112 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 14112 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 14112 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 14112 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 14112 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 14112 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 14112 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 14112 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 14112 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 14112 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 14112 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 14112 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 14112 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 14112 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 14112 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 14112 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 14112 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 14112 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 14112 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 14112 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 14112 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 14112 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 14112 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 14112 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 14112 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 14112 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 14112 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 14112 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 14112 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 14112 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 14112 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 14112 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 14112 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 14112 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 14112 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 14112 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 14112 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 14112 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 14112 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 14112 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 14112 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 14112 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 14112 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 14112 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 14112 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 14112 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 14112 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 14112 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 14112 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 14112 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 14112 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 14112 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 14112 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 14112 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 14112 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 14112 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 14112 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 14112 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 14112 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 14112 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 14112 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 14112 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 14112 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 14112 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 14112 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 14112 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 14112 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 14112 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 14112 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 14112 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 14112 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 14112 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 14112 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 14112 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 14112 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 14112 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 14112 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 14112 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 14112 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 14112 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 14112 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 14112 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 14112 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 14112 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 14112 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 14112 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 14112 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 14112 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 14112 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 14112 mask 11 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 14112 mask 11 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 14112 mask 11 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 14112 mask 11 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 14112 mask 11 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 14112 mask 11 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 14112 mask 11 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 14112 mask 11 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 14112 mask 11 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 14112 mask 11 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 14112 mask 11 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 14112 mask 11 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 14112 mask 11 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 14112 mask 11 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 14112 mask 11 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 14112 mask 11 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 14112 mask 11 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 14112 mask 11 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 14112 mask 11 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 14112 mask 11 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 14112 mask 11 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 14112 mask 11 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 14112 mask 11 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 14112 mask 11 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 14112 mask 11 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 14112 mask 11 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 14112 mask 11 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 14112 mask 11 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 14112 mask 11 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 14112 mask 11 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 14112 mask 11 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 14112 mask 11 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 14112 mask 11 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 14112 mask 11 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 14112 mask 11 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 14112 mask 11 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 14112 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 14112 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 14112 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 14112 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 14112 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 14112 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 14112 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 14112 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 14112 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 14112 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 14112 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 14112 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 14112 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 14112 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 14112 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 14112 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 14112 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 14112 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 14112 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 14112 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 14112 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 14112 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 14112 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 14112 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 14112 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 14112 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 14112 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 14112 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 14112 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 14112 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 14112 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 14112 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 14112 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 14112 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 14112 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 14112 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 14112 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 14112 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 14112 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 14112 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 14112 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 14112 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 14112 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 14112 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 14112 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 14112 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 14112 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 14112 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 14112 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 14112 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 14112 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 14112 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 14112 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 14112 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 14112 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 14112 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 14112 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 14112 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 14112 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 14112 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 14112 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 14112 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 14112 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 14112 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 14112 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 14112 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 14112 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 14112 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 14112 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 14112 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 14112 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 14112 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 14112 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 14112 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 14112 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 14112 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 14112 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 14112 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 14112 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 14112 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 14112 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 14112 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 14112 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 14112 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 14112 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 14112 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 14112 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 14112 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 14112 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 14112 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 14112 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 14112 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 14112 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 14112 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 14112 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 14112 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 14112 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 14112 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 14112 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 14112 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 14112 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 14112 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 14112 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 14112 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 14112 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 14112 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 14112 mask 12 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 14112 mask 12 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 14112 mask 12 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 14112 mask 12 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 14112 mask 12 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 14112 mask 12 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 14112 mask 12 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 14112 mask 12 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 14112 mask 12 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 14112 mask 12 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 14112 mask 12 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 14112 mask 12 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 14112 mask 12 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 14112 mask 12 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 14112 mask 12 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 14112 mask 12 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 14112 mask 12 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 14112 mask 12 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 14112 mask 12 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 14112 mask 12 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 14112 mask 12 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 14112 mask 12 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 14112 mask 12 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 14112 mask 12 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 14112 mask 12 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 14112 mask 12 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 14112 mask 12 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 14112 mask 12 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 14112 mask 12 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 14112 mask 12 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 14112 mask 12 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 14112 mask 12 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 14112 mask 12 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 14112 mask 12 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 14112 mask 12 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 14112 mask 12 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 14112 mask 12 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 14112 mask 12 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 14112 mask 12 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 14112 mask 12 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 14112 mask 12 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 14112 mask 12 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 14112 mask 12 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 14112 mask 12 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 14112 mask 12 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 14112 mask 12 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 14112 mask 12 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 14112 mask 12 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 14112 mask 12 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 14112 mask 12 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 14112 mask 12 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 14112 mask 12 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 14112 mask 12 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 14112 mask 12 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 14112 mask 12 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 14112 mask 12 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 14112 mask 12 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 14112 mask 12 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 14112 mask 12 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 14112 mask 12 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 14112 mask 13 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 14112 mask 13 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 14112 mask 13 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 14112 mask 13 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 14112 mask 13 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 14112 mask 13 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 14112 mask 13 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 14112 mask 13 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 14112 mask 13 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 14112 mask 13 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 14112 mask 13 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 14112 mask 13 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 14112 mask 13 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 14112 mask 13 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 14112 mask 13 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 14112 mask 13 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 14112 mask 13 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 14112 mask 13 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 14112 mask 13 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 14112 mask 13 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 14112 mask 13 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 14112 mask 13 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 14112 mask 13 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 14112 mask 13 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 14112 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 14112 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 14112 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 14112 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 14112 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 14112 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 14112 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 14112 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 14112 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 14112 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 14112 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 14112 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 14112 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 14112 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 14112 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 14112 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 14112 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 14112 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 14112 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 14112 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 14112 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 14112 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 14112 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 14112 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 14112 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 14112 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 14112 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 14112 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 14112 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 14112 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 14112 mask 13 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 14112 mask 13 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 14112 mask 13 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 14112 mask 13 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 14112 mask 13 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 14112 mask 13 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 14112 mask 13 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 14112 mask 13 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 14112 mask 13 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 14112 mask 13 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 14112 mask 13 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 14112 mask 13 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 14112 mask 13 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 14112 mask 13 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 14112 mask 13 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 14112 mask 13 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 14112 mask 13 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 14112 mask 13 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 14112 mask 13 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 14112 mask 13 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 14112 mask 13 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 14112 mask 13 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 14112 mask 13 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 14112 mask 13 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 14112 mask 13 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 14112 mask 13 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 14112 mask 13 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 14112 mask 13 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 14112 mask 13 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 14112 mask 13 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 14112 mask 13 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 14112 mask 13 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 14112 mask 13 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 14112 mask 13 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 14112 mask 13 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 14112 mask 13 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 14112 mask 13 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 14112 mask 13 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 14112 mask 13 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 14112 mask 13 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 14112 mask 13 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 14112 mask 13 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 14112 mask 13 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 14112 mask 13 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 14112 mask 13 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 14112 mask 13 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 14112 mask 13 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 14112 mask 13 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 14112 mask 13 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 14112 mask 13 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 14112 mask 13 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 14112 mask 13 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 14112 mask 13 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 14112 mask 13 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 14112 mask 13 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 14112 mask 13 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 14112 mask 13 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 14112 mask 13 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 14112 mask 13 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 14112 mask 13 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 14112 mask 13 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 14112 mask 13 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 14112 mask 13 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 14112 mask 13 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 14112 mask 13 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 14112 mask 13 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 14112 mask 13 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 14112 mask 13 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 14112 mask 13 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 14112 mask 13 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 14112 mask 13 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 14112 mask 13 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 14112 mask 13 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 14112 mask 13 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 14112 mask 13 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 14112 mask 13 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 14112 mask 14 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 14112 mask 14 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 14112 mask 14 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 14112 mask 14 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 14112 mask 14 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 14112 mask 14 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 14112 mask 14 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 14112 mask 14 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 14112 mask 14 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 14112 mask 14 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 14112 mask 14 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 14112 mask 14 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 14112 mask 14 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 14112 mask 14 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 14112 mask 14 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 14112 mask 14 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 14112 mask 14 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 14112 mask 14 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 14112 mask 14 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 14112 mask 14 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 14112 mask 14 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 14112 mask 14 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 14112 mask 14 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 14112 mask 14 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 14112 mask 14 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 14112 mask 14 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 14112 mask 14 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 14112 mask 14 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 14112 mask 14 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 14112 mask 14 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 14112 mask 14 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 14112 mask 14 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 14112 mask 14 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 14112 mask 14 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 14112 mask 14 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 14112 mask 14 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 14112 mask 14 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 14112 mask 14 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 14112 mask 14 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 14112 mask 14 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 14112 mask 14 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 14112 mask 14 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 14112 mask 14 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 14112 mask 14 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 14112 mask 14 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 14112 mask 14 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 14112 mask 14 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 14112 mask 14 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 14112 mask 14 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 14112 mask 14 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 14112 mask 14 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 14112 mask 14 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 14112 mask 14 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 14112 mask 14 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 14112 mask 14 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 14112 mask 14 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 14112 mask 14 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 14112 mask 14 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 14112 mask 14 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 14112 mask 14 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 14112 mask 14 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 14112 mask 14 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 14112 mask 14 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 14112 mask 14 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 14112 mask 14 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 14112 mask 14 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 14112 mask 14 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 14112 mask 14 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 14112 mask 14 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 14112 mask 14 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 14112 mask 14 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 14112 mask 14 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 14112 mask 14 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 14112 mask 14 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 14112 mask 14 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 14112 mask 14 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 14112 mask 14 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 14112 mask 14 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 14112 mask 14 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 14112 mask 14 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 14112 mask 14 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 14112 mask 14 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 14112 mask 14 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 14112 mask 14 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 14112 mask 14 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 14112 mask 14 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 14112 mask 14 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 14112 mask 14 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 14112 mask 14 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 14112 mask 14 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 14112 mask 14 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 14112 mask 14 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 14112 mask 14 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 14112 mask 14 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 14112 mask 14 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 14112 mask 14 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 14112 mask 14 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 14112 mask 14 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 14112 mask 14 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 14112 mask 14 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 14112 mask 14 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 14112 mask 14 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 14112 mask 14 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 14112 mask 14 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 14112 mask 14 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 14112 mask 14 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 14112 mask 15 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 14112 mask 15 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 14112 mask 15 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 14112 mask 15 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 14112 mask 15 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 14112 mask 15 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 14112 mask 15 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 14112 mask 15 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 14112 mask 15 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 14112 mask 15 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 14112 mask 15 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 14112 mask 15 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 14112 mask 15 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 14112 mask 15 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 14112 mask 15 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 14112 mask 15 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 14112 mask 15 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 14112 mask 15 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 14112 mask 15 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 14112 mask 15 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 14112 mask 15 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 14112 mask 15 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 14112 mask 15 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 14112 mask 15 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 14112 mask 15 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 14112 mask 15 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 14112 mask 15 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 14112 mask 15 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 14112 mask 15 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 14112 mask 15 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 14112 mask 15 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 14112 mask 15 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 14112 mask 15 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 14112 mask 15 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 14112 mask 15 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 14112 mask 15 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 14112 mask 15 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 14112 mask 15 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 14112 mask 15 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 14112 mask 15 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 14112 mask 15 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 14112 mask 15 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 14112 mask 15 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 14112 mask 15 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 14112 mask 15 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 14112 mask 15 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 14112 mask 15 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 14112 mask 15 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 14112 mask 15 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 14112 mask 15 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 14112 mask 15 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 14112 mask 15 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 14112 mask 15 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 14112 mask 15 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 14112 mask 15 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 14112 mask 15 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 14112 mask 15 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 14112 mask 15 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 14112 mask 15 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 14112 mask 15 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 14112 mask 15 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 14112 mask 15 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 14112 mask 15 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 14112 mask 15 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 14112 mask 15 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 14112 mask 15 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 14112 mask 15 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 14112 mask 15 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 14112 mask 15 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 14112 mask 15 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 14112 mask 15 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 14112 mask 15 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 14112 mask 15 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 14112 mask 15 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 14112 mask 15 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 14112 mask 15 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 14112 mask 15 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 14112 mask 15 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 14112 mask 15 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 14112 mask 15 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 14112 mask 15 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 14112 mask 15 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 14112 mask 15 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 14112 mask 15 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 14112 mask 15 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 14112 mask 15 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 14112 mask 16 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 14112 mask 16 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 14112 mask 16 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 14112 mask 16 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 14112 mask 16 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 14112 mask 16 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 14112 mask 16 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 14112 mask 16 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 14112 mask 16 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 14112 mask 16 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 14112 mask 16 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 14112 mask 16 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 14112 mask 16 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 14112 mask 16 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 14112 mask 16 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 14112 mask 16 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 14112 mask 16 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 14112 mask 16 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 14112 mask 16 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 14112 mask 16 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 14112 mask 16 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 14112 mask 16 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 14112 mask 16 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 14112 mask 16 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 14112 mask 16 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 14112 mask 16 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 14112 mask 16 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 14112 mask 16 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 14112 mask 16 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 14112 mask 16 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 14112 mask 16 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 14112 mask 16 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 14112 mask 16 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 14112 mask 16 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 14112 mask 16 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 14112 mask 16 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 14112 mask 16 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 14112 mask 16 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 14112 mask 16 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 14112 mask 16 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 14112 mask 16 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 14112 mask 16 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 14112 mask 16 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 14112 mask 16 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 14112 mask 16 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 14112 mask 16 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 14112 mask 16 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 14112 mask 16 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 14112 mask 16 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 14112 mask 16 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 14112 mask 16 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 14112 mask 16 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 14112 mask 16 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 14112 mask 16 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 14112 mask 16 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 14112 mask 16 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 14112 mask 16 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 14112 mask 16 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 14112 mask 16 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 14112 mask 16 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 14112 mask 16 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 14112 mask 16 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 14112 mask 16 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 14112 mask 16 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 14112 mask 16 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 14112 mask 16 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 14112 mask 16 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 14112 mask 16 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 14112 mask 16 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 14112 mask 16 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 14112 mask 16 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 14112 mask 16 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 14112 mask 17 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 14112 mask 17 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 14112 mask 17 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 14112 mask 17 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 14112 mask 17 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 14112 mask 17 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 14112 mask 17 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 14112 mask 17 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 14112 mask 17 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 14112 mask 17 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 14112 mask 17 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 14112 mask 17 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 14112 mask 17 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 14112 mask 17 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 14112 mask 17 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 14112 mask 17 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 14112 mask 17 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 14112 mask 17 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 14112 mask 17 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 14112 mask 17 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 14112 mask 17 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 14112 mask 17 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 14112 mask 17 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 14112 mask 17 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 14112 mask 17 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 14112 mask 17 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 14112 mask 17 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 14112 mask 17 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 14112 mask 17 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 14112 mask 17 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 14112 mask 17 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 14112 mask 17 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 14112 mask 17 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 14112 mask 17 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 14112 mask 17 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 14112 mask 17 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 14112 mask 17 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 14112 mask 17 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 14112 mask 17 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 14112 mask 17 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 14112 mask 17 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 14112 mask 17 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 14112 mask 17 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 14112 mask 17 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 14112 mask 17 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 14112 mask 17 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 14112 mask 17 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 14112 mask 17 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 14112 mask 17 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 14112 mask 17 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 14112 mask 17 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 14112 mask 17 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 14112 mask 17 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 14112 mask 17 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 14112 mask 17 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 14112 mask 17 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 14112 mask 17 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 14112 mask 17 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 14112 mask 17 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 14112 mask 17 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 14112 mask 18 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 14112 mask 18 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 14112 mask 18 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 14112 mask 18 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 14112 mask 18 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 14112 mask 18 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 14112 mask 18 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 14112 mask 18 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 14112 mask 18 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 14112 mask 18 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 14112 mask 18 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 14112 mask 18 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 14112 mask 18 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 14112 mask 18 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 14112 mask 18 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 14112 mask 18 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 14112 mask 18 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 14112 mask 18 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 14112 mask 18 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 14112 mask 18 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 14112 mask 18 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 14112 mask 18 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 14112 mask 18 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 14112 mask 18 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 14112 mask 18 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 14112 mask 18 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 14112 mask 18 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 14112 mask 18 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 14112 mask 18 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 14112 mask 18 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 14112 mask 18 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 14112 mask 18 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 14112 mask 18 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 14112 mask 18 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 14112 mask 18 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 14112 mask 18 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 14112 mask 18 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 14112 mask 18 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 14112 mask 18 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 14112 mask 18 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 14112 mask 18 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 14112 mask 18 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 14112 mask 18 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 14112 mask 18 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 14112 mask 18 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 14112 mask 18 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 14112 mask 18 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 14112 mask 18 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 14112 mask 18 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 14112 mask 18 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 14112 mask 19 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 14112 mask 19 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 14112 mask 19 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 14112 mask 19 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 14112 mask 19 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 14112 mask 19 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 14112 mask 19 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 14112 mask 19 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 14112 mask 19 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 14112 mask 19 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 14112 mask 19 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 14112 mask 19 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 14112 mask 19 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 14112 mask 19 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 14112 mask 19 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 14112 mask 19 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 14112 mask 19 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 14112 mask 19 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 14112 mask 19 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 14112 mask 19 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 14112 mask 19 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 14112 mask 19 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 14112 mask 19 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 14112 mask 19 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 14112 mask 19 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 14112 mask 19 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 14112 mask 19 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 14112 mask 19 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 14112 mask 19 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 14112 mask 19 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 14112 mask 19 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 14112 mask 19 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 14112 mask 19 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 14112 mask 19 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 14112 mask 19 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 14112 mask 19 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 14112 mask 19 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 14112 mask 19 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 14112 mask 19 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 14112 mask 19 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 14112 mask 19 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 14112 mask 19 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 14112 mask 19 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 14112 mask 19 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 14112 mask 20 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 14112 mask 20 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 14112 mask 20 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 14112 mask 20 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 14112 mask 20 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 14112 mask 20 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 14112 mask 20 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 14112 mask 20 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 14112 mask 20 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 14112 mask 20 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 14112 mask 20 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 14112 mask 20 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 14112 mask 20 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 14112 mask 20 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 14112 mask 20 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 14112 mask 20 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 14112 mask 20 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 14112 mask 20 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 14112 mask 20 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 14112 mask 20 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 14112 mask 20 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 14112 mask 20 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 14112 mask 20 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 14112 mask 20 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 14112 mask 20 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 14112 mask 20 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 14112 mask 20 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 14112 mask 20 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 14112 mask 20 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 14112 mask 20 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 14112 mask 20 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 14112 mask 20 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 14112 mask 20 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 14112 mask 20 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 14112 mask 20 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 14112 mask 20 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 14112 mask 21 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 14112 mask 21 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 14112 mask 21 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 14112 mask 21 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 14112 mask 21 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 14112 mask 21 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 14112 mask 21 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 14112 mask 21 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 14112 mask 21 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 14112 mask 21 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 14112 mask 21 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 14112 mask 21 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 14112 mask 21 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 14112 mask 21 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 14112 mask 21 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 14112 mask 21 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 14112 mask 21 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 14112 mask 21 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 14112 mask 21 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 14112 mask 21 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 14112 mask 21 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 14112 mask 21 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 14112 mask 21 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 14112 mask 21 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 14112 mask 21 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 14112 mask 21 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 14112 mask 21 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 14112 mask 21 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 14112 mask 21 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 14112 mask 21 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 14112 mask 21 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 14112 mask 21 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 14112 mask 22 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 14112 mask 22 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 14112 mask 22 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 14112 mask 22 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 14112 mask 22 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 14112 mask 22 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 14112 mask 22 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 14112 mask 22 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 14112 mask 22 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 14112 mask 22 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 14112 mask 22 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 14112 mask 22 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 14112 mask 22 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 14112 mask 22 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 14112 mask 22 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 14112 mask 22 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 14112 mask 22 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 14112 mask 22 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 14112 mask 22 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 14112 mask 22 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 14112 mask 22 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 14112 mask 22 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 14112 mask 22 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 14112 mask 22 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 14112 mask 22 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 14112 mask 22 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 14112 mask 22 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 14112 mask 22 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 14112 mask 23 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 14112 mask 23 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 14112 mask 23 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 14112 mask 23 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 14112 mask 23 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 14112 mask 23 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 14112 mask 23 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 14112 mask 23 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 14112 mask 23 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 14112 mask 23 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 14112 mask 23 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 14112 mask 23 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 14112 mask 23 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 14112 mask 23 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 14112 mask 23 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 14112 mask 23 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 14112 mask 23 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 14112 mask 23 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 14112 mask 23 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 14112 mask 23 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 14112 mask 23 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 14112 mask 23 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 14112 mask 23 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 14112 mask 23 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 14112 mask 24 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 14112 mask 24 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 14112 mask 24 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 14112 mask 24 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 14112 mask 24 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 14112 mask 24 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 14112 mask 24 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 14112 mask 24 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 14112 mask 24 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 14112 mask 24 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 14112 mask 24 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 14112 mask 24 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 14112 mask 24 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 14112 mask 24 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 14112 mask 24 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 14112 mask 24 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 14112 mask 24 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 14112 mask 24 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 14112 mask 24 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 14112 mask 24 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 14112 mask 24 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 14112 mask 24 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 14112 mask 25 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 14112 mask 25 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 14112 mask 25 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 14112 mask 25 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 14112 mask 25 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 14112 mask 25 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 14112 mask 25 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 14112 mask 25 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 14112 mask 25 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 14112 mask 25 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 14112 mask 25 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 14112 mask 25 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 14112 mask 25 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 14112 mask 25 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 14112 mask 25 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 14112 mask 25 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 14112 mask 25 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 14112 mask 25 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 14112 mask 25 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 14112 mask 25 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 14112 mask 26 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 14112 mask 26 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 14112 mask 26 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 14112 mask 26 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 14112 mask 26 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 14112 mask 26 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 14112 mask 26 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 14112 mask 26 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 14112 mask 26 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 14112 mask 26 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 14112 mask 26 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 14112 mask 26 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 14112 mask 26 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 14112 mask 26 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 14112 mask 26 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 14112 mask 26 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 14112 mask 27 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 14112 mask 27 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 14112 mask 27 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 14112 mask 27 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 14112 mask 27 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 14112 mask 27 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 14112 mask 27 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 14112 mask 27 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 14112 mask 27 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 14112 mask 27 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 14112 mask 27 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 14112 mask 27 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 14112 mask 27 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 14112 mask 27 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 14112 mask 27 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 14112 mask 27 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 14112 mask 28 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 14112 mask 28 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 14112 mask 28 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 14112 mask 28 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 14112 mask 28 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 14112 mask 28 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 14112 mask 28 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 14112 mask 28 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 14112 mask 28 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 14112 mask 28 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 14112 mask 28 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 14112 mask 28 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 14112 mask 28 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 14112 mask 28 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z609 : State := eval% ((advance 14112 mask 29 z608).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step608 : advance 14112 mask 29 z608 = some z609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z610 : State := eval% ((advance 14112 mask 29 z609).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step609 : advance 14112 mask 29 z609 = some z610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z611 : State := eval% ((advance 14112 mask 29 z610).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step610 : advance 14112 mask 29 z610 = some z611 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z612 : State := eval% ((advance 14112 mask 29 z611).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step611 : advance 14112 mask 29 z611 = some z612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z613 : State := eval% ((advance 14112 mask 29 z612).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step612 : advance 14112 mask 29 z612 = some z613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z614 : State := eval% ((advance 14112 mask 29 z613).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step613 : advance 14112 mask 29 z613 = some z614 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z615 : State := eval% ((advance 14112 mask 30 z614).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step614 : advance 14112 mask 30 z614 = some z615 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z616 : State := eval% ((advance 14112 mask 30 z615).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step615 : advance 14112 mask 30 z615 = some z616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z617 : State := eval% ((advance 14112 mask 30 z616).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step616 : advance 14112 mask 30 z616 = some z617 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z618 : State := eval% ((advance 14112 mask 30 z617).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step617 : advance 14112 mask 30 z617 = some z618 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z619 : State := eval% ((advance 14112 mask 30 z618).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step618 : advance 14112 mask 30 z618 = some z619 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z620 : State := eval% ((advance 14112 mask 31 z619).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step619 : advance 14112 mask 31 z619 = some z620 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z621 : State := eval% ((advance 14112 mask 31 z620).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step620 : advance 14112 mask 31 z620 = some z621 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z622 : State := eval% ((advance 14112 mask 31 z621).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step621 : advance 14112 mask 31 z621 = some z622 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z623 : State := eval% ((advance 14112 mask 31 z622).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step622 : advance 14112 mask 31 z622 = some z623 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z624 : State := eval% ((advance 14112 mask 31 z623).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step623 : advance 14112 mask 31 z623 = some z624 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z625 : State := eval% ((advance 14112 mask 32 z624).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step624 : advance 14112 mask 32 z624 = some z625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z626 : State := eval% ((advance 14112 mask 32 z625).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step625 : advance 14112 mask 32 z625 = some z626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z627 : State := eval% ((advance 14112 mask 32 z626).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step626 : advance 14112 mask 32 z626 = some z627 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z628 : State := eval% ((advance 14112 mask 32 z627).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step627 : advance 14112 mask 32 z627 = some z628 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z629 : State := eval% ((advance 14112 mask 32 z628).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step628 : advance 14112 mask 32 z628 = some z629 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z630 : State := eval% ((advance 14112 mask 33 z629).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step629 : advance 14112 mask 33 z629 = some z630 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z631 : State := eval% ((advance 14112 mask 33 z630).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step630 : advance 14112 mask 33 z630 = some z631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z632 : State := eval% ((advance 14112 mask 33 z631).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step631 : advance 14112 mask 33 z631 = some z632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z633 : State := eval% ((advance 14112 mask 33 z632).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step632 : advance 14112 mask 33 z632 = some z633 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z634 : State := eval% ((advance 14112 mask 34 z633).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step633 : advance 14112 mask 34 z633 = some z634 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z635 : State := eval% ((advance 14112 mask 34 z634).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step634 : advance 14112 mask 34 z634 = some z635 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z636 : State := eval% ((advance 14112 mask 34 z635).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step635 : advance 14112 mask 34 z635 = some z636 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z637 : State := eval% ((advance 14112 mask 34 z636).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step636 : advance 14112 mask 34 z636 = some z637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z638 : State := eval% ((advance 14112 mask 35 z637).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step637 : advance 14112 mask 35 z637 = some z638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z639 : State := eval% ((advance 14112 mask 35 z638).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step638 : advance 14112 mask 35 z638 = some z639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z640 : State := eval% ((advance 14112 mask 35 z639).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step639 : advance 14112 mask 35 z639 = some z640 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z641 : State := eval% ((advance 14112 mask 35 z640).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step640 : advance 14112 mask 35 z640 = some z641 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z642 : State := eval% ((advance 14112 mask 36 z641).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step641 : advance 14112 mask 36 z641 = some z642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z643 : State := eval% ((advance 14112 mask 36 z642).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step642 : advance 14112 mask 36 z642 = some z643 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z644 : State := eval% ((advance 14112 mask 36 z643).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step643 : advance 14112 mask 36 z643 = some z644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z645 : State := eval% ((advance 14112 mask 37 z644).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step644 : advance 14112 mask 37 z644 = some z645 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z646 : State := eval% ((advance 14112 mask 37 z645).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step645 : advance 14112 mask 37 z645 = some z646 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z647 : State := eval% ((advance 14112 mask 37 z646).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step646 : advance 14112 mask 37 z646 = some z647 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z648 : State := eval% ((advance 14112 mask 38 z647).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step647 : advance 14112 mask 38 z647 = some z648 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z649 : State := eval% ((advance 14112 mask 38 z648).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step648 : advance 14112 mask 38 z648 = some z649 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z650 : State := eval% ((advance 14112 mask 38 z649).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step649 : advance 14112 mask 38 z649 = some z650 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z651 : State := eval% ((advance 14112 mask 39 z650).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step650 : advance 14112 mask 39 z650 = some z651 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z652 : State := eval% ((advance 14112 mask 39 z651).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step651 : advance 14112 mask 39 z651 = some z652 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z653 : State := eval% ((advance 14112 mask 40 z652).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step652 : advance 14112 mask 40 z652 = some z653 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z654 : State := eval% ((advance 14112 mask 40 z653).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step653 : advance 14112 mask 40 z653 = some z654 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z655 : State := eval% ((advance 14112 mask 40 z654).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step654 : advance 14112 mask 40 z654 = some z655 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z656 : State := eval% ((advance 14112 mask 41 z655).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step655 : advance 14112 mask 41 z655 = some z656 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z657 : State := eval% ((advance 14112 mask 41 z656).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step656 : advance 14112 mask 41 z656 = some z657 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z658 : State := eval% ((advance 14112 mask 42 z657).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step657 : advance 14112 mask 42 z657 = some z658 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z659 : State := eval% ((advance 14112 mask 42 z658).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step658 : advance 14112 mask 42 z658 = some z659 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z660 : State := eval% ((advance 14112 mask 43 z659).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step659 : advance 14112 mask 43 z659 = some z660 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z661 : State := eval% ((advance 14112 mask 43 z660).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step660 : advance 14112 mask 43 z660 = some z661 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z662 : State := eval% ((advance 14112 mask 44 z661).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step661 : advance 14112 mask 44 z661 = some z662 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z663 : State := eval% ((advance 14112 mask 44 z662).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step662 : advance 14112 mask 44 z662 = some z663 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z664 : State := eval% ((advance 14112 mask 45 z663).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step663 : advance 14112 mask 45 z663 = some z664 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z665 : State := eval% ((advance 14112 mask 46 z664).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step664 : advance 14112 mask 46 z664 = some z665 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z666 : State := eval% ((advance 14112 mask 46 z665).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step665 : advance 14112 mask 46 z665 = some z666 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z667 : State := eval% ((advance 14112 mask 47 z666).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step666 : advance 14112 mask 47 z666 = some z667 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z668 : State := eval% ((advance 14112 mask 48 z667).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step667 : advance 14112 mask 48 z667 = some z668 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z669 : State := eval% ((advance 14112 mask 48 z668).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step668 : advance 14112 mask 48 z668 = some z669 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z670 : State := eval% ((advance 14112 mask 49 z669).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step669 : advance 14112 mask 49 z669 = some z670 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z671 : State := eval% ((advance 14112 mask 50 z670).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step670 : advance 14112 mask 50 z670 = some z671 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z672 : State := eval% ((advance 14112 mask 51 z671).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step671 : advance 14112 mask 51 z671 = some z672 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z673 : State := eval% ((advance 14112 mask 52 z672).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step672 : advance 14112 mask 52 z672 = some z673 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z674 : State := eval% ((advance 14112 mask 52 z673).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step673 : advance 14112 mask 52 z673 = some z674 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z675 : State := eval% ((advance 14112 mask 53 z674).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step674 : advance 14112 mask 53 z674 = some z675 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z676 : State := eval% ((advance 14112 mask 54 z675).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step675 : advance 14112 mask 54 z675 = some z676 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z677 : State := eval% ((advance 14112 mask 56 z676).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step676 : advance 14112 mask 56 z676 = some z677 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z678 : State := eval% ((advance 14112 mask 57 z677).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step677 : advance 14112 mask 57 z677 = some z678 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z679 : State := eval% ((advance 14112 mask 58 z678).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step678 : advance 14112 mask 58 z678 = some z679 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z680 : State := eval% ((advance 14112 mask 59 z679).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step679 : advance 14112 mask 59 z679 = some z680 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z681 : State := eval% ((advance 14112 mask 61 z680).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step680 : advance 14112 mask 61 z680 = some z681 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z682 : State := eval% ((advance 14112 mask 62 z681).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step681 : advance 14112 mask 62 z681 = some z682 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z683 : State := eval% ((advance 14112 mask 64 z682).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step682 : advance 14112 mask 64 z682 = some z683 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z684 : State := eval% ((advance 14112 mask 65 z683).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step683 : advance 14112 mask 65 z683 = some z684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z685 : State := eval% ((advance 14112 mask 67 z684).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step684 : advance 14112 mask 67 z684 = some z685 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z686 : State := eval% ((advance 14112 mask 69 z685).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step685 : advance 14112 mask 69 z685 = some z686 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z687 : State := eval% ((advance 14112 mask 72 z686).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step686 : advance 14112 mask 72 z686 = some z687 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z688 : State := eval% ((advance 14112 mask 74 z687).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step687 : advance 14112 mask 74 z687 = some z688 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z689 : State := eval% ((advance 14112 mask 77 z688).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step688 : advance 14112 mask 77 z688 = some z689 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z690 : State := eval% ((advance 14112 mask 80 z689).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step689 : advance 14112 mask 80 z689 = some z690 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z691 : State := eval% ((advance 14112 mask 83 z690).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step690 : advance 14112 mask 83 z690 = some z691 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z692 : State := eval% ((advance 14112 mask 87 z691).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step691 : advance 14112 mask 87 z691 = some z692 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z693 : State := eval% ((advance 14112 mask 92 z692).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step692 : advance 14112 mask 92 z692 = some z693 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z694 : State := eval% ((advance 14112 mask 97 z693).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step693 : advance 14112 mask 97 z693 = some z694 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z695 : State := eval% ((advance 14112 mask 104 z694).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step694 : advance 14112 mask 104 z694 = some z695 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z696 : State := eval% ((advance 14112 mask 111 z695).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step695 : advance 14112 mask 111 z695 = some z696 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z697 : State := eval% ((advance 14112 mask 121 z696).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step696 : advance 14112 mask 121 z696 = some z697 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z698 : State := eval% ((advance 14112 mask 134 z697).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step697 : advance 14112 mask 134 z697 = some z698 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z699 : State := eval% ((advance 14112 mask 152 z698).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step698 : advance 14112 mask 152 z698 = some z699 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z700 : State := eval% ((advance 14112 mask 178 z699).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step699 : advance 14112 mask 178 z699 = some z700 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z701 : State := eval% ((advance 14112 mask 224 z700).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step700 : advance 14112 mask 224 z700 = some z701 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z702 : State := eval% ((advance 14112 mask 332 z701).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step701 : advance 14112 mask 332 z701 = some z702 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z703 : State := eval% ((advance 14112 mask 134 z702).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step702 : advance 14112 mask 134 z702 = some z703 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 14112 mask 1 z703 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 18 28 28 196 P 14503 ops=true :=
  PivotSteps.verify_of_pass 18 28 28 196 P 14503 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 14112 mask 10 14493 z0 z1 step0 (PivotSteps.append 14112 mask 10 14483 z1 z2 step1 (PivotSteps.append 14112 mask 10 14473 z2 z3 step2 (PivotSteps.append 14112 mask 10 14463 z3 z4 step3 (PivotSteps.append 14112 mask 10 14453 z4 z5 step4 (PivotSteps.append 14112 mask 10 14443 z5 z6 step5 (PivotSteps.append 14112 mask 10 14433 z6 z7 step6 (PivotSteps.append 14112 mask 10 14423 z7 z8 step7 (PivotSteps.append 14112 mask 10 14413 z8 z9 step8 (PivotSteps.append 14112 mask 10 14403 z9 z10 step9 (PivotSteps.append 14112 mask 10 14393 z10 z11 step10 (PivotSteps.append 14112 mask 10 14383 z11 z12 step11 (PivotSteps.append 14112 mask 10 14373 z12 z13 step12 (PivotSteps.append 14112 mask 10 14363 z13 z14 step13 (PivotSteps.append 14112 mask 10 14353 z14 z15 step14 (PivotSteps.append 14112 mask 10 14343 z15 z16 step15 (PivotSteps.append 14112 mask 10 14333 z16 z17 step16 (PivotSteps.append 14112 mask 10 14323 z17 z18 step17 (PivotSteps.append 14112 mask 10 14313 z18 z19 step18 (PivotSteps.append 14112 mask 10 14303 z19 z20 step19 (PivotSteps.append 14112 mask 10 14293 z20 z21 step20 (PivotSteps.append 14112 mask 10 14283 z21 z22 step21 (PivotSteps.append 14112 mask 10 14273 z22 z23 step22 (PivotSteps.append 14112 mask 10 14263 z23 z24 step23 (PivotSteps.append 14112 mask 10 14253 z24 z25 step24 (PivotSteps.append 14112 mask 10 14243 z25 z26 step25 (PivotSteps.append 14112 mask 10 14233 z26 z27 step26 (PivotSteps.append 14112 mask 10 14223 z27 z28 step27 (PivotSteps.append 14112 mask 10 14213 z28 z29 step28 (PivotSteps.append 14112 mask 10 14203 z29 z30 step29 (PivotSteps.append 14112 mask 10 14193 z30 z31 step30 (PivotSteps.append 14112 mask 10 14183 z31 z32 step31 (PivotSteps.append 14112 mask 10 14173 z32 z33 step32 (PivotSteps.append 14112 mask 10 14163 z33 z34 step33 (PivotSteps.append 14112 mask 10 14153 z34 z35 step34 (PivotSteps.append 14112 mask 10 14143 z35 z36 step35 (PivotSteps.append 14112 mask 10 14133 z36 z37 step36 (PivotSteps.append 14112 mask 10 14123 z37 z38 step37 (PivotSteps.append 14112 mask 10 14113 z38 z39 step38 (PivotSteps.append 14112 mask 10 14103 z39 z40 step39 (PivotSteps.append 14112 mask 11 14092 z40 z41 step40 (PivotSteps.append 14112 mask 11 14081 z41 z42 step41 (PivotSteps.append 14112 mask 11 14070 z42 z43 step42 (PivotSteps.append 14112 mask 11 14059 z43 z44 step43 (PivotSteps.append 14112 mask 11 14048 z44 z45 step44 (PivotSteps.append 14112 mask 11 14037 z45 z46 step45 (PivotSteps.append 14112 mask 11 14026 z46 z47 step46 (PivotSteps.append 14112 mask 11 14015 z47 z48 step47 (PivotSteps.append 14112 mask 11 14004 z48 z49 step48 (PivotSteps.append 14112 mask 11 13993 z49 z50 step49 (PivotSteps.append 14112 mask 11 13982 z50 z51 step50 (PivotSteps.append 14112 mask 11 13971 z51 z52 step51 (PivotSteps.append 14112 mask 11 13960 z52 z53 step52 (PivotSteps.append 14112 mask 11 13949 z53 z54 step53 (PivotSteps.append 14112 mask 11 13938 z54 z55 step54 (PivotSteps.append 14112 mask 11 13927 z55 z56 step55 (PivotSteps.append 14112 mask 11 13916 z56 z57 step56 (PivotSteps.append 14112 mask 11 13905 z57 z58 step57 (PivotSteps.append 14112 mask 11 13894 z58 z59 step58 (PivotSteps.append 14112 mask 11 13883 z59 z60 step59 (PivotSteps.append 14112 mask 11 13872 z60 z61 step60 (PivotSteps.append 14112 mask 11 13861 z61 z62 step61 (PivotSteps.append 14112 mask 11 13850 z62 z63 step62 (PivotSteps.append 14112 mask 11 13839 z63 z64 step63 (PivotSteps.append 14112 mask 11 13828 z64 z65 step64 (PivotSteps.append 14112 mask 11 13817 z65 z66 step65 (PivotSteps.append 14112 mask 11 13806 z66 z67 step66 (PivotSteps.append 14112 mask 11 13795 z67 z68 step67 (PivotSteps.append 14112 mask 11 13784 z68 z69 step68 (PivotSteps.append 14112 mask 11 13773 z69 z70 step69 (PivotSteps.append 14112 mask 11 13762 z70 z71 step70 (PivotSteps.append 14112 mask 11 13751 z71 z72 step71 (PivotSteps.append 14112 mask 11 13740 z72 z73 step72 (PivotSteps.append 14112 mask 11 13729 z73 z74 step73 (PivotSteps.append 14112 mask 11 13718 z74 z75 step74 (PivotSteps.append 14112 mask 11 13707 z75 z76 step75 (PivotSteps.append 14112 mask 11 13696 z76 z77 step76 (PivotSteps.append 14112 mask 11 13685 z77 z78 step77 (PivotSteps.append 14112 mask 11 13674 z78 z79 step78 (PivotSteps.append 14112 mask 11 13663 z79 z80 step79 (PivotSteps.append 14112 mask 11 13652 z80 z81 step80 (PivotSteps.append 14112 mask 11 13641 z81 z82 step81 (PivotSteps.append 14112 mask 11 13630 z82 z83 step82 (PivotSteps.append 14112 mask 11 13619 z83 z84 step83 (PivotSteps.append 14112 mask 11 13608 z84 z85 step84 (PivotSteps.append 14112 mask 11 13597 z85 z86 step85 (PivotSteps.append 14112 mask 11 13586 z86 z87 step86 (PivotSteps.append 14112 mask 11 13575 z87 z88 step87 (PivotSteps.append 14112 mask 11 13564 z88 z89 step88 (PivotSteps.append 14112 mask 11 13553 z89 z90 step89 (PivotSteps.append 14112 mask 11 13542 z90 z91 step90 (PivotSteps.append 14112 mask 11 13531 z91 z92 step91 (PivotSteps.append 14112 mask 11 13520 z92 z93 step92 (PivotSteps.append 14112 mask 11 13509 z93 z94 step93 (PivotSteps.append 14112 mask 11 13498 z94 z95 step94 (PivotSteps.append 14112 mask 11 13487 z95 z96 step95 (PivotSteps.append 14112 mask 11 13476 z96 z97 step96 (PivotSteps.append 14112 mask 11 13465 z97 z98 step97 (PivotSteps.append 14112 mask 11 13454 z98 z99 step98 (PivotSteps.append 14112 mask 11 13443 z99 z100 step99 (PivotSteps.append 14112 mask 11 13432 z100 z101 step100 (PivotSteps.append 14112 mask 11 13421 z101 z102 step101 (PivotSteps.append 14112 mask 11 13410 z102 z103 step102 (PivotSteps.append 14112 mask 11 13399 z103 z104 step103 (PivotSteps.append 14112 mask 11 13388 z104 z105 step104 (PivotSteps.append 14112 mask 11 13377 z105 z106 step105 (PivotSteps.append 14112 mask 11 13366 z106 z107 step106 (PivotSteps.append 14112 mask 11 13355 z107 z108 step107 (PivotSteps.append 14112 mask 11 13344 z108 z109 step108 (PivotSteps.append 14112 mask 11 13333 z109 z110 step109 (PivotSteps.append 14112 mask 11 13322 z110 z111 step110 (PivotSteps.append 14112 mask 11 13311 z111 z112 step111 (PivotSteps.append 14112 mask 11 13300 z112 z113 step112 (PivotSteps.append 14112 mask 11 13289 z113 z114 step113 (PivotSteps.append 14112 mask 11 13278 z114 z115 step114 (PivotSteps.append 14112 mask 11 13267 z115 z116 step115 (PivotSteps.append 14112 mask 11 13256 z116 z117 step116 (PivotSteps.append 14112 mask 11 13245 z117 z118 step117 (PivotSteps.append 14112 mask 11 13234 z118 z119 step118 (PivotSteps.append 14112 mask 11 13223 z119 z120 step119 (PivotSteps.append 14112 mask 11 13212 z120 z121 step120 (PivotSteps.append 14112 mask 11 13201 z121 z122 step121 (PivotSteps.append 14112 mask 11 13190 z122 z123 step122 (PivotSteps.append 14112 mask 11 13179 z123 z124 step123 (PivotSteps.append 14112 mask 11 13168 z124 z125 step124 (PivotSteps.append 14112 mask 11 13157 z125 z126 step125 (PivotSteps.append 14112 mask 11 13146 z126 z127 step126 (PivotSteps.append 14112 mask 11 13135 z127 z128 step127 (PivotSteps.append 14112 mask 11 13124 z128 z129 step128 (PivotSteps.append 14112 mask 11 13113 z129 z130 step129 (PivotSteps.append 14112 mask 11 13102 z130 z131 step130 (PivotSteps.append 14112 mask 11 13091 z131 z132 step131 (PivotSteps.append 14112 mask 11 13080 z132 z133 step132 (PivotSteps.append 14112 mask 11 13069 z133 z134 step133 (PivotSteps.append 14112 mask 11 13058 z134 z135 step134 (PivotSteps.append 14112 mask 11 13047 z135 z136 step135 (PivotSteps.append 14112 mask 11 13036 z136 z137 step136 (PivotSteps.append 14112 mask 11 13025 z137 z138 step137 (PivotSteps.append 14112 mask 11 13014 z138 z139 step138 (PivotSteps.append 14112 mask 11 13003 z139 z140 step139 (PivotSteps.append 14112 mask 11 12992 z140 z141 step140 (PivotSteps.append 14112 mask 11 12981 z141 z142 step141 (PivotSteps.append 14112 mask 11 12970 z142 z143 step142 (PivotSteps.append 14112 mask 11 12959 z143 z144 step143 (PivotSteps.append 14112 mask 11 12948 z144 z145 step144 (PivotSteps.append 14112 mask 11 12937 z145 z146 step145 (PivotSteps.append 14112 mask 11 12926 z146 z147 step146 (PivotSteps.append 14112 mask 12 12914 z147 z148 step147 (PivotSteps.append 14112 mask 12 12902 z148 z149 step148 (PivotSteps.append 14112 mask 12 12890 z149 z150 step149 (PivotSteps.append 14112 mask 12 12878 z150 z151 step150 (PivotSteps.append 14112 mask 12 12866 z151 z152 step151 (PivotSteps.append 14112 mask 12 12854 z152 z153 step152 (PivotSteps.append 14112 mask 12 12842 z153 z154 step153 (PivotSteps.append 14112 mask 12 12830 z154 z155 step154 (PivotSteps.append 14112 mask 12 12818 z155 z156 step155 (PivotSteps.append 14112 mask 12 12806 z156 z157 step156 (PivotSteps.append 14112 mask 12 12794 z157 z158 step157 (PivotSteps.append 14112 mask 12 12782 z158 z159 step158 (PivotSteps.append 14112 mask 12 12770 z159 z160 step159 (PivotSteps.append 14112 mask 12 12758 z160 z161 step160 (PivotSteps.append 14112 mask 12 12746 z161 z162 step161 (PivotSteps.append 14112 mask 12 12734 z162 z163 step162 (PivotSteps.append 14112 mask 12 12722 z163 z164 step163 (PivotSteps.append 14112 mask 12 12710 z164 z165 step164 (PivotSteps.append 14112 mask 12 12698 z165 z166 step165 (PivotSteps.append 14112 mask 12 12686 z166 z167 step166 (PivotSteps.append 14112 mask 12 12674 z167 z168 step167 (PivotSteps.append 14112 mask 12 12662 z168 z169 step168 (PivotSteps.append 14112 mask 12 12650 z169 z170 step169 (PivotSteps.append 14112 mask 12 12638 z170 z171 step170 (PivotSteps.append 14112 mask 12 12626 z171 z172 step171 (PivotSteps.append 14112 mask 12 12614 z172 z173 step172 (PivotSteps.append 14112 mask 12 12602 z173 z174 step173 (PivotSteps.append 14112 mask 12 12590 z174 z175 step174 (PivotSteps.append 14112 mask 12 12578 z175 z176 step175 (PivotSteps.append 14112 mask 12 12566 z176 z177 step176 (PivotSteps.append 14112 mask 12 12554 z177 z178 step177 (PivotSteps.append 14112 mask 12 12542 z178 z179 step178 (PivotSteps.append 14112 mask 12 12530 z179 z180 step179 (PivotSteps.append 14112 mask 12 12518 z180 z181 step180 (PivotSteps.append 14112 mask 12 12506 z181 z182 step181 (PivotSteps.append 14112 mask 12 12494 z182 z183 step182 (PivotSteps.append 14112 mask 12 12482 z183 z184 step183 (PivotSteps.append 14112 mask 12 12470 z184 z185 step184 (PivotSteps.append 14112 mask 12 12458 z185 z186 step185 (PivotSteps.append 14112 mask 12 12446 z186 z187 step186 (PivotSteps.append 14112 mask 12 12434 z187 z188 step187 (PivotSteps.append 14112 mask 12 12422 z188 z189 step188 (PivotSteps.append 14112 mask 12 12410 z189 z190 step189 (PivotSteps.append 14112 mask 12 12398 z190 z191 step190 (PivotSteps.append 14112 mask 12 12386 z191 z192 step191 (PivotSteps.append 14112 mask 12 12374 z192 z193 step192 (PivotSteps.append 14112 mask 12 12362 z193 z194 step193 (PivotSteps.append 14112 mask 12 12350 z194 z195 step194 (PivotSteps.append 14112 mask 12 12338 z195 z196 step195 (PivotSteps.append 14112 mask 12 12326 z196 z197 step196 (PivotSteps.append 14112 mask 12 12314 z197 z198 step197 (PivotSteps.append 14112 mask 12 12302 z198 z199 step198 (PivotSteps.append 14112 mask 12 12290 z199 z200 step199 (PivotSteps.append 14112 mask 12 12278 z200 z201 step200 (PivotSteps.append 14112 mask 12 12266 z201 z202 step201 (PivotSteps.append 14112 mask 12 12254 z202 z203 step202 (PivotSteps.append 14112 mask 12 12242 z203 z204 step203 (PivotSteps.append 14112 mask 12 12230 z204 z205 step204 (PivotSteps.append 14112 mask 12 12218 z205 z206 step205 (PivotSteps.append 14112 mask 12 12206 z206 z207 step206 (PivotSteps.append 14112 mask 12 12194 z207 z208 step207 (PivotSteps.append 14112 mask 12 12182 z208 z209 step208 (PivotSteps.append 14112 mask 12 12170 z209 z210 step209 (PivotSteps.append 14112 mask 12 12158 z210 z211 step210 (PivotSteps.append 14112 mask 12 12146 z211 z212 step211 (PivotSteps.append 14112 mask 12 12134 z212 z213 step212 (PivotSteps.append 14112 mask 12 12122 z213 z214 step213 (PivotSteps.append 14112 mask 12 12110 z214 z215 step214 (PivotSteps.append 14112 mask 12 12098 z215 z216 step215 (PivotSteps.append 14112 mask 12 12086 z216 z217 step216 (PivotSteps.append 14112 mask 12 12074 z217 z218 step217 (PivotSteps.append 14112 mask 12 12062 z218 z219 step218 (PivotSteps.append 14112 mask 12 12050 z219 z220 step219 (PivotSteps.append 14112 mask 12 12038 z220 z221 step220 (PivotSteps.append 14112 mask 12 12026 z221 z222 step221 (PivotSteps.append 14112 mask 12 12014 z222 z223 step222 (PivotSteps.append 14112 mask 12 12002 z223 z224 step223 (PivotSteps.append 14112 mask 12 11990 z224 z225 step224 (PivotSteps.append 14112 mask 12 11978 z225 z226 step225 (PivotSteps.append 14112 mask 12 11966 z226 z227 step226 (PivotSteps.append 14112 mask 12 11954 z227 z228 step227 (PivotSteps.append 14112 mask 12 11942 z228 z229 step228 (PivotSteps.append 14112 mask 12 11930 z229 z230 step229 (PivotSteps.append 14112 mask 13 11917 z230 z231 step230 (PivotSteps.append 14112 mask 13 11904 z231 z232 step231 (PivotSteps.append 14112 mask 13 11891 z232 z233 step232 (PivotSteps.append 14112 mask 13 11878 z233 z234 step233 (PivotSteps.append 14112 mask 13 11865 z234 z235 step234 (PivotSteps.append 14112 mask 13 11852 z235 z236 step235 (PivotSteps.append 14112 mask 13 11839 z236 z237 step236 (PivotSteps.append 14112 mask 13 11826 z237 z238 step237 (PivotSteps.append 14112 mask 13 11813 z238 z239 step238 (PivotSteps.append 14112 mask 13 11800 z239 z240 step239 (PivotSteps.append 14112 mask 13 11787 z240 z241 step240 (PivotSteps.append 14112 mask 13 11774 z241 z242 step241 (PivotSteps.append 14112 mask 13 11761 z242 z243 step242 (PivotSteps.append 14112 mask 13 11748 z243 z244 step243 (PivotSteps.append 14112 mask 13 11735 z244 z245 step244 (PivotSteps.append 14112 mask 13 11722 z245 z246 step245 (PivotSteps.append 14112 mask 13 11709 z246 z247 step246 (PivotSteps.append 14112 mask 13 11696 z247 z248 step247 (PivotSteps.append 14112 mask 13 11683 z248 z249 step248 (PivotSteps.append 14112 mask 13 11670 z249 z250 step249 (PivotSteps.append 14112 mask 13 11657 z250 z251 step250 (PivotSteps.append 14112 mask 13 11644 z251 z252 step251 (PivotSteps.append 14112 mask 13 11631 z252 z253 step252 (PivotSteps.append 14112 mask 13 11618 z253 z254 step253 (PivotSteps.append 14112 mask 13 11605 z254 z255 step254 (PivotSteps.append 14112 mask 13 11592 z255 z256 step255 (PivotSteps.append 14112 mask 13 11579 z256 z257 step256 (PivotSteps.append 14112 mask 13 11566 z257 z258 step257 (PivotSteps.append 14112 mask 13 11553 z258 z259 step258 (PivotSteps.append 14112 mask 13 11540 z259 z260 step259 (PivotSteps.append 14112 mask 13 11527 z260 z261 step260 (PivotSteps.append 14112 mask 13 11514 z261 z262 step261 (PivotSteps.append 14112 mask 13 11501 z262 z263 step262 (PivotSteps.append 14112 mask 13 11488 z263 z264 step263 (PivotSteps.append 14112 mask 13 11475 z264 z265 step264 (PivotSteps.append 14112 mask 13 11462 z265 z266 step265 (PivotSteps.append 14112 mask 13 11449 z266 z267 step266 (PivotSteps.append 14112 mask 13 11436 z267 z268 step267 (PivotSteps.append 14112 mask 13 11423 z268 z269 step268 (PivotSteps.append 14112 mask 13 11410 z269 z270 step269 (PivotSteps.append 14112 mask 13 11397 z270 z271 step270 (PivotSteps.append 14112 mask 13 11384 z271 z272 step271 (PivotSteps.append 14112 mask 13 11371 z272 z273 step272 (PivotSteps.append 14112 mask 13 11358 z273 z274 step273 (PivotSteps.append 14112 mask 13 11345 z274 z275 step274 (PivotSteps.append 14112 mask 13 11332 z275 z276 step275 (PivotSteps.append 14112 mask 13 11319 z276 z277 step276 (PivotSteps.append 14112 mask 13 11306 z277 z278 step277 (PivotSteps.append 14112 mask 13 11293 z278 z279 step278 (PivotSteps.append 14112 mask 13 11280 z279 z280 step279 (PivotSteps.append 14112 mask 13 11267 z280 z281 step280 (PivotSteps.append 14112 mask 13 11254 z281 z282 step281 (PivotSteps.append 14112 mask 13 11241 z282 z283 step282 (PivotSteps.append 14112 mask 13 11228 z283 z284 step283 (PivotSteps.append 14112 mask 13 11215 z284 z285 step284 (PivotSteps.append 14112 mask 13 11202 z285 z286 step285 (PivotSteps.append 14112 mask 13 11189 z286 z287 step286 (PivotSteps.append 14112 mask 13 11176 z287 z288 step287 (PivotSteps.append 14112 mask 13 11163 z288 z289 step288 (PivotSteps.append 14112 mask 13 11150 z289 z290 step289 (PivotSteps.append 14112 mask 13 11137 z290 z291 step290 (PivotSteps.append 14112 mask 13 11124 z291 z292 step291 (PivotSteps.append 14112 mask 13 11111 z292 z293 step292 (PivotSteps.append 14112 mask 13 11098 z293 z294 step293 (PivotSteps.append 14112 mask 13 11085 z294 z295 step294 (PivotSteps.append 14112 mask 14 11071 z295 z296 step295 (PivotSteps.append 14112 mask 14 11057 z296 z297 step296 (PivotSteps.append 14112 mask 14 11043 z297 z298 step297 (PivotSteps.append 14112 mask 14 11029 z298 z299 step298 (PivotSteps.append 14112 mask 14 11015 z299 z300 step299 (PivotSteps.append 14112 mask 14 11001 z300 z301 step300 (PivotSteps.append 14112 mask 14 10987 z301 z302 step301 (PivotSteps.append 14112 mask 14 10973 z302 z303 step302 (PivotSteps.append 14112 mask 14 10959 z303 z304 step303 (PivotSteps.append 14112 mask 14 10945 z304 z305 step304 (PivotSteps.append 14112 mask 14 10931 z305 z306 step305 (PivotSteps.append 14112 mask 14 10917 z306 z307 step306 (PivotSteps.append 14112 mask 14 10903 z307 z308 step307 (PivotSteps.append 14112 mask 14 10889 z308 z309 step308 (PivotSteps.append 14112 mask 14 10875 z309 z310 step309 (PivotSteps.append 14112 mask 14 10861 z310 z311 step310 (PivotSteps.append 14112 mask 14 10847 z311 z312 step311 (PivotSteps.append 14112 mask 14 10833 z312 z313 step312 (PivotSteps.append 14112 mask 14 10819 z313 z314 step313 (PivotSteps.append 14112 mask 14 10805 z314 z315 step314 (PivotSteps.append 14112 mask 14 10791 z315 z316 step315 (PivotSteps.append 14112 mask 14 10777 z316 z317 step316 (PivotSteps.append 14112 mask 14 10763 z317 z318 step317 (PivotSteps.append 14112 mask 14 10749 z318 z319 step318 (PivotSteps.append 14112 mask 14 10735 z319 z320 step319 (PivotSteps.append 14112 mask 14 10721 z320 z321 step320 (PivotSteps.append 14112 mask 14 10707 z321 z322 step321 (PivotSteps.append 14112 mask 14 10693 z322 z323 step322 (PivotSteps.append 14112 mask 14 10679 z323 z324 step323 (PivotSteps.append 14112 mask 14 10665 z324 z325 step324 (PivotSteps.append 14112 mask 14 10651 z325 z326 step325 (PivotSteps.append 14112 mask 14 10637 z326 z327 step326 (PivotSteps.append 14112 mask 14 10623 z327 z328 step327 (PivotSteps.append 14112 mask 14 10609 z328 z329 step328 (PivotSteps.append 14112 mask 14 10595 z329 z330 step329 (PivotSteps.append 14112 mask 14 10581 z330 z331 step330 (PivotSteps.append 14112 mask 14 10567 z331 z332 step331 (PivotSteps.append 14112 mask 14 10553 z332 z333 step332 (PivotSteps.append 14112 mask 14 10539 z333 z334 step333 (PivotSteps.append 14112 mask 14 10525 z334 z335 step334 (PivotSteps.append 14112 mask 14 10511 z335 z336 step335 (PivotSteps.append 14112 mask 14 10497 z336 z337 step336 (PivotSteps.append 14112 mask 14 10483 z337 z338 step337 (PivotSteps.append 14112 mask 14 10469 z338 z339 step338 (PivotSteps.append 14112 mask 14 10455 z339 z340 step339 (PivotSteps.append 14112 mask 14 10441 z340 z341 step340 (PivotSteps.append 14112 mask 14 10427 z341 z342 step341 (PivotSteps.append 14112 mask 14 10413 z342 z343 step342 (PivotSteps.append 14112 mask 14 10399 z343 z344 step343 (PivotSteps.append 14112 mask 14 10385 z344 z345 step344 (PivotSteps.append 14112 mask 14 10371 z345 z346 step345 (PivotSteps.append 14112 mask 14 10357 z346 z347 step346 (PivotSteps.append 14112 mask 14 10343 z347 z348 step347 (PivotSteps.append 14112 mask 15 10328 z348 z349 step348 (PivotSteps.append 14112 mask 15 10313 z349 z350 step349 (PivotSteps.append 14112 mask 15 10298 z350 z351 step350 (PivotSteps.append 14112 mask 15 10283 z351 z352 step351 (PivotSteps.append 14112 mask 15 10268 z352 z353 step352 (PivotSteps.append 14112 mask 15 10253 z353 z354 step353 (PivotSteps.append 14112 mask 15 10238 z354 z355 step354 (PivotSteps.append 14112 mask 15 10223 z355 z356 step355 (PivotSteps.append 14112 mask 15 10208 z356 z357 step356 (PivotSteps.append 14112 mask 15 10193 z357 z358 step357 (PivotSteps.append 14112 mask 15 10178 z358 z359 step358 (PivotSteps.append 14112 mask 15 10163 z359 z360 step359 (PivotSteps.append 14112 mask 15 10148 z360 z361 step360 (PivotSteps.append 14112 mask 15 10133 z361 z362 step361 (PivotSteps.append 14112 mask 15 10118 z362 z363 step362 (PivotSteps.append 14112 mask 15 10103 z363 z364 step363 (PivotSteps.append 14112 mask 15 10088 z364 z365 step364 (PivotSteps.append 14112 mask 15 10073 z365 z366 step365 (PivotSteps.append 14112 mask 15 10058 z366 z367 step366 (PivotSteps.append 14112 mask 15 10043 z367 z368 step367 (PivotSteps.append 14112 mask 15 10028 z368 z369 step368 (PivotSteps.append 14112 mask 15 10013 z369 z370 step369 (PivotSteps.append 14112 mask 15 9998 z370 z371 step370 (PivotSteps.append 14112 mask 15 9983 z371 z372 step371 (PivotSteps.append 14112 mask 15 9968 z372 z373 step372 (PivotSteps.append 14112 mask 15 9953 z373 z374 step373 (PivotSteps.append 14112 mask 15 9938 z374 z375 step374 (PivotSteps.append 14112 mask 15 9923 z375 z376 step375 (PivotSteps.append 14112 mask 15 9908 z376 z377 step376 (PivotSteps.append 14112 mask 15 9893 z377 z378 step377 (PivotSteps.append 14112 mask 15 9878 z378 z379 step378 (PivotSteps.append 14112 mask 15 9863 z379 z380 step379 (PivotSteps.append 14112 mask 15 9848 z380 z381 step380 (PivotSteps.append 14112 mask 15 9833 z381 z382 step381 (PivotSteps.append 14112 mask 15 9818 z382 z383 step382 (PivotSteps.append 14112 mask 15 9803 z383 z384 step383 (PivotSteps.append 14112 mask 15 9788 z384 z385 step384 (PivotSteps.append 14112 mask 15 9773 z385 z386 step385 (PivotSteps.append 14112 mask 15 9758 z386 z387 step386 (PivotSteps.append 14112 mask 15 9743 z387 z388 step387 (PivotSteps.append 14112 mask 15 9728 z388 z389 step388 (PivotSteps.append 14112 mask 15 9713 z389 z390 step389 (PivotSteps.append 14112 mask 15 9698 z390 z391 step390 (PivotSteps.append 14112 mask 16 9682 z391 z392 step391 (PivotSteps.append 14112 mask 16 9666 z392 z393 step392 (PivotSteps.append 14112 mask 16 9650 z393 z394 step393 (PivotSteps.append 14112 mask 16 9634 z394 z395 step394 (PivotSteps.append 14112 mask 16 9618 z395 z396 step395 (PivotSteps.append 14112 mask 16 9602 z396 z397 step396 (PivotSteps.append 14112 mask 16 9586 z397 z398 step397 (PivotSteps.append 14112 mask 16 9570 z398 z399 step398 (PivotSteps.append 14112 mask 16 9554 z399 z400 step399 (PivotSteps.append 14112 mask 16 9538 z400 z401 step400 (PivotSteps.append 14112 mask 16 9522 z401 z402 step401 (PivotSteps.append 14112 mask 16 9506 z402 z403 step402 (PivotSteps.append 14112 mask 16 9490 z403 z404 step403 (PivotSteps.append 14112 mask 16 9474 z404 z405 step404 (PivotSteps.append 14112 mask 16 9458 z405 z406 step405 (PivotSteps.append 14112 mask 16 9442 z406 z407 step406 (PivotSteps.append 14112 mask 16 9426 z407 z408 step407 (PivotSteps.append 14112 mask 16 9410 z408 z409 step408 (PivotSteps.append 14112 mask 16 9394 z409 z410 step409 (PivotSteps.append 14112 mask 16 9378 z410 z411 step410 (PivotSteps.append 14112 mask 16 9362 z411 z412 step411 (PivotSteps.append 14112 mask 16 9346 z412 z413 step412 (PivotSteps.append 14112 mask 16 9330 z413 z414 step413 (PivotSteps.append 14112 mask 16 9314 z414 z415 step414 (PivotSteps.append 14112 mask 16 9298 z415 z416 step415 (PivotSteps.append 14112 mask 16 9282 z416 z417 step416 (PivotSteps.append 14112 mask 16 9266 z417 z418 step417 (PivotSteps.append 14112 mask 16 9250 z418 z419 step418 (PivotSteps.append 14112 mask 16 9234 z419 z420 step419 (PivotSteps.append 14112 mask 16 9218 z420 z421 step420 (PivotSteps.append 14112 mask 16 9202 z421 z422 step421 (PivotSteps.append 14112 mask 16 9186 z422 z423 step422 (PivotSteps.append 14112 mask 16 9170 z423 z424 step423 (PivotSteps.append 14112 mask 16 9154 z424 z425 step424 (PivotSteps.append 14112 mask 16 9138 z425 z426 step425 (PivotSteps.append 14112 mask 16 9122 z426 z427 step426 (PivotSteps.append 14112 mask 17 9105 z427 z428 step427 (PivotSteps.append 14112 mask 17 9088 z428 z429 step428 (PivotSteps.append 14112 mask 17 9071 z429 z430 step429 (PivotSteps.append 14112 mask 17 9054 z430 z431 step430 (PivotSteps.append 14112 mask 17 9037 z431 z432 step431 (PivotSteps.append 14112 mask 17 9020 z432 z433 step432 (PivotSteps.append 14112 mask 17 9003 z433 z434 step433 (PivotSteps.append 14112 mask 17 8986 z434 z435 step434 (PivotSteps.append 14112 mask 17 8969 z435 z436 step435 (PivotSteps.append 14112 mask 17 8952 z436 z437 step436 (PivotSteps.append 14112 mask 17 8935 z437 z438 step437 (PivotSteps.append 14112 mask 17 8918 z438 z439 step438 (PivotSteps.append 14112 mask 17 8901 z439 z440 step439 (PivotSteps.append 14112 mask 17 8884 z440 z441 step440 (PivotSteps.append 14112 mask 17 8867 z441 z442 step441 (PivotSteps.append 14112 mask 17 8850 z442 z443 step442 (PivotSteps.append 14112 mask 17 8833 z443 z444 step443 (PivotSteps.append 14112 mask 17 8816 z444 z445 step444 (PivotSteps.append 14112 mask 17 8799 z445 z446 step445 (PivotSteps.append 14112 mask 17 8782 z446 z447 step446 (PivotSteps.append 14112 mask 17 8765 z447 z448 step447 (PivotSteps.append 14112 mask 17 8748 z448 z449 step448 (PivotSteps.append 14112 mask 17 8731 z449 z450 step449 (PivotSteps.append 14112 mask 17 8714 z450 z451 step450 (PivotSteps.append 14112 mask 17 8697 z451 z452 step451 (PivotSteps.append 14112 mask 17 8680 z452 z453 step452 (PivotSteps.append 14112 mask 17 8663 z453 z454 step453 (PivotSteps.append 14112 mask 17 8646 z454 z455 step454 (PivotSteps.append 14112 mask 17 8629 z455 z456 step455 (PivotSteps.append 14112 mask 17 8612 z456 z457 step456 (PivotSteps.append 14112 mask 18 8594 z457 z458 step457 (PivotSteps.append 14112 mask 18 8576 z458 z459 step458 (PivotSteps.append 14112 mask 18 8558 z459 z460 step459 (PivotSteps.append 14112 mask 18 8540 z460 z461 step460 (PivotSteps.append 14112 mask 18 8522 z461 z462 step461 (PivotSteps.append 14112 mask 18 8504 z462 z463 step462 (PivotSteps.append 14112 mask 18 8486 z463 z464 step463 (PivotSteps.append 14112 mask 18 8468 z464 z465 step464 (PivotSteps.append 14112 mask 18 8450 z465 z466 step465 (PivotSteps.append 14112 mask 18 8432 z466 z467 step466 (PivotSteps.append 14112 mask 18 8414 z467 z468 step467 (PivotSteps.append 14112 mask 18 8396 z468 z469 step468 (PivotSteps.append 14112 mask 18 8378 z469 z470 step469 (PivotSteps.append 14112 mask 18 8360 z470 z471 step470 (PivotSteps.append 14112 mask 18 8342 z471 z472 step471 (PivotSteps.append 14112 mask 18 8324 z472 z473 step472 (PivotSteps.append 14112 mask 18 8306 z473 z474 step473 (PivotSteps.append 14112 mask 18 8288 z474 z475 step474 (PivotSteps.append 14112 mask 18 8270 z475 z476 step475 (PivotSteps.append 14112 mask 18 8252 z476 z477 step476 (PivotSteps.append 14112 mask 18 8234 z477 z478 step477 (PivotSteps.append 14112 mask 18 8216 z478 z479 step478 (PivotSteps.append 14112 mask 18 8198 z479 z480 step479 (PivotSteps.append 14112 mask 18 8180 z480 z481 step480 (PivotSteps.append 14112 mask 18 8162 z481 z482 step481 (PivotSteps.append 14112 mask 19 8143 z482 z483 step482 (PivotSteps.append 14112 mask 19 8124 z483 z484 step483 (PivotSteps.append 14112 mask 19 8105 z484 z485 step484 (PivotSteps.append 14112 mask 19 8086 z485 z486 step485 (PivotSteps.append 14112 mask 19 8067 z486 z487 step486 (PivotSteps.append 14112 mask 19 8048 z487 z488 step487 (PivotSteps.append 14112 mask 19 8029 z488 z489 step488 (PivotSteps.append 14112 mask 19 8010 z489 z490 step489 (PivotSteps.append 14112 mask 19 7991 z490 z491 step490 (PivotSteps.append 14112 mask 19 7972 z491 z492 step491 (PivotSteps.append 14112 mask 19 7953 z492 z493 step492 (PivotSteps.append 14112 mask 19 7934 z493 z494 step493 (PivotSteps.append 14112 mask 19 7915 z494 z495 step494 (PivotSteps.append 14112 mask 19 7896 z495 z496 step495 (PivotSteps.append 14112 mask 19 7877 z496 z497 step496 (PivotSteps.append 14112 mask 19 7858 z497 z498 step497 (PivotSteps.append 14112 mask 19 7839 z498 z499 step498 (PivotSteps.append 14112 mask 19 7820 z499 z500 step499 (PivotSteps.append 14112 mask 19 7801 z500 z501 step500 (PivotSteps.append 14112 mask 19 7782 z501 z502 step501 (PivotSteps.append 14112 mask 19 7763 z502 z503 step502 (PivotSteps.append 14112 mask 19 7744 z503 z504 step503 (PivotSteps.append 14112 mask 20 7724 z504 z505 step504 (PivotSteps.append 14112 mask 20 7704 z505 z506 step505 (PivotSteps.append 14112 mask 20 7684 z506 z507 step506 (PivotSteps.append 14112 mask 20 7664 z507 z508 step507 (PivotSteps.append 14112 mask 20 7644 z508 z509 step508 (PivotSteps.append 14112 mask 20 7624 z509 z510 step509 (PivotSteps.append 14112 mask 20 7604 z510 z511 step510 (PivotSteps.append 14112 mask 20 7584 z511 z512 step511 (PivotSteps.append 14112 mask 20 7564 z512 z513 step512 (PivotSteps.append 14112 mask 20 7544 z513 z514 step513 (PivotSteps.append 14112 mask 20 7524 z514 z515 step514 (PivotSteps.append 14112 mask 20 7504 z515 z516 step515 (PivotSteps.append 14112 mask 20 7484 z516 z517 step516 (PivotSteps.append 14112 mask 20 7464 z517 z518 step517 (PivotSteps.append 14112 mask 20 7444 z518 z519 step518 (PivotSteps.append 14112 mask 20 7424 z519 z520 step519 (PivotSteps.append 14112 mask 20 7404 z520 z521 step520 (PivotSteps.append 14112 mask 20 7384 z521 z522 step521 (PivotSteps.append 14112 mask 21 7363 z522 z523 step522 (PivotSteps.append 14112 mask 21 7342 z523 z524 step523 (PivotSteps.append 14112 mask 21 7321 z524 z525 step524 (PivotSteps.append 14112 mask 21 7300 z525 z526 step525 (PivotSteps.append 14112 mask 21 7279 z526 z527 step526 (PivotSteps.append 14112 mask 21 7258 z527 z528 step527 (PivotSteps.append 14112 mask 21 7237 z528 z529 step528 (PivotSteps.append 14112 mask 21 7216 z529 z530 step529 (PivotSteps.append 14112 mask 21 7195 z530 z531 step530 (PivotSteps.append 14112 mask 21 7174 z531 z532 step531 (PivotSteps.append 14112 mask 21 7153 z532 z533 step532 (PivotSteps.append 14112 mask 21 7132 z533 z534 step533 (PivotSteps.append 14112 mask 21 7111 z534 z535 step534 (PivotSteps.append 14112 mask 21 7090 z535 z536 step535 (PivotSteps.append 14112 mask 21 7069 z536 z537 step536 (PivotSteps.append 14112 mask 21 7048 z537 z538 step537 (PivotSteps.append 14112 mask 22 7026 z538 z539 step538 (PivotSteps.append 14112 mask 22 7004 z539 z540 step539 (PivotSteps.append 14112 mask 22 6982 z540 z541 step540 (PivotSteps.append 14112 mask 22 6960 z541 z542 step541 (PivotSteps.append 14112 mask 22 6938 z542 z543 step542 (PivotSteps.append 14112 mask 22 6916 z543 z544 step543 (PivotSteps.append 14112 mask 22 6894 z544 z545 step544 (PivotSteps.append 14112 mask 22 6872 z545 z546 step545 (PivotSteps.append 14112 mask 22 6850 z546 z547 step546 (PivotSteps.append 14112 mask 22 6828 z547 z548 step547 (PivotSteps.append 14112 mask 22 6806 z548 z549 step548 (PivotSteps.append 14112 mask 22 6784 z549 z550 step549 (PivotSteps.append 14112 mask 22 6762 z550 z551 step550 (PivotSteps.append 14112 mask 22 6740 z551 z552 step551 (PivotSteps.append 14112 mask 23 6717 z552 z553 step552 (PivotSteps.append 14112 mask 23 6694 z553 z554 step553 (PivotSteps.append 14112 mask 23 6671 z554 z555 step554 (PivotSteps.append 14112 mask 23 6648 z555 z556 step555 (PivotSteps.append 14112 mask 23 6625 z556 z557 step556 (PivotSteps.append 14112 mask 23 6602 z557 z558 step557 (PivotSteps.append 14112 mask 23 6579 z558 z559 step558 (PivotSteps.append 14112 mask 23 6556 z559 z560 step559 (PivotSteps.append 14112 mask 23 6533 z560 z561 step560 (PivotSteps.append 14112 mask 23 6510 z561 z562 step561 (PivotSteps.append 14112 mask 23 6487 z562 z563 step562 (PivotSteps.append 14112 mask 23 6464 z563 z564 step563 (PivotSteps.append 14112 mask 24 6440 z564 z565 step564 (PivotSteps.append 14112 mask 24 6416 z565 z566 step565 (PivotSteps.append 14112 mask 24 6392 z566 z567 step566 (PivotSteps.append 14112 mask 24 6368 z567 z568 step567 (PivotSteps.append 14112 mask 24 6344 z568 z569 step568 (PivotSteps.append 14112 mask 24 6320 z569 z570 step569 (PivotSteps.append 14112 mask 24 6296 z570 z571 step570 (PivotSteps.append 14112 mask 24 6272 z571 z572 step571 (PivotSteps.append 14112 mask 24 6248 z572 z573 step572 (PivotSteps.append 14112 mask 24 6224 z573 z574 step573 (PivotSteps.append 14112 mask 24 6200 z574 z575 step574 (PivotSteps.append 14112 mask 25 6175 z575 z576 step575 (PivotSteps.append 14112 mask 25 6150 z576 z577 step576 (PivotSteps.append 14112 mask 25 6125 z577 z578 step577 (PivotSteps.append 14112 mask 25 6100 z578 z579 step578 (PivotSteps.append 14112 mask 25 6075 z579 z580 step579 (PivotSteps.append 14112 mask 25 6050 z580 z581 step580 (PivotSteps.append 14112 mask 25 6025 z581 z582 step581 (PivotSteps.append 14112 mask 25 6000 z582 z583 step582 (PivotSteps.append 14112 mask 25 5975 z583 z584 step583 (PivotSteps.append 14112 mask 25 5950 z584 z585 step584 (PivotSteps.append 14112 mask 26 5924 z585 z586 step585 (PivotSteps.append 14112 mask 26 5898 z586 z587 step586 (PivotSteps.append 14112 mask 26 5872 z587 z588 step587 (PivotSteps.append 14112 mask 26 5846 z588 z589 step588 (PivotSteps.append 14112 mask 26 5820 z589 z590 step589 (PivotSteps.append 14112 mask 26 5794 z590 z591 step590 (PivotSteps.append 14112 mask 26 5768 z591 z592 step591 (PivotSteps.append 14112 mask 26 5742 z592 z593 step592 (PivotSteps.append 14112 mask 27 5715 z593 z594 step593 (PivotSteps.append 14112 mask 27 5688 z594 z595 step594 (PivotSteps.append 14112 mask 27 5661 z595 z596 step595 (PivotSteps.append 14112 mask 27 5634 z596 z597 step596 (PivotSteps.append 14112 mask 27 5607 z597 z598 step597 (PivotSteps.append 14112 mask 27 5580 z598 z599 step598 (PivotSteps.append 14112 mask 27 5553 z599 z600 step599 (PivotSteps.append 14112 mask 27 5526 z600 z601 step600 (PivotSteps.append 14112 mask 28 5498 z601 z602 step601 (PivotSteps.append 14112 mask 28 5470 z602 z603 step602 (PivotSteps.append 14112 mask 28 5442 z603 z604 step603 (PivotSteps.append 14112 mask 28 5414 z604 z605 step604 (PivotSteps.append 14112 mask 28 5386 z605 z606 step605 (PivotSteps.append 14112 mask 28 5358 z606 z607 step606 (PivotSteps.append 14112 mask 28 5330 z607 z608 step607 (PivotSteps.append 14112 mask 29 5301 z608 z609 step608 (PivotSteps.append 14112 mask 29 5272 z609 z610 step609 (PivotSteps.append 14112 mask 29 5243 z610 z611 step610 (PivotSteps.append 14112 mask 29 5214 z611 z612 step611 (PivotSteps.append 14112 mask 29 5185 z612 z613 step612 (PivotSteps.append 14112 mask 29 5156 z613 z614 step613 (PivotSteps.append 14112 mask 30 5126 z614 z615 step614 (PivotSteps.append 14112 mask 30 5096 z615 z616 step615 (PivotSteps.append 14112 mask 30 5066 z616 z617 step616 (PivotSteps.append 14112 mask 30 5036 z617 z618 step617 (PivotSteps.append 14112 mask 30 5006 z618 z619 step618 (PivotSteps.append 14112 mask 31 4975 z619 z620 step619 (PivotSteps.append 14112 mask 31 4944 z620 z621 step620 (PivotSteps.append 14112 mask 31 4913 z621 z622 step621 (PivotSteps.append 14112 mask 31 4882 z622 z623 step622 (PivotSteps.append 14112 mask 31 4851 z623 z624 step623 (PivotSteps.append 14112 mask 32 4819 z624 z625 step624 (PivotSteps.append 14112 mask 32 4787 z625 z626 step625 (PivotSteps.append 14112 mask 32 4755 z626 z627 step626 (PivotSteps.append 14112 mask 32 4723 z627 z628 step627 (PivotSteps.append 14112 mask 32 4691 z628 z629 step628 (PivotSteps.append 14112 mask 33 4658 z629 z630 step629 (PivotSteps.append 14112 mask 33 4625 z630 z631 step630 (PivotSteps.append 14112 mask 33 4592 z631 z632 step631 (PivotSteps.append 14112 mask 33 4559 z632 z633 step632 (PivotSteps.append 14112 mask 34 4525 z633 z634 step633 (PivotSteps.append 14112 mask 34 4491 z634 z635 step634 (PivotSteps.append 14112 mask 34 4457 z635 z636 step635 (PivotSteps.append 14112 mask 34 4423 z636 z637 step636 (PivotSteps.append 14112 mask 35 4388 z637 z638 step637 (PivotSteps.append 14112 mask 35 4353 z638 z639 step638 (PivotSteps.append 14112 mask 35 4318 z639 z640 step639 (PivotSteps.append 14112 mask 35 4283 z640 z641 step640 (PivotSteps.append 14112 mask 36 4247 z641 z642 step641 (PivotSteps.append 14112 mask 36 4211 z642 z643 step642 (PivotSteps.append 14112 mask 36 4175 z643 z644 step643 (PivotSteps.append 14112 mask 37 4138 z644 z645 step644 (PivotSteps.append 14112 mask 37 4101 z645 z646 step645 (PivotSteps.append 14112 mask 37 4064 z646 z647 step646 (PivotSteps.append 14112 mask 38 4026 z647 z648 step647 (PivotSteps.append 14112 mask 38 3988 z648 z649 step648 (PivotSteps.append 14112 mask 38 3950 z649 z650 step649 (PivotSteps.append 14112 mask 39 3911 z650 z651 step650 (PivotSteps.append 14112 mask 39 3872 z651 z652 step651 (PivotSteps.append 14112 mask 40 3832 z652 z653 step652 (PivotSteps.append 14112 mask 40 3792 z653 z654 step653 (PivotSteps.append 14112 mask 40 3752 z654 z655 step654 (PivotSteps.append 14112 mask 41 3711 z655 z656 step655 (PivotSteps.append 14112 mask 41 3670 z656 z657 step656 (PivotSteps.append 14112 mask 42 3628 z657 z658 step657 (PivotSteps.append 14112 mask 42 3586 z658 z659 step658 (PivotSteps.append 14112 mask 43 3543 z659 z660 step659 (PivotSteps.append 14112 mask 43 3500 z660 z661 step660 (PivotSteps.append 14112 mask 44 3456 z661 z662 step661 (PivotSteps.append 14112 mask 44 3412 z662 z663 step662 (PivotSteps.append 14112 mask 45 3367 z663 z664 step663 (PivotSteps.append 14112 mask 46 3321 z664 z665 step664 (PivotSteps.append 14112 mask 46 3275 z665 z666 step665 (PivotSteps.append 14112 mask 47 3228 z666 z667 step666 (PivotSteps.append 14112 mask 48 3180 z667 z668 step667 (PivotSteps.append 14112 mask 48 3132 z668 z669 step668 (PivotSteps.append 14112 mask 49 3083 z669 z670 step669 (PivotSteps.append 14112 mask 50 3033 z670 z671 step670 (PivotSteps.append 14112 mask 51 2982 z671 z672 step671 (PivotSteps.append 14112 mask 52 2930 z672 z673 step672 (PivotSteps.append 14112 mask 52 2878 z673 z674 step673 (PivotSteps.append 14112 mask 53 2825 z674 z675 step674 (PivotSteps.append 14112 mask 54 2771 z675 z676 step675 (PivotSteps.append 14112 mask 56 2715 z676 z677 step676 (PivotSteps.append 14112 mask 57 2658 z677 z678 step677 (PivotSteps.append 14112 mask 58 2600 z678 z679 step678 (PivotSteps.append 14112 mask 59 2541 z679 z680 step679 (PivotSteps.append 14112 mask 61 2480 z680 z681 step680 (PivotSteps.append 14112 mask 62 2418 z681 z682 step681 (PivotSteps.append 14112 mask 64 2354 z682 z683 step682 (PivotSteps.append 14112 mask 65 2289 z683 z684 step683 (PivotSteps.append 14112 mask 67 2222 z684 z685 step684 (PivotSteps.append 14112 mask 69 2153 z685 z686 step685 (PivotSteps.append 14112 mask 72 2081 z686 z687 step686 (PivotSteps.append 14112 mask 74 2007 z687 z688 step687 (PivotSteps.append 14112 mask 77 1930 z688 z689 step688 (PivotSteps.append 14112 mask 80 1850 z689 z690 step689 (PivotSteps.append 14112 mask 83 1767 z690 z691 step690 (PivotSteps.append 14112 mask 87 1680 z691 z692 step691 (PivotSteps.append 14112 mask 92 1588 z692 z693 step692 (PivotSteps.append 14112 mask 97 1491 z693 z694 step693 (PivotSteps.append 14112 mask 104 1387 z694 z695 step694 (PivotSteps.append 14112 mask 111 1276 z695 z696 step695 (PivotSteps.append 14112 mask 121 1155 z696 z697 step696 (PivotSteps.append 14112 mask 134 1021 z697 z698 step697 (PivotSteps.append 14112 mask 152 869 z698 z699 step698 (PivotSteps.append 14112 mask 178 691 z699 z700 step699 (PivotSteps.append 14112 mask 224 467 z700 z701 step700 (PivotSteps.append 14112 mask 332 135 z701 z702 step701 (PivotSteps.append 14112 mask 134 1 z702 z703 step702 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex14112

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness14112 : BoundedSquare 18 28 :=
  LiftTwo.bounded 18 28 Ex14112.P 14503 Ex14112.ops (by decide) (by decide) Ex14112.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness14112
