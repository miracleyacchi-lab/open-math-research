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
namespace Friedland.Binary.Ex14196
def P : Array Point := #[(1770881,42288473,29887080),(807918,22499621,4287338),(1589546,56712197,17396425),(1866977,12776109,47077954),(882003,16309845,10582167),(84902,1087770,29955029),(542988,49089411,35404834),(2024727,18189050,59387688),(1072221,7860750,32699841),(1019065,47334105,60937524),(849209,14794857,37675247),(1925677,24968537,40532237),(1643745,53323561,50699725),(1740328,11440839,4642),(636093,22316124,59315858),(2029624,28597177,2611219),(999497,54755002,33190882),(750884,4173666,21873726),(1223441,6751657,20941875),(1869948,52554194,56219568),(1904451,9821952,31332608),(458108,57399730,3345847),(1058406,46819885,54294149),(292079,14681646,55211800),(591057,3035607,58721352),(293069,54836016,65375904),(1585037,38511498,54520244),(198875,42560872,27859401),(1296814,61070141,12616554),(1676469,62848775,36813377),(525350,35849419,67069965),(2070433,40410978,64628371),(1907877,45673564,42485868),(1116867,4965848,65670839),(2061051,1791592,5601379),(1478854,8351277,56200211),(1699149,42614123,48691129),(1262281,12651405,8759167),(1891980,40690683,66224469),(308201,55706138,988466),(650427,38651549,26965471),(207122,8032628,63723057),(1530569,26253620,45534372),(154650,6142599,28016950),(1885001,24839671,21218289),(1783573,55958353,227688),(1434419,65801359,14329398),(692474,7787725,959074),(990156,2442229,48138809),(1174015,40634698,50650672),(211186,1452002,158214),(741955,13058778,65783105),(910525,64493718,55212571),(663113,65142032,45349614),(1281123,12413257,35456699),(1343066,48191770,41074784),(1914723,8314464,6562197),(428821,32160827,12781550),(2027121,14131551,7979506),(1158727,48798562,40826325),(1000363,53737195,43571466),(928396,4099338,13322209),(1814687,62878936,58629916),(1093358,45590219,20294798),(546292,1528913,18789324),(130610,36523021,46207138),(1688266,28562797,65667043),(1926161,41647760,12228655),(1150706,6811565,6723013),(1920980,56096478,31917344),(29448,17442929,57306817),(195606,4697910,61926029),(1509331,14819602,26621830),(1761799,4829939,42120148),(836394,43414451,5458999),(1489510,20203898,1466027),(1729826,23507831,18435734),(1646365,29264072,61329524),(1401219,12100930,30398852),(1311278,4096489,53675318),(2397,33798474,53173141),(1283242,31348647,7769824),(1035108,2642661,57804885),(1736575,40029426,17212671),(1819495,6772710,8953702),(698636,46930781,43860139),(511519,66319339,34954694),(1531506,26258102,54846278),(682003,13378541,43673324),(1475646,17457248,43281236),(1825511,24062239,23290334),(132088,60693165,7724858),(400697,49096732,58509792),(1923129,31555673,10364303),(1190157,56259144,18683767),(464947,60552612,57125733),(500414,61638288,1246503),(1684737,38236520,2838545),(2029079,11369893,2728867),(298833,46821658,13806692),(1684390,45140145,45700920),(1138733,13650929,17426118),(939461,64863999,37470620),(191294,51495876,21120048),(168708,3895733,63518712),(2082937,52925291,24621826),(671204,45379134,62977562),(1835192,10617202,38082119),(1065229,56735485,61059079),(2092899,10868554,57004806),(1956295,22972206,2818877),(1026109,35532414,56798253),(228711,16823343,50273587),(632180,7866021,64505236),(1156092,40049993,47065112),(610462,61835342,40775111),(1481767,29683193,43980591),(261748,44668051,33184372),(1148067,11731938,47805513),(697829,886090,43227736),(1708061,31650246,60579853),(1934098,45719973,30780445),(1133057,27508286,42959149),(426146,60404558,29221926),(2021316,38192510,24994647),(1676521,58707150,58479385),(1264972,34131577,36099790),(1147625,61573130,11964727),(1232323,20900788,13948182),(603262,43549190,25204675),(933210,23968044,39401326),(192167,26081340,19531062),(1250505,56214490,597074),(1673392,44131877,9291689),(807197,16839807,10134994),(664896,10295357,18211563),(1207228,37621244,22374659),(507736,46360331,22649985),(608866,834588,52990714),(385601,30732787,24642474),(397183,49766215,48217681),(1722742,5306553,6288605),(391601,22542979,22699974),(69149,49594533,52305784),(1285079,3066640,41643608),(2057935,36528664,2393470),(1377115,18849751,2765084),(545378,9048799,18094036),(999358,16114879,10996496),(144883,51148139,10027141),(188376,63963428,65895138),(1423388,32334869,39154746),(1588811,23637458,19430087),(273101,40945511,24220033),(1838721,19319160,26494042),(313630,45191342,66391003),(1936471,24105585,36808159),(81038,39612865,8700057),(1766768,63545775,19690211),(168293,59857318,7710568),(1883606,42530099,32082377),(1466587,57295829,49024484),(1935845,41679762,16086403),(1739296,8881475,62663176),(1133721,48024402,3238430),(1433401,20823719,20661462),(820608,26039396,12051870),(1757131,50230038,57514752),(1479087,27811121,35101307),(1100112,55626724,48899596),(578047,43676655,4755528),(1094274,5417237,20311885),(1702109,102289,27056224),(493883,39901383,56073465),(1781502,12905675,22046652),(451310,46881091,20080684),(1877033,22441318,27831497),(1424962,10742773,7291474),(1236903,16066934,6670644),(1730703,14971842,37636664),(1991802,42775150,60978977),(879595,30073853,32290927),(1215709,25410642,31809914),(577159,47670780,22621093),(944900,58748670,56428377),(1033174,45216289,53544442),(1384635,38127997,65513650),(1344688,58689229,54514454),(2089305,27810343,23062069),(1468480,2116982,8343297),(1922966,26995687,32150953),(2060369,58498005,7785170),(1663724,47098989,46949046),(749455,38082425,33402399),(172749,28066709,28624302),(680159,51820507,2538352),(1285100,44439214,20260376),(241906,47580590,22486967),(1020148,3139332,49308305),(1231185,11118260,46111205)]
def ops : ℕ := 0x40060008004000c00800140070034009002c00c002800e0044010003c012004c0140054017fffc0160060019006801b008801d00780200070021007c027008c028009002500a402600b002a00b402e00ac03100bc03000cc03500d003600dc03200e003a00ec03900f003d00f803f01040420103fff011004801240430114046011c04a012c04c014404d013804f01400520150055014c0570158058016405d016805b017005f017bfff01800610188069018c06501a0064019806701a806d01ac06e01b007001d006f01d407101c807301e407601dc07b01e807c01e007d020807e01fc0830220080021808b021008f0204089022bfff021408c0244087024808d0238090024c09402540970258098026c099026809c027409f02780a002880a1fffc0a402940a302ac0a6029c0a802a40aa02b00ad02b80af02c80b102d40b402d80b002cc0bb02e40b702e00ba02f40bf03000bc02f80c303040c403080c603200c5031c0c903280cc03340cf034c0cb03400cefffc0d203500d6035c0d103640d8036c0d503700da03780e1037c0dd03800e303900e503980e803880e703a7fff03a80eb03cc0ef03b00ed03b80f003c80f403c40fc03f40f503d80f803dc0fe03e80f903ec10004080ff041410304101010418109042010a043010d042c107044410f04401140438117044811304581150470118046411afffc11f047411e0484120046c124048c128049412204a8126049c12b04a412d04c012c04b812ffffc13104dc13204d013504cc13904e013604e813c04f413b04f813f05001410508143051c1460520144052814e052414b051414c0548150053414f05441530550155055c15905781560568158057c15c056c15dfffc16005901620584166058c165059c16805a416f05b417005a816b05b016e05c817105cc17405d417705e8176fffc17805f417f05e417b05f017e06001830608184061418a061c18606241810638188062c18d063c18c064419306401920654197065019f0658198066419a066c19c067819d06841a906881a0068c1a4069bfff06941aa069c1a806b01ab06b41ae06c01af06cc1b106c81b506d81b406f41ba06ec1c007041b906f01c2fffc1be06fc1b7070c1c507181c8071c1c407241cd073c1ca072c1cc07441d0074c1ce07481d4075c1d807681d507741d607641e10a901dc076c1df07901e0078c2a60a942b00a9c2a80aa82a90ab02ab077bfff0ab42ae0abc2b10acc2b20ad42b40ae02ba0ad82b90af42bc0aec2b70af82c00afc2c10b082c30b142c40b1bfff0b1c2ca0b202c90b2c2cd0b302d00b3c2ce0b442d20b4c2d40b542d90b5c2da0b582d80b6c2dc0b782e00b742e20b942e10b7c2e30b982e70b902ea0ba02f00bb02ed0bb82e90bac2f20bbc2f40be01e60bc42f50bcffff0bd82f90bdc2fa0bf02fe0bf43000bec3020c103030c043050bfc3060c1c30a0c2c3080c2430efffc3120c303130c5030d0c403150c603160c3c3190c443170c7431c0c7831a0c8031f0c6c3210c883250c8c3240c983270ca03290cb032a0cb432b0cbc3300cb83310cc83330cd43370cd83380ce4334079433afffc33c0cf833b0cf43410cfc3420d003450d1c3430d1034a0d243480d2c3460d3834c0d403520d4434d0d4c34ffffc3540d5c3560d683590d6c3580d7035d0d5435e0d843640d8c35f0d983650d883690d803730da036b0d9c36d0db836a0dbc36c0dd43720dc03710de43780dd83770dd037a0df037e0dec37d0e041e20dfc3800e0bfff0e0c3840e143890e1c3860e2838b0e3038d0e2038f0e4838e0e403930e503950e443970e603990e5839a0e6c39dfffc39e0e703a00e7c3a40e883a10e943a60e8c3ad0e9c3a80eac3a90eb03aa0eb83b00ecc3af0ec83b10ed83b40edc3b50ee43b80ee83bd0ef83bb0f003bf0ef03c10f083c40f143c6079c3cafffc3c90f203c30f1c3cb0f303cd0f383cf0f443d00f503d30f483d60f603d50f5c3d90f683dc0f6c3dd0f803defffc3e10f903e30f7c3e20f943e90f9c3e80fa83e60fac3ec0fb43f00fbc3ee0fc43f20fd03f50fcc3f60fdc3f80fe43fa0fec3fc0ff83ff10003fd1004403100840410144091018407102840810301e8fffc40d103840f1044410104c40b1050416104841710644151070418106841b10744211088420107c41e108c424fffc42510a042610c842710a442a10ac42c10c042d10bc43310b843110d443410d843710e043a10e443c10ec43d10f844010fc44311044441108445111c4491128448111844d112c44c114444e114845007a7fff1150453113c4551158457116045d116445a116c4601178461118845f11904631194466119c46b11a446a11a3fff11b046d11b846f11c447511c047611c847311d047811dc47911e847c11ec47d11fc48211f848012044851210487120c48b1218488152048a122448c1234549152854b1538550153454c153c55112381eafffc553155455415485581558557156455a157055b157455e158055f158c56615885641584567159456915a056bfffc56c15b456a15b857015c456f15c857415cc57515d857a15e0577160057915f057e15f457b160457f1614583161058716085861628588162458b163058e163c591164c58d16405921650596165c48f07affff1660595166459b167059a168059d168459e16885a316945a416a459f16985ab169c5aa16a05ae16b05af16b7fff16cc5b016d05b116dc5b216e45b516d85b816fc5ba16ec5bd16f85bc17045c217005ca170c5c517105c817245c6172c5c717345cc173c5ce17405d117485d417545d6174c5da17605d9176c5d712481ee177ffff17705dd17785e017845e2178c5e517985e417a45e8179c5ed17ac5ea17bc5ec17cc5ee17c45f217c05f6fffc5f717d05f817e45f517ec5fa17f05ff17f45fe1814601180060418086031820609181c60a181860b183460c183c610183861218546111850616184c6171860619186c61a187061d1878620187c49007b0622fffc62718846231890625189862818a462a18ac62c18c862d18b862f18c463018d063618cc63518dc63818e463afffc63c18fc63b18f863d1900643190864419146481904646191c649192c64a193864c193464f194865119406541958655194c6571960659196865c197465b198465e197c6601988663199066512441ed19a3fff19bc66619a866719a467219b466c19c066e19c467319ac67419dc67c19e067519d867919e867e19ec67d1a13fff19fc6811a006831a086851a2468a1a1868d1a1c68b1a2068c1a3868f1a546901a446921a4c6971a646941a5869d1a6869b1a706981a7869f1a806a11a986a41a886a31aa06a91a946a71ab049407c3fff1aa86ab1ab46ae1abc6b01ac46b31ad06b61ac86b51ae46ba1adc6bb1ae06bd1afc6bc1af86c01b086c11b0ffff1b106c51b186c71b206cb1b246ca1b346d01b446ce1b486d31b506d61b706cc1b686cf1b546d91b606d71b746db1b786df1b806e21b846e41b8c6e51ba06e61b9c6e91ba86eb1bb06f01bb46ee124c1effffc6ef1bd86f71bc86f11bd06f31bd46fa1be46fb1be06fc1bf46ff1bf87011c087031c1070a1c187051c1c7081c3470bfffc70c1c2470e1c3c7131c407161c487111c507191c547171c807181c6c71e1c6871c1c7471f1c887241ca07251c847231c987271ca472a1cac72c1cb872d1cc072f1fb07321cc47351cd049507c47361cdc733fffc7391ce07ef1fb87ed1fc87f01fc47f51fcc7f41fe07f61fdc7f91fec7fa1ff47fc1ff87ff20008022007fff200c80420188052024807202080c203480e2028811205080f202c81020548162048813205c81a206081b207081d206481e207c8202084823209c8222090826209482920a882820bc73b125c1f320b483020b3fff20ac82e20c883120d083320dc83820d883c20d483920e883b20f484020f88412114847211883f2110842fffc8432134848212484a213c84b214084c214484e2148853215c85421548562168858216485b217485c218485e217c862218086321bc86421a4865219886a21a086721b086b21c086d1cf049807d086efffc87121c887421cc87521d887821e487c21e887e21dc87b21f487f2208880220488522108832218887222488cfffc888223488e222888f2244890222c892224c8942254897225889a226089b2274899227089e227c8a022848a9228c8a222988a422948a722a88a822b08ab22b88b722bc8b022b48b122c873a12581f222dbfff22d48b322e08b422e48ba22ec8bc22fc8be22f48c023048c323088c523208c6231c8cb23288c923308c4fffc8d523348cf23388d923408d123488d323508d723588d823748da23708de236c8df23808e223948e123a08e7238c8e923908eb23b48ec23a88e623c08f123b88f223cc8ef23d48f423dc8f81cf449907d48fafffc8f923ec8fc23f490123fc8fe23d8904240c90024089052418907242490b2428908243090e243c90d2440911245ffff24489132450916246c91a246091c24549192474921247c92524789202488924248c92624b092724a492824a892b24b493424b892f24c493024cc93224d893524dc93a24ec93924f073e12681f6fffc93e24f493f24e09432504942251494425009492518948251c94d252894b253094e254c94f2558950254895afffc951255c9542554959256095b257095f257895d259496425849602598962258c96725a096925ac96a25b096e25c496d25bc97025d097325c897525e097625e497a25dc97c25f897b260097d1d0c49f07ec984fffc98225fc981260c98726209852638986262498a262c98c264898d263c99026589972650993266099a2670991265499e267499f2680999266c9a1fffc9a326889a826949ab26989a726a49ac26a89ae26b49af26c49b026e09b226d09b326d89ba26dc9b526f49bb26f09c126e49be26fc9c5271c9c2269070011701b8270ffff27189c827009cd27109c927289cb27309ce273c9d027449d627489d327509d727549d827689d927709e027749de276ffff27849df2a54a912a409e22a489e72a4ca942a58a972a60a992a6ca9e2a68a9d2a80a9c2a7caa52a84aa22a8caa62a90aa72aa0aaa2aacaa92ab0ab02ab4ab12ab8aaf2ac89e51d0449d07e4ab32ad0ab6fffcab52adcab92aecab82ae8abd2af0ac02af8abf2b08ac32b04ac42b18ac72b2cac52b24acc2b2bfff2b20acd2b40ace2b3cad12b48ad42b54ad32b5cad82b64ad62b68adb2b74ade2b80adc2b84adf2b88ae32b98ae42b94aeb2ba4ae72ba0aea2bb0aed2bb8aef2bc0af22bccaf12bd4af727a474512841fdfffcaf62bd0afa2be0afc2becafe2bf4af92bfcb002c08b062c04b032c14b072c10b082c30b092c28b0b2c3cb0efffcb102c34b112c48b132c6cb152c50b1c2c64b172c60b162c68b1e2c74b202c84b232c7cb272c90b282c88b2d2ca4b252cb0b262ca8b2b2cb8b2f2cc0b312cc8b352cccb372cd0b382cd89e41d0049c07e3fff2cf0b3a2ce4b3d2cecb402cf8b3f2d04b442d0cb452d08b472d20b492d18b4a2d30b4f2d2cb4e2d50b532d40b4dfffcb512d48b582d54b562d5cb5a2d64b5b2d70b5e2d80b622d7cb612d8cb5d2d90b652da4b662da0b672da8b6d2dacb6f2dc4b732dc0b6c2db8b742dc8b752ddcb762de8b7b2df0b7e278c73f126c1f7fffcb782dfcb7d2e00b812de4b822e10b852e1cb832e20b892e18b8c2e28b8e2e2cb8d2e3cb902e4cb912e48b94fffcb952e60b9e2e58b9b2e5cb992e68b9c2e74ba12e7cba02e88ba32e90ba52e98ba82e9cbaa2ea4bab2eb0bad2eb8baf2ec4bb02ec8bb32edcbb42ed4bb82ee4bb62eecbba2ef0bbf2ef49e81d104a007f0bc12efbfff2f00bc22f1cbc62f10bc32f20bc52f24bcb2f28bcc2f38bd02f3cbd12f54bcd2f48bd42f60bd32f58bd7fffcbd92f68bdb2f70bdf2f78bdd2f80be22f8cbe12f90be52f98be72fa0be92fa8bef2facbec2fb4bf12fb8bf32fc8bf52fc0bf62fecbf42fdcbf82fe4bfa2ff0bfd3004bfe2ffcc02279874212781fa3003fff3014c033018c073010c0d3028c0c3020c0b3040c0e3024c14304cc11303cc123058c1d3054c173060c1a3067fff3080c1c3078c21306cc22307cc233098c24309cc2530a4c2830acc2f30a8c2d30b0c3430b8c3030c4c3530c8c3330e0c3630e4c3730e8c3b30f8c4030f0c3d3114c4130fcc42310c9ed1d244a50804c46311cc483127fff3110c4c312cc4a3138c4f3134c523140c533144c563150c5a3154c573160c5d3178c593173fff317cc60316cc623184c64318cc653198c6731a0c6931b0c6b31a8c7131b4c6e31c0c7531bcc7331c8c7731d0c7831e4c7a31d8c7c31f8c8031ecc7f31f4c813208c833210c853224c8827a874612881fefffcc873218c8b3228c8d3230d343244d363238d3734e0d3534e8d3934f4d3b3508d3e34fcd3c350cd403528d443504d46fffcd473520d453524d4b3538d4c3534d503544d4f3548d55355cd533550d583558d5a3564d5c356cd603574d5e357cd613588d633590d65359cd6635a0d6935a8d6b35b8d6c323c9eb1d1c4a307fcd6d35bffff35c8d7035c4d7735d0d7635d4d7335e8d7b35f0d7835e4d7e35f4d823604d7f360cd803610d853623fff361cd863624d8b3630d8d3628d8e363cd913640d933648d943654d9d3658d973668d993660d9e366cd9c3680da2367cda13690da5368cda83698da736a4daa36acdac36b4dae36bcc9227b874a1298202fffcdb636c0db136c8db336d0db736d4db836e8dbb36f8dbc36e4dbd3700dbf370cdc23718dc13710dc5371cdc8fffcdc93730dcd3728dce372cdcf3744dd03748dd33754dd93760dd4375cdd6376cdde377cddd3770dda3780de1378cde73788de63794de437a4dea37a0dec37b4dee37acdf037c4def324c9ef1d2c4a7080cdf2fffcdf437ccdf637d4df737e4df837e8dfb37f0dfe37fcdfd3808e003804e033814e043818e0b381ce083827fff3830e0a3838e0f3840e0d3844e12385ce133854e193850e183858e1b3868e1d3878e21387ce1c3888e243894e20389ce2338a0e2638ace2938b0e2a38b4e3038bce2e38c8e3438ccc9027b0748129020038d4e3638c7fff38e0e3938e8e3b38f4e3738f0e3f38f8e403904e42390ce443918e473920e493914e4b3928e4cfffce4d3938e50393ce52394ce573944e563954e583968e543964e5b3978e5c3984e5f3974e633988e663990e68399ce6539a4e6039b0e6b39a8e7139b8e6d39d4e7039bce7339c8e7432549f11d344a90814e76fffce7739e0e7b39e4e7c39fce7a39f4e803a04e7e3a08e833a1ce893a10e853a2ce863a28e8c3a44e8d3a23fff3a40e923a38e933a3ce953a58e973a50e9a3a6ce983a70e993a80e9f3a74ea13a78ea23a8cea43a98ea73a94ea93aacea83aa8eac3abceae3ad8ead3ac4eb03ac8eb93ad0eb73accc9427c074c12a02043ad4eb8fffceba3af4ebb3af0ebe3afcec03b0cec23b04ec53b10ec63b1cec83b24eca3b2cecc3b38ecf3b40ed4fffcecd3b58ed13b48ed33b5ced53b6cedc3b64ed83b74ee23b78edf3b80eeb3b68ee33b90ee53ba4ee13b98ee73ba8eec3bb4ee83bbcef03bb8ef23bc4ef53bd0ef73bccef83bd8efa32689f61d484ae082bfff3be4efb3bf4eff3bf0efe3c00f013c14f023c0cf063c20f073c10f0b3c34f0a3c24f0c3c3cf103c38f113c4cf12fffcf163c50f153c5cf193c60f1d3c8cf1a3c6cf1c3c78f203c88f1f3c84f283c94f273c98f293cacf243cb0f2a3cbcf303cb4f2e3cc4f343cc8f333cd4f383cd8f373f60f3e3d10ca027f075812d0210fffcf393f78fdc3f64fda3f74fdb3f84fdf3f80fe63f88fe43f9cfe33fa0fe53fa4feb3fa8fec3fb4fee3fbcff1fffcff03fccff23fd4ff43fdcff63fe0ff93fecffc3fe8ffe3ff50014000fff40090034011008401d0054019009402d00a403100e403d00d404101240510154045016405d0134060f43327c9fb1d5c4b3083d01cfffd019407501a407901b407d023408502240810244099025409d02840a502a40b902c40ad03140c902f40c102dfffd03d40d503440d903340e103740e503a40ed03f410103c40f9041410904341150444119047412104b4131049414504d413d0544139050415504a414d0564149059416105b3cf0c9827d075012b0208415ffff417105a417505f41790604189061418d0664191069419506741a106c41ad06e41c506d41a906f41c1073fffd07241d507441d907741e507f41e107b41e907c420907d420d07e4201081421108542190874225088422908b423108d423908f42410914251093425509242610964265097426cf3d32649f51d444ad082509cfffd09a42750a042850a242790a4428d0a5429909f42a10a742a50aa42ad0ac42bd0ad42b90b042c50b242cd0b4fffd0be42d50b742d90b842e50ba42ed0bf42f50c043050c442f10c2430d0c543210c943190ca43310c743350cb43410ce433d0d143490d843550d4434d0d743590d943690dc3cfcc9b27dc75312bc20bfffd0dd437d0e043790e243910e1436d0e7438d0e543a50e643b10ea43a10eb43b90f043bd0ed43c50f243cd0f543d3fff43e50f643e10f743f10fa43ed0ff43f510043f9102441d104441510844311014419109442d1034429110443510f444510e4449115446511344511164461117446d11a4478f4132749f91d544b10837fff447111f4475121448d1254481126448912444a112744a512a44b512e44ad12c44c913044c513744bd13444dbfff44e113544f113944e913d44cd13b44f9141451113f4509145450d140451d14a45191484531149453514e453d151454114b455515745591524561153456d1544569159457115e3d18ca227f875a12d82124575160fffd162457d161458d1654591168459916745ad16945a916d45b916f45c517045cd17545b117245d1178fffd17645e517b45e917c45fd17745f917d460118346091844605185462118a461d189461918b463118d464118e463d1914649194465d19346551984665196467119b466919d467cf493294a011d744b9085519e468bfff46811a1468d1a446991a546a11a746a51ab46b11aa46b51af46c51b046c91b346b91b446d91b746e11b946effff46e91b546f11be46f51c147011c446fd1c2470d1c547191c747211ca47311cb47351c947411cf47391d147491d5474d1d447611d647691db47651e047711d747851dd3d08c9e27e875612c820e49f3fff47991e247951e8479d1e349f528049f927f4a052834a092864a112854a292874a2528c4a2128e4a2d28f4a4128dfffd2914a4d2944a592974a5529a4a652924a6129d4a6d29c4a812a14a792a24a9129f4aa12a54a992a94a9d2a34aa92ab4ab52ac4abd2ae4ac52b04acd2b24add2b44790f4032709f81d504b008312b54ae12b94af7fff4b052bf4af92ba4ad92c04af12c24aed2c34b112c64b152c74b252c84b2d2cd4b292ce4b412ccfffd2cf4b452d24b4d2d94b512d54b612d64b5d2e14b6d2df4b712da4b812de4b752e24b8d2e54ba52e64b912e74bb12ee4bbd2ea4ba12eb4bb52f04bd12f14bd52f24bcd1e93d14ca127f475912d42114bdd2fb4be52fafffd2f84bf12ff4bf52f64c013014bf93104c153024c113034c193074c2130c4c353094c2d30afffd30f4c4930e4c593134c513154c453174c653184c6931b4c7d3204c7131d4c8931e4c853234c9d3244c953264ca53284cad3304ca932d4cb932f4cc532c4ccd3324cd533747acf47328c9ff1d6c4b7084ffff4ce13364cd133a4cf13394cf933d4d013414ced3464cfd3434d113454d093494d1d3484d2d3504d2934e4d453534d3134d4d4bfff4d5d35a4d3d3544d553564d613594d6d35d4d793604d8935f4d713614d993634d913654d9d3694da936d4db13684dad36e4dbd3704dc53734dd53774dc91ec3d20ca4280075c12e0214fffd37a4dd13764df13784de537b4df537e4e0137f4e093874e0d3844e053854e1938c4e2538a4e2138e4e3538bfffd3924e3d3904e513914e593934e553994e713974e6139b4e7939f4e693a04e753a14e893a34e953a44e993aa4ea13a74ead3ac4eb53a94ec13b14eb93b34edd3b54ebd3b847a8f4a3298a021d784ba08593b6fffd3bd4ec93b94ed13bb4ef13ba4ef93c14efd3c04f093c34f113c54f193c94f213ca4f1d3ce4f2d3cc4f353d0fffd3cf4f453d44f493d54f593d34f693d74f6d3d84f653dc4f753de4f813df4f893e14f8d3e64f9d3e54f913e94fa13ed4fb13ee4fa93ef4fc93f04fc53eb4fcd3f54fd11ed3d2cca7280c75f12ec2174fdd3f64fe3fff4fe53fb4fe93fc4ff53fe4ffd401500140350094045019405501d408502d4095031410502940d503d411504bfff505940e50514135061415505d419506941c506d41d508141e5089423507d4215091426509542750a142950a942c50ad42e50b542f50c543050cd43250d143a47b8f5032b0a081d904c00873fff50d543750e143650e543c50ed43d50f944050fd4435109441511144851154475119449513d44c512944d513bfff514144b514545251614555159454515d459514d45a517145d516d45f518545e5195464518d4605199462519d46a51b146b51a146d51b946951c547751bd47651c147251cd1ef3d54cb12834769131422151d7fff51ed47951d147851fd47c51f547a51f94805205485521d48652214845229489523148b523948d524148f5247fff54814935275498524952254855245495523549d52654a952b54bd52d54a152954b153254d153354b953054d553154ed53654e153754e953c54f9539550153d551549447c0f4c32a0a041d804bc0863fff550954154fd5435511546551d54c552554a553554b552154e553d553554155155555525551558555d559556d55a555955d557d55e5573fff558956055855635591565559956f55a956c55a156755a557355b556b55c157155b957455c957555ed57955dd57a55d957c55f957855fd58452091de3ce8c9627c874e12a82065603fff560d57d5605582561558756215865631589562d58e562958d563d59256515905645596564d595565d599fffd598566959b56715a056755a156795a3569159f56955a256995aa56a15a756b95b256ad5ac56a55ad56c15af56c55b356e95b456d55b756e15c056e55b656ed5bc56fd49647c8f4e32a8a061d884be08695c1fffd5bd56f95c457095cd570d5c557195c8571d5cf57255cc57295ce57495d1572d5d057555d4574d5da575bfff57615d757715db57755de57655df57895e557815e157915e357995e757a15e957b55ea57ad5ec57bd5ee57d15f257c55f057cd5f657e15f957d55fa57dd5fb57f15ff525d1f33d3ccab281c76312fc21b5803fff57f95fd5811601580d606581d60558256025829608583160f582d60d58396125845610584d6155859614585d619fffd618586961b587d61c587961d588962458856205895623589962758a162958a962f58b162b58b562e58c163258cd63458c563558d963758e163958e963b590149947d0f5132b4a091d944c1087563d58fffff58f164358f9644590964159156475921646592964f592564c594564b5939650594964d59516535959657fffd6585965655596d65a597165d597d6605979662598d6655985664599966b59a166c59a9669599d66e59bd66d59c567059c967459d967359d567759e167959ed67a52891fe3d68cb6284876e132822659f167dfffd67e59fd6845a0d6805a196815a096855a256875a2168a5a2d68c5a3568e5a3d6905a456925a51693fffd6955a616995a796965a5d69b5a6969c5a756a15a7d6a55a816a25a8d6a75a916a65aa96a95ab16a85aad6ad5abd6b05ab96b45ac96b15acd6b55ad96b75ae96b85aed49f47d4f5732cca0f1dac4c7088d6bf5b016b95af16bd5b17fff5af96c15b096c45b0d6c95b196cc5b2d6c85b1d6cd5b416d45b396d15b296d65b3ffff5b496d75b616dc5b4d6d55b656db5b696df5b796e05b756e15b8d6e25b956e45b996e95b9d6e85ba96eb5bb56ee5bb16f05bc96f75bbd6f15bcd6f55bd16f65be16f952791f93d58cb2283876a13182225bf3fff5bf56fa5bed6fe5c057025c017075c0d6ff5c257045c157065c297085c3170b5c357125c4d70e5c4170f5c47fff5c557145c6571a5c5d7185c6d7165c7171f5c857205c757245c797225c997235ca97335ca57255ca172b5cb57305cb172f5cc972e5cd57315cd97345cdd7385ced4a147ecf5932d4a111db44c90897fff5ce973c5cf57415d197425f157435f117455f257c85f197c75f2d7ca5f357cc5f397cf5f417d25f457d35f557d9fffd7d65f517d75f697dc5f6d7d85f797dd5f7d7e15f897e65f8d7e55f9d7e05f917e85fb57ea5fad7e95fb17ee5fc97f05fcd7f15fd97f75fbd7f85fd17f55fe974452811fa3d60cb4284076c13202245fe7fff5fed7fe5ff57fc5ffd8006015801600d80460198076009809602980b604580d602180c60398106049813fffd80f60558146075816605d819606181a607981b608d81f607182060898246085825609d829609982d60b982b60b182860a982f60c983160c183360d183560e18395d254a547f0f5d32e4a151dc44cd08a583c60dbfff60f583760ed83f60f983a6101841611184261198436115847612184c613984a6135851612584b614984ffffd850614d8546159855615d858616585c616985b618585e618185f617586261918636195866619d86861a587161ad86a61b187661b586e61bd87061d187261d574852912003d70cb82850770133022861dd879fffd87d61cd87861fd87b61f987a6209885620588861f1880620d88b6211886621d88c6229889623588ffffd8906249893625588e624589762518966265898627189b627d89a627989d62818a362998a162918a562898a862a58aa62b18a762b58ae62ad8b162bd8b062d18b35d2d4a74804f5f32eca171dcc4cf08affff62d58b762d98b862e98b262ed8b962f58bf63058c062f98c463098c362f18c663258c863298c763158cc6343fff63358cb63398cf63458d363498d4635d8d663558d863658dc63758df63818da636d8de63898e363998e163918ea63a18e563a58e763b18eb63b98f163bd8ed63c174c52a11fd3d80cbc2860774134022cfffd20463d18f263cd8fa63d58f663dd8f863f58f963f98fb63f190063fd9016411902641590364199076421909fffd90a480d90d642d90f644590c644991064399136451915645d916646991b6461919647591e647191f64819296485922648d9246499925649d92864ad92a64b192d5d394aa4818f6232f8a1a1dd84d208b992ffffd92e64c593264cd93464c193564d993764e193a64e593d64f193b64f993f6505940650d9426511946651ffff652194b651594a6535949653194e6541953653d956654595265559586551957656995c656595b65759636579969657d9616591962658196565a996765a196b65bd747528d1ff3d6ccb7284c76f132c227659bfff65b196d65c996e65c197165cd97565d997465e597765f597865e997b65f197f65f998166019826615983fffd98466259866629987662198c6639990664598b663d99d6649994664d98d66559976659999666999e668599c666199b667d9a066919a366959a666899a766a19aa5d3d4ab481cf6332fca1b1ddc4d308bffff66a59b166b19ae66bd9ab66b59b066c99b366d19b666dd9b966d59ba66f19bb66e19bd66fd9be67019c1670d9c2fffd9c467219c567259d267199c767319ca67359d367399d4673d9d067459d567599d9675d9d867699de676d9dc677d9e067859e5679d9e667b59e867a99e967b974a52992023d78cba2858772133822a67c3fff67ada6967bda6867b1a6d69a9a6c69bda7069cda6e69c9a7169ada7669d5a7469e1a7769eda7969f1a7afffda7e69fda7d6a01a836a09a816a11a856a19a886a1da896a29a8c6a2da8d6a39a916a3da926a5da956a41a996a4da946a6da986a59a9d6a71a9a6a79a9f6a819f15d354a94814f6132f4a191dd44d108b7fff6a8daa46a89aa16a95aa66aa5aa76aadaaa6aa1aac6ac1aad6ab9aaf6ae1ab26ad1ab16acdab96ad5aba6af1ab7fffdabb6afdac06ad9abe6b05abd6b11ac56b09ac36b19ac76b21acc6b25aca6b2dad06b35ace6b45ad26b61acf6b5dad36b51ad66b55add6b65ada6b6dae067d975252b920a3d98cc2287877a1358232fffdade6b89adc6b7dae16b91ae36b99ae56ba5ae86b9daea6bb1aed6bb9aeb6bc5aef6bc9af06bcdaf56bd1af96bd9afc6be1afb6bddafafffdafd6c01afe6c09aff6c05b046c19b056c1db096c21b0a6c0db0c6c35b0b6c3db106c49b116c39b186c4db146c55b166c5db196c699cb5c9d483477cf3b325c9f31d3c4ab081ffff6c6db1d6c7db216c89b1c6c79b206c8db246c95b266c9db286cb5b296ca9b2c6cd1b2e6cadb396cbdb366cc1b316ccbfff6ccdb376cd5b386ce9b406cedb3c6cf5b3e6d09b3f6d05b466d11b436d15b496d21b4a6d1db4b6d35b4e6d3db4c6d41b516d49b556d4db546d61b5667c975052b12083d90cc0287077813502306d6bfff6d5db5b6d65b5d6d79b5f6d81b5c6d8db616d9db656d91b626da5b6a6d99b686dadb6c6db5b706dc5b6efffdb736dbdb726dd1b776dd9b7b6df5b756de1b7a6de5b7c6e0db7e6dfdb806e05b826e11b856e1db896e19b8c6e29b886e35b8b6e41b8e6e3db936e49b916e519f35d454ad4824f653304a1d1de44d508c7fff6e55b976e59b986e65b9a6e6db9c6e75b9f6e81b9e6e85ba36e89ba66e91ba76e95ba86ea5baa6eb1bae6eb5bb0fffdbb16eadbb26ecdbaf6ed1bb96ed9bb56eddbb86ef9bba6f05bbb6ef1bbd6efdbc06f11bc26f0dbc96f15bc66f21bc76f2dbca6f35bcc6f39bcf6f41bd567d175c52e12143dc0ccc28a0784138023cfffdbd46f45bd66f5dbd86f69bdb6f79bdf6f75bd96f71be06f85be36f91be26f99be76fa1be56fa9be96fb5becfffdbee6fadbf06fbdbf16fddbf36fc9bf56fd9bfa6fe1bf46ff5bfe6fe5bfc6ffdc01700dc006fedc027011c097021c077035c067029c057031c0e7045c0b70499f55d514b04830f683310a201df04d808d3fff703dc137041c147059c197055c177061c1b7069c1e707dc1c7089c21708dc257075c267081c24709dc2a70a3fff70adc2c70a5c2e70c1c3170bdc2d70c9c3570cdc3670ddc3870e9c3470f5c3c70e5c3e70edc3f7105c427101c437111c467115c477125c487129c4b713dc50680975e52e92163dc8cce28a8786138823efffdc4d7139c54714dc4c7145c527155c58715dc567169c59716dc5d7171c5e717dc637185c607189c667191c6571a1c6971abfff719dc6c71adc6d71b9c6f71d9c7171c9c7071d5c7371d1c7771e9c7b71e1c7d71fdc7971f1c7e7209c807211c85720dc8a7225c8b7239c8c72359f75d4d4af482cf67330ca1f1dec4d708cffff7245c90723dc92724dc957251c98726dc96725dd0f7265d0c7435d0e7441d117451d157459d12744dd177461d19fffdd1a7471d1d747dd1b7479d217481d227491d27748dd2674a5d2874add2a74b1d3174c9d3374b9d2d74bdd3074d1d3574d9d3774e1d3974e9d3c7509ca5680175d52e52153dc4ccd28a4785138423dfffdd3b74f5d4074f9d41750dd447515d497519d48751dd4a7531d4d7539d4f752dd527541d547545d537555d58fffdd56756dd577571d5a7575d5f758dd607579d617589d677591d6575add697599d6a75b1d6d75bdd6e75a1d7075c9d7175d5d7775d1d7975d9d7b75e1d7a7269a015d814bc4860f743340a2c1e204e40901d7c75f5d7f75fbfff7601d837605d827611d857625d86761dd8a7621d8b7631d8e763dd907645d947655d967649d93fffdd98765dd997669d9b7679d9c767ddab7675da27685da0768dda57699da476a1da976a9dad76b9dac76c9db576bddb376e1db476c1db776c5dba76edca467e176252f921a3dd8cd228b878a1398242fffddb676e5dbc76fddc076f9dc376f5dc27711dc77715dc67739dcb7721dc97735dd07731dca7749dd37745dd4773ddd9fffddd67755ddd7771de57761dd77781de17769dde778dddf7789de4779dde677a1dec77adde977b5dea77bddee77c1df277cddf177d1df677e9dfb7299a035d7d4bb485cf73333ca2b1e1c4e308fffff77dddf877f9df977fddfd7805e027801e0577f1e047821e03781de097819e0c782de0e7829e127841e0d7847fff784de14785de187855e16786de197875e1c7869e1e787de217889e207895e287891e27788de2678b1e2d78a9e2b78b9e2f78c5e3078c9e3478d5e3378d9c9c6811765530521d3de4cd528c478d13a4245fffde3878e5e3c78e9e3778f5e3b7901e3f7905e4278f9e467911e45791de487929e4c792de497935e4f7939e507945e57fffde527961e56794de547979e5a7965e557985e5c796de63797de607991e677989e657999e6879a5e6a79b1e6b79b5e7279bde6e79c5e7579d9e73729da055d854bd4864f753344a2d1e244e50907fff79d1e7879c1e7a79e5e7b79f5e7c79fde837a01e7e7a15e847a19e827a05e887a1de897a4de8c7a35e8b7a2bfff7a51e907a39e957a3de927a59e977a69e987a65ea07a75e9b7a7de9e7a71ea37a99ea47a85ea27a95ea87aa5eac7ab5eae7a9deaf7ac1eb77ac5eb57aa9ca9681976352fd21b3ddccd328bc78b139c2437acffff7ad1eba7ad9ebd7ae5eb27ae1ebb7af1ebf7b05ebe7b09ec07b0dec47b21ec97b1decd7b19ecb7b29ed0fffdecc7b39ed17b55ecf7b51ed27b4deda7b59ed97b5dedc7b75ede7b61edb7b85ee07b89ee47b95ee37b99ee97ba9ee77bb9ee87bbdeeb7bb1ef27bb5ef072a9a085d914c04870f783350a301e304e80913fff7bcdef17bd9ef47bd5ef77be1efa7bedefd7bf1f047c01f057bf9eff7c05f067c09f037c1df087c25f127c2df0a7c39f107c33fff7c35f0f7c55f117c51f197c61f167c5df1a7c6df1d7ec5f1f7c85f1c7c79fb57ec1fb27ed9fb37ee5fb77ee9fb47eedfbc7ef5fb87c8dc9d67e575552c520d3da4cc5288477d13642357f03fff7ef9fbf7f05fc37f09fc47f19fc57f29fc77f2dfc97f21fcc7f35fce7f41fd37f3dfd47f45fd57f49fd6fffdfd77f65fdd7f61fdf7f69fdb7f81fde7f8dfe17f89fdc7f91fe57f99fe77fa1fec7fa9feb7fa5fed7fc9fee7fbdff07fc5ff47fd5ff37fddff67fe1f2272a1a095d9d4c3487cf7b335ca331e3c4eb091ffff7fe9ff97fedffc7ffa0027ffdffd800e004800600080160068022007802600a802e010803200d804a00e804ffff803e01480460178056016806201a807201b806601d807e020807a022808e025808602480a2026809e02980b202a80ba03280ae03080b602f80ce0317c81cab681d76a53192223df8cda28d879213b824a80d3fff80da03580de03b80e203a80f203e80f6039810204180fe043811e0428112045811a048812a049812e04d813a04ffffe050814a04c8152051814e055815a057816e058816605c816a05f817a05d818a060818e0618196064819a06781a206b81b206981aa06d81bdf2472b1a1a5dd94d248b8f8a3398a421e784fa095bfff81ba07081c9cbe81ce07481d607881e607181de07b81da07a81f607e81f207f8202081820a0878212085820ffff8219caf822a088822608c823608b823a090823e092824609382520978266095826a09d825a098827209f826e0a1827a0a0828a0a5829a0a4828e0a97c99cad6829766530921e3de8cd628c878e13a8246829e0abfffe0aa82ba0ac82a20ad82be0b082ca0b182d20b582ce0bc82da0b782e20ba82e60bd82fa0bb83060c0fffe0bf830a0c4830e0c5831a0c7832e0c8832a0cc83260cd833e0ce83420d283460d983520d383560dd835a0dc835e0da83620db837e0de83820e1838df2872b9a0b5da54c54884f7d3364a351e444ed09260e283920e5839bfff83a5f2783ae0e783a20f083b20ed83ba0ea83c60ef83ca0f383da0f483de0f883d60f983ea0fc7ca7fff83ee0fd84020ff840610283fa10384121078416106842210b842610a843a10f843610c844a11184421138462115846611a845211b845a1177cb9cc0687177853512303e30ce829107a013f0258847211d847a11ffffe1208486122848e126849212584a212784b212984aa12b84ba13184be13084ca12d84d6134fffe13684e613b84de13384e213f84ea140850a13d84fa13c850e1418512146851e1488526145852e14e852a14d8532151854214f854a15385521588555f2f72c9a1e5de94d648c8f8e33a8a461e884fe096a1568566157856a15cfffe15b857615e857e160858616685961628592167858e16a85ae16885b216985be17785b7fff85ba17085ca17485c617385d617685e617b85f218185fa17f85e217a85f6182860218a86121838616186861e188862618d862e18c863a190863e1917cc1cb1687577953552313e34ce929147a113f4259fffe192864e1978656198865a194866e19d8672199867a19f868a1a0866a1a586861a386921a8869e1a9869a1abfffe1ac86b61aa86ba1af86c61b086ce1b286d21b686d61b786ee1b886e61bd86ea1be86f21bf87021c387061c587121c2871a1c787221cb872a1d28751f3172fda1b5ddd4d348bcf8b339ca431e7c4fb095e1d3fffe1d787361d5875a1d887661da87721db87761de877e25487821e187921e387962578956259896a256896ffff8972258897625e897e260898626389aa2628992268899626d899a269899e26b89b226f89c226e89c627289ce27589d227689e227789ea28389e61e27ccdcc1687d77b535d2333e3cceb291c7a313fc25b89fa1f4fffe28189ee27c89f62848a0227f8a0a2878a162888a2e2898a1a28a8a322908a562918a3628e8a3e29487b3fff8a4e2928a5a29d8a5e29e8a6229a8a6629b8a7e29c8a8a2a08a862a48a962a68a8e2ab8a9e2a88aa62ad8aaa2ac8aba2b38abe2b18ac22b587b9f347315a215df54d948d4f9133b4a491e945010977fff8aca2b68ade2b88ad22b98aea2bb8af22bd8afa2c08b0e2bf8b062c28b122c58b222c68b1e2c98b2a2cc8b2ffff8b3e2ce8b362d48b422d38b4a2d68b462d58b5e2d88b662db8b722da8b762de8b8a2e08b962df8b8e2e18b9e2e48ba62e68baa2e88bb22eb8bb61ed7ce1cc7688d77f536d2373e4ccef292c7a7140c25f8bc22ef8bbbfff8bca2f18bce2f58bda2f48bde2ff8be62f88bea2fb8bf23018bf63008c0a2fe8c123078c1a305fffe3088c2a3038c2630b8c3630f8c4230c8c3a3138c4a3118c563148c5a3188c5e31a8c7231b8c763198c7a31f8c8a3238c863258c923208c9a32787c1f327309a285e114e048f0f9833d0a501eb05080992329fffe1f38ca232b8caa32f8cb232e8cb63308cc63328cd63368cd23378cce3388ce633a8d0633b8cf233f8cf6340fffe33e87d63428d123478d163438d223498d1a34a8d2e34c8d3634e8d3e3508d4e3568d463528d5e35c8d523598d623558d6a35e8d6e35d8d861f17cddcc9689578153752393e54cf129347a91414261fffe1f28d8235f8d8e3648d8a3658d9a3678da236a8dc63698dae36c8dba3738db63728dbe3708dd23758dde37a8ddbfff8dee1ef8de63788df637c8dfa37f8e023818e0a3858e0e3868e2238b8e2638d8e1e38a8e3e3848e4238c8e4a3918e3a3938e5a3948e5639787d9f357311a205df14d848d0f9033b0a481e905000973fff8e623998e6e39a8e7639e8e7239f8e823a48e8a3a58e863a38e9a3aa8ea23af8e9e3a98eb23ab8ec63ad8eba3b08ecbfff8ece3b78eda3b58ee63b88eea3bd8eee3c08ef23b48f063bf8f0e3be8f0a3c48f163ca8f1e3c88f1a3cb8f263d18f323cf8f363ce8f421f77cd9cce68a9786538923e3e68cf629487ae1428266fffdbd28f4a3d38f6e3d68f5e3d58f723d98f8a3d88f6a3d48f763e18f7a3df8f923e68f9e3e08fa23e38fa63e58fabfff8fae3ec8fbe3ee8fc63f08fb63f48fce3f96f4e3f58fea3fc8fca3f78fda3f88fee4008ffa4018ff6404900a3ff900e406902a408901e4058819f49730da245e014dc48e0f9433c0a4c1ea05040983fff902640b9032412903a40d9042411905a4139052415903e417906e419907241d906241a907a41f9082421908bfff909642390a2426909e42e909242f90b242a90ae42d90ca42990ce43190c243490da43590de43b90e243990f643f90ea43c90fa4409112441912a2077cf9ccc68e579553c524d3ea4d0529847bd1464275fffe443911a445910a449911e44b912244c913644f9142451913a45291524539156458915a457916a459917245dfffe45b917e460917a462918e4619192465919a469919e46a91ba46c91d646891ae46f91da47091de47991e247f91ea48191ee47c91fa48691f64838821f3a732da275e0d4df48ecf9733cca4f1eac507098e4809223fff921248292464879242489925249592ae49693e64fa93e24fb93f249294064fd93fa4ff940a5049416500941e503fffe508941a509942e50a943e50d943a5109462513943251294525159466516945e51a947251b9476525948651f949251e948a526925e1fe7ce5cb6683576e53292263e08cde28e879613c824e949ffff948e52094ba21194a252994aa52c94b653194ca53094ce52f94d653494da53794fa53994e253a94f2541fffe20994f653b94fe5429502543951e544951a549952254a953654b953a54f953255095465529556554954e557955a558956a55b956655c957a4aa882df3b7361a345e414ec4920fa43400a5c1ee051409c3fff9576562958e5659592560959a56195a256995aa56795b656c95be56b95c257295de57695d257395c656e95d657895ee57a95f3fff95f657e95fe5809606583961a58796165829622589961258a963658f962e591963a5929632597964259496565999672598922e1e77cfdc9f67ed75752cd20f3daccc7288c77f136c237882a59a965bfff96825a5966e59d967a59f96865a4968a5a6969e5a396aa5a896a65b096ba5ac96d25b296be5b196cffff88365ab96e25ba96da5b796e65b596ee5be97025bf96f65c297065c4970e5ca971a5c997325bc97225cb97165cd973a5d1973e5d0974e4988831f3c7321a365e494ee4928fa63408a5e1ee851609cbfff7cf5f407d21f4b7d0df4c7d35f4a7d39f517d41f4f7d59f537d49f637d69f627d95f647d99f677da5f687daffff7dbdf6c7d55f417cb5f137be5edf7b15eab7a45e777975e4378a5e0f77d5ddb7705da77635d737565d3f74965d7974a5d5975a5d497625dd92b620f7df9cdb68dd79353bd24b3e9cd03297c7bb145c273fffe5d9976e5da977e5e097725e3978a5de97925e597a65e7979a5e897b25ea97ae5ed97ba5f097c65ef97ca5f397d25f597da5f7fffe5f897ea5f998025fc97f65fe98065ff980a6059812607980e608981a609983260a983660b983a60f984a610985e611984e48587a1f4472819fc5d614b44840f6c3320a241e004dc08e2616fffe6149872618986661d986a61b987a621987e625988a624989e62698b2620988e63098a662898b662b98ba63298c7fff98aa63398da63498de63598e263c98ee63998ea63d98fa642990664398fe640991e645991a644992264c992a64d992e651993a650926e2107db5ccf68ad787538d23f3e6ccf7294c7af142c267fffe6527dc264f9952653995a6559962659996a65b9972657998265d997e6629996661997a666999e66499a26697dfffff99ae66a99b266e99b667099c667499ca67699be67399de67599e667b99fa67899ea67c99fe6809a066829a126859a0e6879a266869a2e4ae8889f827375a3a5e594f24938faa3418a621ef851a09da68ffffe68c9a2268d9a2a6909a6268e9a4a6919a526959a4e6969a6669c9a6a69b9a7669e9a7e6a19a8a6a09a926a6fffe6a39a9e6a59aa26aa9aa66ab9ab26b09ab66ae9ace6af9ae66b29ad26b69ad66bc9aea6b79afa6bf9aee6bd9b026c39b066c59ae26c792b22147e0dcdf68ed79753cd24f3eacd07298c7bf146c27792c26c29b126c69b23fff9b266cd9b2a6ce9b526cc9b3e6d09b566d19b4e6d69b666d29b5e6d89b6a6dd9b6e6de9b73fff9b7e4939b826e39b866e49b8a6e69ba26e79ba66ea9bb26ee9bae6ed9bbe6f09bc66f39bca6f49bd66f79be66f69be279f9bea7009c164af8885f7c7365a355e454ed4924fa53404a5d1ee451509c64b39e766fbfffe7a09e7a79c9e867a29e927a79e8e7a89eaa7a99e967ae9e9a7ab9eca7ac9eb67af9ec67b09ecffff9ee24b59ed27b59ede7bb9efa7b99eda7ba9ef27c09ef67c29f1a7c19efe7c39f167c49f1e7c89f427c99f2a7cb9f327ce9f3e7cd9f4a70392c62207e11cda68f179853d12503eb0d0829907c01470278fffe7d19f4e7d59f527d79f6a7d69f627db9f727d99f7a7019f827df9f767e29fa67e19f8e7e59f927e69fa27e79fae7ea9c0bfff9fb27ed9fc27ef9fba7f29fce7f69fc67f59fde7f49fe27fd9fea7f99fee7ff9ff2800a00e7fea006802a012809a01a8089c1249c87e1f5472c1a0c5da14c44880f7c3360a341e404ec0922709fffe805a02a807a03680ba03e80ca042813a04a80ea046814a056817a05a818a06a81ba076819a07a81ca07e8209c1bfffa092822a08e828a086826a09682ba09e829a0aa82ea0b282da0be831a0c2836a0d2833a0ca839a0e2835a0f2837a0ee83da0ea70892d22167dc9cd268b978a53992423e78cfa29587b2143826afffe83fa10283ea11e841a10e842a112845a122846a12684ba12a84ca13a850a136855a146852a13e853a15a854a162859a16ffffa17285aa17a857a18285da18685fa196862a18e864a1a6866a19e86aa1b686fa1b2872a1a286ea1c286ba1d2875a1c68739c3249a87e5f5772cda0f5dad4c7488cf7f336ca371e4c4ef092ffff9bfa6fd9bf27079c2a70d9c4270b9c3a7129c4e70f9c7a71c9c7671f9c6a71b9c867159c827229c8e7249c96728fffe7269c9e72b9c526ff9b966cb9ac669799f6663992662f98565fb97865c796b659395e655f951652b944687ba1da87aa1e6877a1fa73592ea2237df5cde68f979a53d92523eb8d0a29987c2147827a92dffff931e7299cd287ca1f672ca1fe878a202885a206882a21e886a212883a222889a22a88ba23288da23a88ffffe4c49cde4999ce2891a242736a24e894a262895a24a896a25e89aa27e899a27289ba2768a3a27a8a6a2928a1a2828a5a28a8a7a2a28ab9cee4c68895f81738da3f5e6d4f7494cfaf342ca671f0c51f09ee49e9cf28a9fffe8aaa2b28ada2c28afa2c68b5a2ba8b3a2ca8b4a2ee8b6a2de8baa2f68b8a2e68bca2fa8bfa3064bba30a73afffe8c3a3168c0a31a8c4a32e8cea3228caa31e8cca3368cfa3268d2a3428d1a34e8d4a3568d8a35e8d6a3828daa3668dba37a73d92761fb7d65cb5684576d53252253e04cdd28e479513c424d738273efffe7399d028dca37e8dda38a8e1a38e8e4a39a8e9a3968eba39e8f1a3a28eca3b68eea3aa8f0a3ce8f2fffdce29d427429cb68efa3d68f7a3d28f8a3da8fca3ea8f9a3f68fea3ee903a4028ffa406902a412906a416907a42290ca42690aa42e90d9d0e4c58891f807371a385e514f04930fa83410a601ef051809d3fff9326741a446910a43e90ea44a915a44e916a452917a47e919a46e918a46a91ca47691ea482923a486927a48a4cbfffe74ea496926a492928a4a692ba4be92aa4b692ca4ce92ea4c6932a4c2934a4d6938a4e6936a4de93aa4fa93ba4f293da51a93fa50275193222277e15ce168f579953d52513eb4d0929947c11474279fffe941a516947a50a944a50e948a52a949a53294ba53694ea53e950a54e952a556956a552958a56a957a54695ffffe959a56e95ca57a960a586964a576965a58a963a5a6966a59e96ba5a296da5aa970a5b296ea5c6972a5be973a5d2975a5da977a60e9789dae4ca88a1f867391a405e714f84950fb03430a681f1052009f21ccfffe719a5e697aa5f297ba5f697fa5fa980a60a985a606984a61e988a61a989a62a991a63298fa62e98da63a226a642752a652993fffe992a656996a66699aa65e998a67299ba6829a1a67e9a5a6769a3a67a9a4a69e9a8a69a9a9a6aa9ada6b29aba6ba71791ce1cf7cadc87678d73f526d1f73d4ccaf282c767130c21fa6bffffa6c29b1a6d29b2a6ce9c0a6fa9b8a70e9c1a6da9bba6fe9c5a7269c2a7129cda71a9c8a7329cba72a9cefffe9d8a71e9dfa76a9dca68a9dba7529e0a7d29dda77a9e1a902a41a912a43a90aa45a91aa48a932a4aa926a4fa91ea4ba93aa4da94a9f39d4e4ce88a5f877399a425e794fa4958fb23438a6a1f1852209fbfffa792a53a946a50a952a55a95e9d9a95aa5aa96ea5da966a5ea97ea60a972a63a98aa65a99aa61a992a67a9a3fffa79a9f5a9aaa69a9b6a6ca9aea6fa9cea70a9baa71a9d6a74a9daa79a9dea7ba9eaa78a9f6a7eaa02a7fa9f2a81aa0aa83aa12a86a7ca755933222a7e21ce5690579d53e52553ec4d0d29a47c5148427daa1ea85fffea89aa2aa8baa22a8daa3aa8faa42a91aa56a96aa4aa93aa5ea99aa62a9aaa52a9baa72a9eaa76aa4aa82aa7aa86a9ffffeaa8aa96aa2aa8eaa9aaaeaaeaabeaaaaab6ab0aac6ab4aacaab3aab2ab5aaf2ab9aadaabbaadeabeaae2abaaafe9d09caa48d87a5f4572859fd5d654b54844f6d3324a251e044dd08e7fff684a9e79d1aac1ab0aabdab12ac3ab16ac9ab32acdab22ac7ab1aacaab2ead0ab46ad4ab4ead5ab3aacfab4bfffa832ad7683a72fab62ad9ab5aadbab72addab7aadfab82ae3ab86ae2ab92ae8ab96ae6ab9eae9abaaaecabaeaeeabbeaf5abc6aeda7de74f933622d7e31ce869117a053f12583ed0d1029b07c81490280fffe757a7daaf0abceafaabcaaf7abf2af8abdaaf9abf6b00abeeb02abfeafeac12b05ac06b08ac0eb07ac1ab09fffeb0a9d629e2ac32b0bac36b0fac4ab16ac42b14ac56b11ac4eb18ac6ab1bac5eb19ac76b1fac7ab25ac86b1cac82b22ac8eb24acaea0e9d524cf88e9f8973c9a4e5ea95064988fbe3468a761f4852e0a29f76ac9ab27fffe1faaca6b2aacb2b2dacbab32acc2b2facc6b36acd2b33acd6b3aace2b39acdeb3eacf2b3bacf6b437e2bfff88b2b44ad02b47ad06b3fad26b46ad16b4ead22b4bad32b4fad2ab50ad36b54ad46b52ad4eb57ad56b56ad62b5aad66b5ba7e275692ca20e7da9cc6688977e53692363e48cee29287a6140825ead76b65fffeb619db2b63ad7ab5fad82b62ad9ab64ada6b67adaab68adb6b6eadbeb6cadc6b6badcab70add2b739d67fffadd6b77adeab78adfeb7badf6b7eade6b80adf2b81ae0ab85ae0eb87ae12b88ae26b8aae1ab8bae32b8fae3ab91ae4eb92ae5e9f99d6e4d088adf8b739da435e7d4fb495cfb3343ca6b1f1c52309fe49f928a745fffeb8dae52b95ae66b96ae72b98ae6ab9dae6eb9eae82ba1ae92ba5ae8eba2ae9eb9fae9abaeaea24d39daa4b8fffebabaea6bb0aeb2bafaeb6bb2aec6bb4aecebb5aedebb6aee2bbaaee6bbbaef2bbeaef6bbfaf02bc1af0abc6af16bc8a79673f92922007d71cb8685177053312283e10ce028f079813d0250fffebc3af2abc7af26bcfaf32bcbaf3abcdaf42bd1af4abd3af52bd5af5abd7af66bddaf6abdbaf72bd8af7ebe1fffebe3af82be2af92be5afa2be6afaebedaf9ebe9afaabecafc2befafbabf1afcabf4afcebf7afdabf5afeabf9afeebfdaffebfcaffaa0d9da64d188bdf9773cda4f5ead507498cfbf346ca771f4c52f0a2ffffb00275ca7a6c02b00ec01b01ec04b01ac08b016c0ab026c0eb02ec0cb052c0fb05ac10b046c13b062c0db05e770b057fffa78ec1ab066c1db072c1bb07ac20b08ac1fb086c23b092c26b0a6c28b0c6c2fb0bac30b0cece7b392ce5b39aceab3a2c34a7f275e92f22187dcdcd068b178853912403e70cf829507b01430268fffec35b3a6cebb3b6c37a84acecb3bacefb3c2cf1b3cacf4b3decf6b3e2cf9b3eecfab402cfeb406cffb422d06fffed02b0da9ecb0cad03b412d05b426d0ab41ed0bb43ad10b432d11b44ad13b452d1bb456d1ab466d1fb462d1db482d1eb496d1cb0faa109db64df8905f9673e5a555ec550d49a4fc53484a7d1f645350a47fffb0eaa14b0e6d22b486d23b492d26b4a2d2cb4b6d2ab4aed33b4bed35b4bad37b4e2d32b4d2d36b4f2d39b4ebfffb0e29fdb4eed3db0f2d3fb50ad3eb502d44b522d49b516d47b53ed46b532d4eb536d50b54ed51b562d56b552d55b54ad57b566c3ba84e778935222e7e39cea69197a253f925a3ed8d1229b87ca1498282fffe4beb582d5ab572d5eb0f6d5fb586d62b59ad63b59ed69b5aad68b5aed6cb5bad6fb5c6d6db5c2d7ab5ced72b5d2d78fffec409232d76b5e6d7bb606d80b5f6d83b612d86b5f2d82b616d89b61ed88b62ed8cb636d8ab642d8eb64ed94b65ad92b0fe9fa9d764b9884df717335a295e154e148f4f9933d4a511eb450909961d191c6d97b656d9bb66ad9cb677fffb686c27b67ad9fb682da2b68eda4b696da6b69eda8b6c6dadb6aadacb6c24e5b6bedb587f6c62fffedaeb6d2db6b6e6db8b6dedbdb6eadbfb6eedbcb6fada9b63ed75b56ed41b49ed0db3cedc0b70adc1b71ec25a6d671191b61c97c95c81677573952551f13d34ca9281476112f4219fffec64a846dc4b10adc8b70edc6b726dcfb72add0b73adcbb746dd2b74edd5b75edd6b762dd4b766ddab76edddfffede1b18e9eab196de8b772ddeb78ede0b78ade4b796df0b7aedecb7aade9b7b6defb7c6deeb7cadf3b7d2df5b7dedfab7e2df6b19aa179dce4d688c1f8f73ada475e8d4ff496cfb7344ca6f1f2c5270a0ffff9cc29d3b7f2dffb7f6e02b80edfbb816e07b81ae08b826e04b82ae0bb836e0cb84ae0fb842e16b83ae11b856768a83ee18b853fffb876e1cb87ee21b85ee19b882e1eb88ee22b896e24b8aae26b8a2e2bb89ee2eb8a6e2fc8bee2cb8c2e33b8c6c67a74a72e922a1e67d09c9e67e975652c920e3da8cc6288877e1368236b8cac68b8dae37b8e2e39fffee3fb8eee3ab8f6e3cb902e3eb90ee41b91ae45b936e42b912f88c8b722ec8d2f89b952e51b927fffb1aae53b942e58b956e59b95ae52b95ee5cb96ee5db96ae5eb97ee63c8c2e67c91f249c91b22cb98324ebe32e6cb1b29eb9d1e4a387fdf5b72dda135dbd4cb489cf83337ca3b1e5c4f3093ee6ab9affffb9bae6db9c2e6fb9cee71b9d2e72b9d6e77be2ef8abe3ae78c922f8dbe92f8fc92b263c99327bc987fffb9e6f94b9daf90be5ef92be46f93be5af95be62f9abe66f9cbe82f9ebe8afa6be97260ca5727ac98b24bc8c6faccabefa3b9eac6da85676f937a2337e61cf469417ac54212643f00d1c29e07d414c028cb9f64d7ba06fa8b9f2e85ba1ae7efffefa9beaefa7bec2c69beb6fafbecafaabec6fbdbebafb4bee2fbebf5efc0fffe4d2b1bae84ba22e8cba2ae87becefb6beeafbfbef2fc5bf12fc1bf0efc9bf0afccbf5afc6bf62fc7bf2efcdbf2327dbf66e89b1bea2c9e0a4e088edf9c73e1a545ec150c49a0fc43480a7c1f605340a42232fffe731a73ec71ba02c2aba2ee8dbf2ac6bbf3afdbbf6ae8ebf4afd0bf7afdcbf76fd4bf7efe0bf86fe3bf9623cfffe9ffb1ce784b1f2e93b0aee8fba46fe2bf92fe8bf9afe7ba42feabfbafecbfcaff1bfd2ff0bfe2ff5bfceffbc9f2ff6ba5ec7da86677193622347e41cec69217a4540125c3ee0d1429c07cc14a0284b1c3fffba52dfeb92ee4aba5ae48b1fae92b932e9aba7ee98ba82e99ba6ee9eba86ea6ba8aea4ba96ea8ba8eea7b1feea9baaffffb1caeb1bab6eaebab2e95b9eee61b91ee2db84edf9b77edc5b6aed91b5ded5db50ed29b43ecf5bfdf27fc0faeafb2029e89d124a087f1f5872d1a105db14c84890f803370a381e504f00933fffb2c2ff9bffaffac002ffcbff7001bfff004c01b002c03300ec037008c9fb00fc02b00bca53282cabb2b1cb8b011ffff010b21b012c053015c05b013c063017c07b019c09301bc06b02dc073020ca5b2b2ca67280c99b24cc8cb025cac3022baeac81a862776936e2377e4dcef692d7a7540d25f3eecd1729cc7cf14ac287fffe4a1bacaeb0b9feeb3bae2eb9baeeebebaf6ec0baf2ebfbb12ec2bb1aec1bb16ec3bb1eecabb26ecbbb22ed39392ed2bb53fffbb3aed9bb56eccbad6e9dba0ee64b93ee35b86ee01b79edcdb6ced99b5fed65b52ed31b45ecfdc09b2b4c09eed8b23a9ed9d264a58805f5d72e5a155dc54cd48a4f853384a3d1e644f50946783fffeedab20f029c0c2a26b21f028c0b302ac0bb02bc0bf032c0cf034c9a3031cb23265ca5f2cbcb332c9cb2bfff9dd2c97b20a9d5bb5b03fc0d7036c0e3042c0f3043c10303ac107049c1172e5cb4b2b3ca63284c9ab250c8db044cb37047bb72c98a89e787938e23f7e6dcf7694d7af542d2673f0cd1f29ec7d714cc28fa6e7050a873046bb6f052ffff048c12f04cc15304ec12b04dc13f05ac16305bc173092c17b056c177059c23708cffff061a803060bb5e9b7c18b05fc197063c19b068c1cb0c0c23b094c1cf064c147037c077003bfa6fcfbed6f9bc19f2e4c29aeecb266a289e164e188f5f9973d5a515eb55094994fc13474a791f545310a37fffa86a76eb0b6e65b99ac75b98b06bc1dacb3c1b306ec1c2e69c1d3075c1ab078c1eb077c1ef079c1f307ed343fff9dde9fbb222cb6b25aeddbb36f54bbb707dc203085c1ff082c20f081c21b084c223090c23f093c22b095c25f096cb3b098bbc2cb2a8a6786938a23e7e69cf669497ae54292663f08d1e29e87d614c828ebbc6c9bfffea01c27eef2bcef091c27309dc26709ec26b0a0c29329cc29f2d0c26f2e3cb9f2e6cbb3302cbf7400a8b6edefffec84bbbaefac28b069c2a30a9c2af0acc2bb0b3c2b70afc2ab2e8cba72cfcad729bca07267c937233d3472fec2c2f08b276a079d7e4bf885df77734da2f5e2d4e7490cf9f33eca571ecc50f09affffa85a772c2c6c85bad30b5b2d30c5c3070b6c2d30c3baab0c2c31f0c6c3130c9c3330cfd34b0dad3bb4d4d47bfff9dd6a23b272f3ab2d6edfc2df0cac3230cdc32f0cec3430d1c34f0d4c3630d6c36f0e0c37b0dcd3ab4edd34f504cbff0ddbadecd2a8ae78a939a2427e79cfa69597b2543926a3f18d2229f87da14d8292ffff0e4c34b0f5c37f0e3c3d30e1c39f1c4c4432b8cbf3301cc0f330ccc7300cccb336ccd7506d3af4ecd417539c38b0f9c43bfffc3e30f7c3eb333c9a70f6c3ff112c8d724fc3a3283ca77304cbab2d1cadb53bd47f507d3c34d6d683338c43ef07b22a9ee9d2a4a68809f5e72e9a165dc94ce48a8f863388a3e1e684f6094a9bdbb82ecffffec41bbdaef4b10f0b8c2e70bcc2eb142c2caef5c50f0bec513148d483252d423555d4e353ad54aa2eb2e2c9abb86f06fffef09c396f0abc830fdc3ab0fcc403111c3fb116d6a3145c7172a0d4f3521d4334f2d36355aca6b15cbbdec44a6ea71691ca1ce7ca9c86678973e52691f63d48cae2828766130821efffec74b22715dc52aee2bb8f146cadf29ecbaf305cc1b319cc5b318cc6b540cc5f554cc6f522d54f5a1d68f5bab332f21c94ffffb1daf0bc8e7402c9b71c7ca1f309c9532a1c45f334caef5a4cbbf2d5d55b53dd48f509d3bf4d5d6f331dc71af22b2329f19d224a98815f6172f5a195dd54d148b4f893394a411e744f90957fff8902789b2deed1bb96c92c40b149c44f14fc543238c46af0dc8eb147d49b23bd493557d5635a5d68b5a6d6effff9dee215b28ecb1bcf6f0cc3a7115bc93114c407118c57b103c5475bed69f14bc723559d4ff525d42b4f1d35f5bfd01b1cbbc3ecbca8ce78f93ae2477e75cff696d7b7544d26f3f2cd272a0c7df14ec297fffef0ebc46cb9b336f23c3af0ecc3b71ccc3c30eecaeb0e6bc9f2bccaf75dcd42f5c0d7675c1d6f75d6d7575d4fffecbbb27eef3bc4314cbbe712ac5e2f28c58b1cdc64b31ed75f34ad70f5a9cd93337d56f53ed49f50dd3cf4d9d76b468c72af3fb32aa309e224e88911fa073f1a585ed151049b0fc83490a801f705380a53fff9d8ef3cb27b0fbc412ca1c41b108c9c326fc9bb33ac9b3105cd5331fcd4b351cd4334fcd3b34dcd3334bce63fffb2f6762c956c77bc4f15fccf7163c46711bc4bb23cc65b2a3cce731ccc1f2edcb4f2b9ca7f285c9af251c8df5eecd5717cbd02cd0a8be78b939e2437e7dcfb695d7b3543d26b3f1cd2329fc7db14dc293fffea02bbf311cb2af11fc596ca4c59b2bec64311eca8aeefcc83256d507574d5cf572d5c7570d5bf56ed5b756cfffecbaa812ca0bd06ee4c4a3160c5db1f8c4831c9cc8737ed7bf5d8d7135aacd9b39ad573542d4a350ed3d34dad5d7404c646f56b33aa2a9e364e98915fa173f5a595ed551149b4fc93494a811f745390a56f57b33ffffccef399ce72f55ce7b357ce6f39fce8739dce833a2d5db5ddd7db5dbd8a3627d7c35f1d893623d88bfffbc57289b22f323bc972f1d00730bccff2d7cd4f37fd1a75f2d7935c2d6c3365d5f3562d52352ed4534fad383625ce9f164bd6accba8ca78c93aa2467e89cfe69697b6544926e3f28d262a087de14e8296bbaffffbba6ee8bb9aef8bbf6efebc52f30bc9af29bc5af12bcaaf2bbcb6f2ebd6ef74bdcef59bdc6f70bd62f6efffef5cbd0ef32bc62efbbbaaed0badae9cba0ae68b93ae34b86ae00b79adccb6cad98b5fad64b52ad30b45acfcd8af46ac7eaf72b34ea389e524f08931fa87411a605ef151849d0fd034b0a881f905400a73fff9deaf44c4b6cbec4a712cc4c3131d72b12bca23286bd7728ad77b5f4d8435f5d7df5f3d83360bd82b609d823fff9dfef3eb2fef31c653133c5a7107c5df380c73b626d00f5f9d77f5c5d6af367d5df55dd50f529d43f4f5d36f60dd1af1f9bdbecd1a8d278e93b22487e91d0069717b854512703f30d282a107e014f0298ffff10c7e8f10abc6b121c48b13ac5b7132c4d716ac5af14dc587167c64f198c4bf1b0c6bf1aec6b71acc6af1aaffff1fb7dd31d3bc6f195c5e716fc53b137c47710bc3c70d7c2f70a3c22706fc15703bc087007bfb6fd3bee6f9fd8ab405c6c6f75b352a319e424ef892dfa7740da5f5eed51749ccfcf34aca871f8c53f0a6ffffb1e2f02c5b319ac5ba9d1c67f19bca93359cb5b371cb5333ccdbb36dcdb336bcdab369cda33a3d073407d06acd7a87b136d1b3fffbc03173d02317ac65f1fcce93382cdc3356ccfb322cc232eecb632bfca9728bc9c7257c8f762cd0771b2bc66c7ba75e733923e1eb7d1dca367fd75b52dd2133dbcccb289c783137c23bffff0f2c4ff13ebd0b124c4ef152c4e7138c56b154c54f134c557180c5ff156c5f71e4c5ef1e2c7871e0c77f1debde31fdffff1cfc6d3199c60f170c56713cc49710dc3cf0d9c2ff0a5c22f071c15f03dc08f009bfbefd5beeefa1d83b381c78ef49b296a039d864bd8865f757345a2d5e254e54904f9d33e4a551ec450d09a7fff9e4ef77ce1736fcdcf383ce13387d7e3386ce2338bce2b611d83f613d8b765dd97365bd96b659d963657d95bfffcc932d99d37358bcbf2f0d02b30ace97372d1bb631d85f5fdd78f5c9d6bf420d5ef561d51f52dd44f4f9d37f65ece271febddacd9a8d679193b62497e95d0169757b954552713f34d292a147e114f4299c5cb126c5d3185ffff18ac627188c61f186c677184c67b19cc6071a2c79f17ec797218c85f216c857214c84f212ffff1ffc7a31d4c6eb1a3c62f171c55f13dc48f109c3bf0d5c2ef0a1c21f06dc14f039c07f005bfaefd1bedef9dd97f41bc866f79b356a369e4a4ee8929fa67409a5e5ee951649c8fce34a8a861f8853e0a6a760fffec8db2a6f17bccf1b5c6931b7d8cb64bcbcb2f3c6cf647d84b645d913629d90b641d90363fd8fb63dd8f2cdc9df3fffb242f1cc75af5fc6e3200c86b660ce33634d863600d79b5ccd6cb41ed5fb564d52b530d45b4fcd38b64ed1b71e6bd16ca7a816766930a21a7de9cd668c978e53a92463e88cfe29687b6144826efffea37b36ef7ebdef1b6c5d7598c683596d657374cd0721bd647590d63f58ed63758cd62f58ad627588d61f586fffecc0a82af4ac747208bd9318cc7bb40dd987643d8bf615d7ef5e1d71f5add087579d57f545d4af511d3df4ddd64f46fc88af81b362a399e564f18935fa97415a615ef551949d4fd134b4a891f945410a773a6fffeeffd07f422d027423d86b429d7fb64cd097646d09b67bd98f666d9e3677d9db675d9d3673d9cb671d9c330ccc97340ffff35abc0f3a8d03b428ce37664d927630d85b5fcd78b5c8d6bb594d5eb560d51b52cd44b4f8d37b679d1c31d2bcdac8fa7be74b929e2037d7dcbb685d773533d22b3e1cce328fc79b13dc253bc7ffffbc771bbc49f1bec6e71bccc9f326cf073c0ceff3becef73bcceef3bacee73b8cedf3b6ced73b4cecf3b2bdf6f5ec7a7472ffff1a7d09340fc80b140c8733acce4b378cd7b344ccab310cbdb2dccb0b2a8ca3b274c96b240d9eb3c6c6f6f1eb1e69d69cca48e87a9f4672899fe5d694b64848f6e3328a261e084de08eaa1bfffef66bd1ef60cf831bfc50730dce3b3dbcf6b3c2cf633d7cf5b3d5cf533d3cf4b3d1cf433cfcf3b3cdcf33fffa87ef4bd1cef68bc07427d02f1ebc80f3c3cea738fcdd735bcd0b328cc3b2f4cb6b2c0ca9b28cc9cb258c8fb668cf7721dbdf2cdda8ee79793ce24f7eadd07698d7bf546d2773f4cd2f2a2c7e7150c29f887af37bd2318dffff390c63b67ec63f67fda67698d9f7182da57694da4f692da47690da3f68eda3768cda2f68ac87ffff886ef4dc75f1a5bb9f1ecd1d7683d9a764fd8d761bd8075e7d7375b3d66757fd59754bd4c7517d3f74e3da5f3d9c816f61b30ea219df64d988d5f9173b5a495e955014974fb93454a711f345290a17fffb313201c563206cfeb20acd733f7cfdb3f5cfd33f3cfcb3f1cfc33efcfbb3edcfb33ebcfab3e9cfa33e7cf9acdfffff1edd1df221c68742ad04315bcf733c4ceab391cddb35dcd0f329cc3f2f5cb6f2c1ca9f28dc9cf259c8ff665cfe3207bd8ecc1a87677993562317e35ce969157a153f52593ed4d1129b47c91494281bd32ca6bd3b1a6c7033abda7769cc70769adacf64adac7fffdabf6aedab76acdaaf6aadaa76a8da9f6a6da976a4b35af7afffef2cc743204d033168da5b67cd98b648d8bb614d7eb5e0d71b5acd64b578d57b544d4ab510d3db4dcdac3471c7aaf46b28a9fe9d6a4b68849f6e7329a265e094de48e8f9633c8a4e1ea8506098bfffb24ef35c76b1d8cddf6b6da0b1d5dad36cddacb6cbdb2b6c9db236c7db1b6c5db136c3db0b6c1db036bfdafbfffbd8b1efb2571ddc8273dedad769bda07667d937633d8675ffd7975cbd6c7597d5f7563d52752fd4574fbd3876ccd1db220be02cdea8ea79693ca24e7ea9d0669897be54692763f48d2e2a287e6150829efffef34b30b1dbc7673dfdb476eadb3f680db3b6e6db976e4db8f6e2db876e0db7f6dedb776dcdb6f6dadb676d8c87bfffb2a2f39c7c3474db436b8da7b684d9ab650d8db61cd80b5e8d73b5b4d66b580d59b54cd4cb518d3fb4e4db9f42bc836f65b316a209e024dc88e1f9473c1a4c5ea15044980fbc3460a741f4052c0a23fffbc16c45a81b1a9d04b3c5d11b411d0bb443d10b441d10343fd0fb43dd0f343bd0eb439d0e3437d0db435d0d2f7fa893fffd1e3223b11f42cd0533fbcf873c7ceb7393cde735fcd1732bcc472f7cb772c3caa728fc9d725bc9076ebd1171f1bd42caaa822764930221c7de1cd468c178c53a12443e80cfc29607b4144026cffff1c2be0af83d05742fcfe7460d12345ed17745cd16f45ad167458d15f456d157454d14f452d147450d13f44efffef69bd3f479c70f447d0b7413cffb3e4cf2b3b0ce5b37ccd8b348ccbb314cbeb2e0cb1b2acca4b278c97b244dba745fc892f84b382a3c9e624f48941fac7421a645f0151c49e0fd434c0a8c1fa05440a83461ffff47ad1ef444dbb36b7dc7b71ddc7371bdc6b719dc63717dc5b715dc53713dc4b711dc4370fdc3b70ddc33449d063432ffff462dbb76d2dae769fda1766bd947637d877603d7a75cfd6d759bd607567d537533d4674ffd397721d1f71dcbce2c91a7c274c92a22047d81cbc6861774534122c3e20ce4290079c13e0254fffef67c83320bdb4f706dc17704dc0f702dc07700dbff6fedbf76fcdbef6fadbe76f8dbdf6f6dbd76f4dbcf6f2c897fffbd4b71fc7cf6eedb536bada83686d9b3652d8e361ed8135ead7435b6d673582d5a354ed4d351ad4034e6dc1f47cc842f6db326a259e064dd88e5f9573c5a4d5ea55054984fbd3464a751f4452d0a27fffd19b227c8a3480d32b4c9d3234c7d31b4c5d3134c3d30b4c1d3034bfd2fb4bdd2f34bbd2eb4b9d2e34b7d2dbfffc83f1f2d207463d137433d0673ffcf973cbcec7397cdf7363cd2732fcc572fbcb872c7cab7293c9e725fc917720d33f226be1ece3a8fe79b93de2537ebdd0b699d7c3547d27b3f5cd332a3c7eb151c2a3b187fffb17ec5eb176c5cb16ec5ab166c58b15ec56b156c54b14ec52b146c50b13ec4eb136c4cb12ec4ab126c48b36acc8b2bac94b1ebfffb11ac2cb04abf8af7abc4aeaab90addab5cad0ab28ac3aaf4ab6aac0aa9aa8ca9caa58dba344cc6a2f04b1829bc9c624748741f2c72219e45d0149c47e0f5432c0a0c1da04c40883467d26bfffb2b3497d25b495d253493d24b491d24348fd23b48dd23348bd22b489d223487d21b485d213483d20b4cbb31ffffd1ff465d12f431d05f3fdcf8f3c9cebf395cdef361cd1f32dcc4f2f9cb7f2c5caaf291c9df25dc90f708d2671f4bd46cada826765930621d7de5cd568c578d53a52453e84cfd29647b5144426dffff1f6c7d7722dcef73adce7738dcdf736dcd7734dccf732dcc7730dcbf72edcb772cdcaf72adca7728dc9f726c8af211ffff725dc2f6f1db5f6bdda8f689d9bf655d8ef621d81f5edd74f5b9d67f585d5af551d4df51dd40f4e9dcff49bc7def53b2bea0b9d9e4c3887df7b735da335e3d4eb491cfa333fca5b1edc51309bf759fffef6bdcf3755dd53753dd4b751dd4374fdd3b74ddd3374bdd2b749dd23747dd1b745dd13743dd0b741dd03fffbdb373ddc8f709dbbf6d5daef6a1da1f66dd94f639d87f605d7af5d1d6df59dd60f569d53f535d46f501d39f757d337229be16ce1a8f679993d62517eb5d0969957c154752793f54d312a347e915142a1d2d74b4d2cffffd2c74b0d2bf4aed2b74acd2af4aad2a74a8d29f4a6d2974a4d28f4a2d2874a0d27f49ed27749cd333fffd26347ed19344ad0c3416cff33e2cf233aece5337acd83346ccb3312cbe32decb132aaca43276c973242dd5b4b2c83af6ab31aa229dfa4da88d9f9273b9a4a5e995024978fba3458a721f3852a0a1b773ffff771ddc376fddbb76dddb376bddab769dda3767dd9b765dd93763dd8b761dd8375fdd7b75ddd7375bdd6bfffdd6373edc9370adbc36d6daf36a2da2366ed95363ad883606d7b35d2d6e359ed61356ad543536d473502d3a3772d33b22abe1ace2a8fa79a93da2527eb9d0a69997c2547927a3f58d322a387ea15182a2
open Friedland.Binary.PivotSteps
def mask := geometric 14196 14600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n114 := eval% (catRows 14196 (row 21 26 26 P) 114 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n114eq : catRows 14196 (row 21 26 26 P) 114 0 = block0n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block114n114 := eval% (catRows 14196 (row 21 26 26 P) 114 114)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block114n114eq : catRows 14196 (row 21 26 26 P) 114 114 = block114n114 := by decide +kernel
def block0n228 := block0n114 + (block114n114 <<< 1618344)
theorem block0n228eq : catRows 14196 (row 21 26 26 P) 228 0 = block0n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 0 block0n114 block114n114 block0n114eq block114n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block228n114 := eval% (catRows 14196 (row 21 26 26 P) 114 228)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block228n114eq : catRows 14196 (row 21 26 26 P) 114 228 = block228n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block342n114 := eval% (catRows 14196 (row 21 26 26 P) 114 342)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block342n114eq : catRows 14196 (row 21 26 26 P) 114 342 = block342n114 := by decide +kernel
def block228n228 := block228n114 + (block342n114 <<< 1618344)
theorem block228n228eq : catRows 14196 (row 21 26 26 P) 228 228 = block228n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 228 block228n114 block342n114 block228n114eq block342n114eq
def block0n456 := block0n228 + (block228n228 <<< 3236688)
theorem block0n456eq : catRows 14196 (row 21 26 26 P) 456 0 = block0n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 0 block0n228 block228n228 block0n228eq block228n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block456n114 := eval% (catRows 14196 (row 21 26 26 P) 114 456)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block456n114eq : catRows 14196 (row 21 26 26 P) 114 456 = block456n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block570n114 := eval% (catRows 14196 (row 21 26 26 P) 114 570)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block570n114eq : catRows 14196 (row 21 26 26 P) 114 570 = block570n114 := by decide +kernel
def block456n228 := block456n114 + (block570n114 <<< 1618344)
theorem block456n228eq : catRows 14196 (row 21 26 26 P) 228 456 = block456n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 456 block456n114 block570n114 block456n114eq block570n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block684n114 := eval% (catRows 14196 (row 21 26 26 P) 114 684)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block684n114eq : catRows 14196 (row 21 26 26 P) 114 684 = block684n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block798n114 := eval% (catRows 14196 (row 21 26 26 P) 114 798)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block798n114eq : catRows 14196 (row 21 26 26 P) 114 798 = block798n114 := by decide +kernel
def block684n228 := block684n114 + (block798n114 <<< 1618344)
theorem block684n228eq : catRows 14196 (row 21 26 26 P) 228 684 = block684n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 684 block684n114 block798n114 block684n114eq block798n114eq
def block456n456 := block456n228 + (block684n228 <<< 3236688)
theorem block456n456eq : catRows 14196 (row 21 26 26 P) 456 456 = block456n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 456 block456n228 block684n228 block456n228eq block684n228eq
def block0n912 := block0n456 + (block456n456 <<< 6473376)
theorem block0n912eq : catRows 14196 (row 21 26 26 P) 912 0 = block0n912 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 456 0 block0n456 block456n456 block0n456eq block456n456eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block912n114 := eval% (catRows 14196 (row 21 26 26 P) 114 912)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block912n114eq : catRows 14196 (row 21 26 26 P) 114 912 = block912n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1026n114 := eval% (catRows 14196 (row 21 26 26 P) 114 1026)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1026n114eq : catRows 14196 (row 21 26 26 P) 114 1026 = block1026n114 := by decide +kernel
def block912n228 := block912n114 + (block1026n114 <<< 1618344)
theorem block912n228eq : catRows 14196 (row 21 26 26 P) 228 912 = block912n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 912 block912n114 block1026n114 block912n114eq block1026n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1140n114 := eval% (catRows 14196 (row 21 26 26 P) 114 1140)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1140n114eq : catRows 14196 (row 21 26 26 P) 114 1140 = block1140n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1254n114 := eval% (catRows 14196 (row 21 26 26 P) 114 1254)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1254n114eq : catRows 14196 (row 21 26 26 P) 114 1254 = block1254n114 := by decide +kernel
def block1140n228 := block1140n114 + (block1254n114 <<< 1618344)
theorem block1140n228eq : catRows 14196 (row 21 26 26 P) 228 1140 = block1140n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 1140 block1140n114 block1254n114 block1140n114eq block1254n114eq
def block912n456 := block912n228 + (block1140n228 <<< 3236688)
theorem block912n456eq : catRows 14196 (row 21 26 26 P) 456 912 = block912n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 912 block912n228 block1140n228 block912n228eq block1140n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1368n114 := eval% (catRows 14196 (row 21 26 26 P) 114 1368)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1368n114eq : catRows 14196 (row 21 26 26 P) 114 1368 = block1368n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1482n114 := eval% (catRows 14196 (row 21 26 26 P) 114 1482)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1482n114eq : catRows 14196 (row 21 26 26 P) 114 1482 = block1482n114 := by decide +kernel
def block1368n228 := block1368n114 + (block1482n114 <<< 1618344)
theorem block1368n228eq : catRows 14196 (row 21 26 26 P) 228 1368 = block1368n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 1368 block1368n114 block1482n114 block1368n114eq block1482n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1596n114 := eval% (catRows 14196 (row 21 26 26 P) 114 1596)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1596n114eq : catRows 14196 (row 21 26 26 P) 114 1596 = block1596n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1710n115 := eval% (catRows 14196 (row 21 26 26 P) 115 1710)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1710n115eq : catRows 14196 (row 21 26 26 P) 115 1710 = block1710n115 := by decide +kernel
def block1596n229 := block1596n114 + (block1710n115 <<< 1618344)
theorem block1596n229eq : catRows 14196 (row 21 26 26 P) 229 1596 = block1596n229 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 115 1596 block1596n114 block1710n115 block1596n114eq block1710n115eq
def block1368n457 := block1368n228 + (block1596n229 <<< 3236688)
theorem block1368n457eq : catRows 14196 (row 21 26 26 P) 457 1368 = block1368n457 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 229 1368 block1368n228 block1596n229 block1368n228eq block1596n229eq
def block912n913 := block912n456 + (block1368n457 <<< 6473376)
theorem block912n913eq : catRows 14196 (row 21 26 26 P) 913 912 = block912n913 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 457 912 block912n456 block1368n457 block912n456eq block1368n457eq
def block0n1825 := block0n912 + (block912n913 <<< 12946752)
theorem block0n1825eq : catRows 14196 (row 21 26 26 P) 1825 0 = block0n1825 :=
  PivotSteps.join 14196 (row 21 26 26 P) 912 913 0 block0n912 block912n913 block0n912eq block912n913eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1825n114 := eval% (catRows 14196 (row 21 26 26 P) 114 1825)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1825n114eq : catRows 14196 (row 21 26 26 P) 114 1825 = block1825n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1939n114 := eval% (catRows 14196 (row 21 26 26 P) 114 1939)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1939n114eq : catRows 14196 (row 21 26 26 P) 114 1939 = block1939n114 := by decide +kernel
def block1825n228 := block1825n114 + (block1939n114 <<< 1618344)
theorem block1825n228eq : catRows 14196 (row 21 26 26 P) 228 1825 = block1825n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 1825 block1825n114 block1939n114 block1825n114eq block1939n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2053n114 := eval% (catRows 14196 (row 21 26 26 P) 114 2053)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2053n114eq : catRows 14196 (row 21 26 26 P) 114 2053 = block2053n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2167n114 := eval% (catRows 14196 (row 21 26 26 P) 114 2167)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2167n114eq : catRows 14196 (row 21 26 26 P) 114 2167 = block2167n114 := by decide +kernel
def block2053n228 := block2053n114 + (block2167n114 <<< 1618344)
theorem block2053n228eq : catRows 14196 (row 21 26 26 P) 228 2053 = block2053n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 2053 block2053n114 block2167n114 block2053n114eq block2167n114eq
def block1825n456 := block1825n228 + (block2053n228 <<< 3236688)
theorem block1825n456eq : catRows 14196 (row 21 26 26 P) 456 1825 = block1825n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 1825 block1825n228 block2053n228 block1825n228eq block2053n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2281n114 := eval% (catRows 14196 (row 21 26 26 P) 114 2281)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2281n114eq : catRows 14196 (row 21 26 26 P) 114 2281 = block2281n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2395n114 := eval% (catRows 14196 (row 21 26 26 P) 114 2395)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2395n114eq : catRows 14196 (row 21 26 26 P) 114 2395 = block2395n114 := by decide +kernel
def block2281n228 := block2281n114 + (block2395n114 <<< 1618344)
theorem block2281n228eq : catRows 14196 (row 21 26 26 P) 228 2281 = block2281n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 2281 block2281n114 block2395n114 block2281n114eq block2395n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2509n114 := eval% (catRows 14196 (row 21 26 26 P) 114 2509)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2509n114eq : catRows 14196 (row 21 26 26 P) 114 2509 = block2509n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2623n114 := eval% (catRows 14196 (row 21 26 26 P) 114 2623)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2623n114eq : catRows 14196 (row 21 26 26 P) 114 2623 = block2623n114 := by decide +kernel
def block2509n228 := block2509n114 + (block2623n114 <<< 1618344)
theorem block2509n228eq : catRows 14196 (row 21 26 26 P) 228 2509 = block2509n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 2509 block2509n114 block2623n114 block2509n114eq block2623n114eq
def block2281n456 := block2281n228 + (block2509n228 <<< 3236688)
theorem block2281n456eq : catRows 14196 (row 21 26 26 P) 456 2281 = block2281n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 2281 block2281n228 block2509n228 block2281n228eq block2509n228eq
def block1825n912 := block1825n456 + (block2281n456 <<< 6473376)
theorem block1825n912eq : catRows 14196 (row 21 26 26 P) 912 1825 = block1825n912 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 456 1825 block1825n456 block2281n456 block1825n456eq block2281n456eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2737n114 := eval% (catRows 14196 (row 21 26 26 P) 114 2737)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2737n114eq : catRows 14196 (row 21 26 26 P) 114 2737 = block2737n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2851n114 := eval% (catRows 14196 (row 21 26 26 P) 114 2851)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2851n114eq : catRows 14196 (row 21 26 26 P) 114 2851 = block2851n114 := by decide +kernel
def block2737n228 := block2737n114 + (block2851n114 <<< 1618344)
theorem block2737n228eq : catRows 14196 (row 21 26 26 P) 228 2737 = block2737n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 2737 block2737n114 block2851n114 block2737n114eq block2851n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2965n114 := eval% (catRows 14196 (row 21 26 26 P) 114 2965)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2965n114eq : catRows 14196 (row 21 26 26 P) 114 2965 = block2965n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3079n114 := eval% (catRows 14196 (row 21 26 26 P) 114 3079)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3079n114eq : catRows 14196 (row 21 26 26 P) 114 3079 = block3079n114 := by decide +kernel
def block2965n228 := block2965n114 + (block3079n114 <<< 1618344)
theorem block2965n228eq : catRows 14196 (row 21 26 26 P) 228 2965 = block2965n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 2965 block2965n114 block3079n114 block2965n114eq block3079n114eq
def block2737n456 := block2737n228 + (block2965n228 <<< 3236688)
theorem block2737n456eq : catRows 14196 (row 21 26 26 P) 456 2737 = block2737n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 2737 block2737n228 block2965n228 block2737n228eq block2965n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3193n114 := eval% (catRows 14196 (row 21 26 26 P) 114 3193)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3193n114eq : catRows 14196 (row 21 26 26 P) 114 3193 = block3193n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3307n114 := eval% (catRows 14196 (row 21 26 26 P) 114 3307)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3307n114eq : catRows 14196 (row 21 26 26 P) 114 3307 = block3307n114 := by decide +kernel
def block3193n228 := block3193n114 + (block3307n114 <<< 1618344)
theorem block3193n228eq : catRows 14196 (row 21 26 26 P) 228 3193 = block3193n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 3193 block3193n114 block3307n114 block3193n114eq block3307n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3421n114 := eval% (catRows 14196 (row 21 26 26 P) 114 3421)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3421n114eq : catRows 14196 (row 21 26 26 P) 114 3421 = block3421n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3535n115 := eval% (catRows 14196 (row 21 26 26 P) 115 3535)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3535n115eq : catRows 14196 (row 21 26 26 P) 115 3535 = block3535n115 := by decide +kernel
def block3421n229 := block3421n114 + (block3535n115 <<< 1618344)
theorem block3421n229eq : catRows 14196 (row 21 26 26 P) 229 3421 = block3421n229 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 115 3421 block3421n114 block3535n115 block3421n114eq block3535n115eq
def block3193n457 := block3193n228 + (block3421n229 <<< 3236688)
theorem block3193n457eq : catRows 14196 (row 21 26 26 P) 457 3193 = block3193n457 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 229 3193 block3193n228 block3421n229 block3193n228eq block3421n229eq
def block2737n913 := block2737n456 + (block3193n457 <<< 6473376)
theorem block2737n913eq : catRows 14196 (row 21 26 26 P) 913 2737 = block2737n913 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 457 2737 block2737n456 block3193n457 block2737n456eq block3193n457eq
def block1825n1825 := block1825n912 + (block2737n913 <<< 12946752)
theorem block1825n1825eq : catRows 14196 (row 21 26 26 P) 1825 1825 = block1825n1825 :=
  PivotSteps.join 14196 (row 21 26 26 P) 912 913 1825 block1825n912 block2737n913 block1825n912eq block2737n913eq
def block0n3650 := block0n1825 + (block1825n1825 <<< 25907700)
theorem block0n3650eq : catRows 14196 (row 21 26 26 P) 3650 0 = block0n3650 :=
  PivotSteps.join 14196 (row 21 26 26 P) 1825 1825 0 block0n1825 block1825n1825 block0n1825eq block1825n1825eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3650n114 := eval% (catRows 14196 (row 21 26 26 P) 114 3650)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3650n114eq : catRows 14196 (row 21 26 26 P) 114 3650 = block3650n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3764n114 := eval% (catRows 14196 (row 21 26 26 P) 114 3764)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3764n114eq : catRows 14196 (row 21 26 26 P) 114 3764 = block3764n114 := by decide +kernel
def block3650n228 := block3650n114 + (block3764n114 <<< 1618344)
theorem block3650n228eq : catRows 14196 (row 21 26 26 P) 228 3650 = block3650n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 3650 block3650n114 block3764n114 block3650n114eq block3764n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3878n114 := eval% (catRows 14196 (row 21 26 26 P) 114 3878)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3878n114eq : catRows 14196 (row 21 26 26 P) 114 3878 = block3878n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3992n114 := eval% (catRows 14196 (row 21 26 26 P) 114 3992)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3992n114eq : catRows 14196 (row 21 26 26 P) 114 3992 = block3992n114 := by decide +kernel
def block3878n228 := block3878n114 + (block3992n114 <<< 1618344)
theorem block3878n228eq : catRows 14196 (row 21 26 26 P) 228 3878 = block3878n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 3878 block3878n114 block3992n114 block3878n114eq block3992n114eq
def block3650n456 := block3650n228 + (block3878n228 <<< 3236688)
theorem block3650n456eq : catRows 14196 (row 21 26 26 P) 456 3650 = block3650n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 3650 block3650n228 block3878n228 block3650n228eq block3878n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4106n114 := eval% (catRows 14196 (row 21 26 26 P) 114 4106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4106n114eq : catRows 14196 (row 21 26 26 P) 114 4106 = block4106n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4220n114 := eval% (catRows 14196 (row 21 26 26 P) 114 4220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4220n114eq : catRows 14196 (row 21 26 26 P) 114 4220 = block4220n114 := by decide +kernel
def block4106n228 := block4106n114 + (block4220n114 <<< 1618344)
theorem block4106n228eq : catRows 14196 (row 21 26 26 P) 228 4106 = block4106n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 4106 block4106n114 block4220n114 block4106n114eq block4220n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4334n114 := eval% (catRows 14196 (row 21 26 26 P) 114 4334)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4334n114eq : catRows 14196 (row 21 26 26 P) 114 4334 = block4334n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4448n114 := eval% (catRows 14196 (row 21 26 26 P) 114 4448)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4448n114eq : catRows 14196 (row 21 26 26 P) 114 4448 = block4448n114 := by decide +kernel
def block4334n228 := block4334n114 + (block4448n114 <<< 1618344)
theorem block4334n228eq : catRows 14196 (row 21 26 26 P) 228 4334 = block4334n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 4334 block4334n114 block4448n114 block4334n114eq block4448n114eq
def block4106n456 := block4106n228 + (block4334n228 <<< 3236688)
theorem block4106n456eq : catRows 14196 (row 21 26 26 P) 456 4106 = block4106n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 4106 block4106n228 block4334n228 block4106n228eq block4334n228eq
def block3650n912 := block3650n456 + (block4106n456 <<< 6473376)
theorem block3650n912eq : catRows 14196 (row 21 26 26 P) 912 3650 = block3650n912 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 456 3650 block3650n456 block4106n456 block3650n456eq block4106n456eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4562n114 := eval% (catRows 14196 (row 21 26 26 P) 114 4562)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4562n114eq : catRows 14196 (row 21 26 26 P) 114 4562 = block4562n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4676n114 := eval% (catRows 14196 (row 21 26 26 P) 114 4676)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4676n114eq : catRows 14196 (row 21 26 26 P) 114 4676 = block4676n114 := by decide +kernel
def block4562n228 := block4562n114 + (block4676n114 <<< 1618344)
theorem block4562n228eq : catRows 14196 (row 21 26 26 P) 228 4562 = block4562n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 4562 block4562n114 block4676n114 block4562n114eq block4676n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4790n114 := eval% (catRows 14196 (row 21 26 26 P) 114 4790)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4790n114eq : catRows 14196 (row 21 26 26 P) 114 4790 = block4790n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4904n114 := eval% (catRows 14196 (row 21 26 26 P) 114 4904)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4904n114eq : catRows 14196 (row 21 26 26 P) 114 4904 = block4904n114 := by decide +kernel
def block4790n228 := block4790n114 + (block4904n114 <<< 1618344)
theorem block4790n228eq : catRows 14196 (row 21 26 26 P) 228 4790 = block4790n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 4790 block4790n114 block4904n114 block4790n114eq block4904n114eq
def block4562n456 := block4562n228 + (block4790n228 <<< 3236688)
theorem block4562n456eq : catRows 14196 (row 21 26 26 P) 456 4562 = block4562n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 4562 block4562n228 block4790n228 block4562n228eq block4790n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5018n114 := eval% (catRows 14196 (row 21 26 26 P) 114 5018)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5018n114eq : catRows 14196 (row 21 26 26 P) 114 5018 = block5018n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5132n114 := eval% (catRows 14196 (row 21 26 26 P) 114 5132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5132n114eq : catRows 14196 (row 21 26 26 P) 114 5132 = block5132n114 := by decide +kernel
def block5018n228 := block5018n114 + (block5132n114 <<< 1618344)
theorem block5018n228eq : catRows 14196 (row 21 26 26 P) 228 5018 = block5018n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 5018 block5018n114 block5132n114 block5018n114eq block5132n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5246n114 := eval% (catRows 14196 (row 21 26 26 P) 114 5246)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5246n114eq : catRows 14196 (row 21 26 26 P) 114 5246 = block5246n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5360n115 := eval% (catRows 14196 (row 21 26 26 P) 115 5360)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5360n115eq : catRows 14196 (row 21 26 26 P) 115 5360 = block5360n115 := by decide +kernel
def block5246n229 := block5246n114 + (block5360n115 <<< 1618344)
theorem block5246n229eq : catRows 14196 (row 21 26 26 P) 229 5246 = block5246n229 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 115 5246 block5246n114 block5360n115 block5246n114eq block5360n115eq
def block5018n457 := block5018n228 + (block5246n229 <<< 3236688)
theorem block5018n457eq : catRows 14196 (row 21 26 26 P) 457 5018 = block5018n457 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 229 5018 block5018n228 block5246n229 block5018n228eq block5246n229eq
def block4562n913 := block4562n456 + (block5018n457 <<< 6473376)
theorem block4562n913eq : catRows 14196 (row 21 26 26 P) 913 4562 = block4562n913 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 457 4562 block4562n456 block5018n457 block4562n456eq block5018n457eq
def block3650n1825 := block3650n912 + (block4562n913 <<< 12946752)
theorem block3650n1825eq : catRows 14196 (row 21 26 26 P) 1825 3650 = block3650n1825 :=
  PivotSteps.join 14196 (row 21 26 26 P) 912 913 3650 block3650n912 block4562n913 block3650n912eq block4562n913eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5475n114 := eval% (catRows 14196 (row 21 26 26 P) 114 5475)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5475n114eq : catRows 14196 (row 21 26 26 P) 114 5475 = block5475n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5589n114 := eval% (catRows 14196 (row 21 26 26 P) 114 5589)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5589n114eq : catRows 14196 (row 21 26 26 P) 114 5589 = block5589n114 := by decide +kernel
def block5475n228 := block5475n114 + (block5589n114 <<< 1618344)
theorem block5475n228eq : catRows 14196 (row 21 26 26 P) 228 5475 = block5475n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 5475 block5475n114 block5589n114 block5475n114eq block5589n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5703n114 := eval% (catRows 14196 (row 21 26 26 P) 114 5703)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5703n114eq : catRows 14196 (row 21 26 26 P) 114 5703 = block5703n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5817n114 := eval% (catRows 14196 (row 21 26 26 P) 114 5817)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5817n114eq : catRows 14196 (row 21 26 26 P) 114 5817 = block5817n114 := by decide +kernel
def block5703n228 := block5703n114 + (block5817n114 <<< 1618344)
theorem block5703n228eq : catRows 14196 (row 21 26 26 P) 228 5703 = block5703n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 5703 block5703n114 block5817n114 block5703n114eq block5817n114eq
def block5475n456 := block5475n228 + (block5703n228 <<< 3236688)
theorem block5475n456eq : catRows 14196 (row 21 26 26 P) 456 5475 = block5475n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 5475 block5475n228 block5703n228 block5475n228eq block5703n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5931n114 := eval% (catRows 14196 (row 21 26 26 P) 114 5931)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5931n114eq : catRows 14196 (row 21 26 26 P) 114 5931 = block5931n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6045n114 := eval% (catRows 14196 (row 21 26 26 P) 114 6045)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6045n114eq : catRows 14196 (row 21 26 26 P) 114 6045 = block6045n114 := by decide +kernel
def block5931n228 := block5931n114 + (block6045n114 <<< 1618344)
theorem block5931n228eq : catRows 14196 (row 21 26 26 P) 228 5931 = block5931n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 5931 block5931n114 block6045n114 block5931n114eq block6045n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6159n114 := eval% (catRows 14196 (row 21 26 26 P) 114 6159)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6159n114eq : catRows 14196 (row 21 26 26 P) 114 6159 = block6159n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6273n114 := eval% (catRows 14196 (row 21 26 26 P) 114 6273)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6273n114eq : catRows 14196 (row 21 26 26 P) 114 6273 = block6273n114 := by decide +kernel
def block6159n228 := block6159n114 + (block6273n114 <<< 1618344)
theorem block6159n228eq : catRows 14196 (row 21 26 26 P) 228 6159 = block6159n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 6159 block6159n114 block6273n114 block6159n114eq block6273n114eq
def block5931n456 := block5931n228 + (block6159n228 <<< 3236688)
theorem block5931n456eq : catRows 14196 (row 21 26 26 P) 456 5931 = block5931n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 5931 block5931n228 block6159n228 block5931n228eq block6159n228eq
def block5475n912 := block5475n456 + (block5931n456 <<< 6473376)
theorem block5475n912eq : catRows 14196 (row 21 26 26 P) 912 5475 = block5475n912 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 456 5475 block5475n456 block5931n456 block5475n456eq block5931n456eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6387n114 := eval% (catRows 14196 (row 21 26 26 P) 114 6387)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6387n114eq : catRows 14196 (row 21 26 26 P) 114 6387 = block6387n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6501n114 := eval% (catRows 14196 (row 21 26 26 P) 114 6501)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6501n114eq : catRows 14196 (row 21 26 26 P) 114 6501 = block6501n114 := by decide +kernel
def block6387n228 := block6387n114 + (block6501n114 <<< 1618344)
theorem block6387n228eq : catRows 14196 (row 21 26 26 P) 228 6387 = block6387n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 6387 block6387n114 block6501n114 block6387n114eq block6501n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6615n114 := eval% (catRows 14196 (row 21 26 26 P) 114 6615)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6615n114eq : catRows 14196 (row 21 26 26 P) 114 6615 = block6615n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6729n114 := eval% (catRows 14196 (row 21 26 26 P) 114 6729)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6729n114eq : catRows 14196 (row 21 26 26 P) 114 6729 = block6729n114 := by decide +kernel
def block6615n228 := block6615n114 + (block6729n114 <<< 1618344)
theorem block6615n228eq : catRows 14196 (row 21 26 26 P) 228 6615 = block6615n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 6615 block6615n114 block6729n114 block6615n114eq block6729n114eq
def block6387n456 := block6387n228 + (block6615n228 <<< 3236688)
theorem block6387n456eq : catRows 14196 (row 21 26 26 P) 456 6387 = block6387n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 6387 block6387n228 block6615n228 block6387n228eq block6615n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6843n114 := eval% (catRows 14196 (row 21 26 26 P) 114 6843)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6843n114eq : catRows 14196 (row 21 26 26 P) 114 6843 = block6843n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6957n114 := eval% (catRows 14196 (row 21 26 26 P) 114 6957)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6957n114eq : catRows 14196 (row 21 26 26 P) 114 6957 = block6957n114 := by decide +kernel
def block6843n228 := block6843n114 + (block6957n114 <<< 1618344)
theorem block6843n228eq : catRows 14196 (row 21 26 26 P) 228 6843 = block6843n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 6843 block6843n114 block6957n114 block6843n114eq block6957n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7071n114 := eval% (catRows 14196 (row 21 26 26 P) 114 7071)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7071n114eq : catRows 14196 (row 21 26 26 P) 114 7071 = block7071n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7185n115 := eval% (catRows 14196 (row 21 26 26 P) 115 7185)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7185n115eq : catRows 14196 (row 21 26 26 P) 115 7185 = block7185n115 := by decide +kernel
def block7071n229 := block7071n114 + (block7185n115 <<< 1618344)
theorem block7071n229eq : catRows 14196 (row 21 26 26 P) 229 7071 = block7071n229 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 115 7071 block7071n114 block7185n115 block7071n114eq block7185n115eq
def block6843n457 := block6843n228 + (block7071n229 <<< 3236688)
theorem block6843n457eq : catRows 14196 (row 21 26 26 P) 457 6843 = block6843n457 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 229 6843 block6843n228 block7071n229 block6843n228eq block7071n229eq
def block6387n913 := block6387n456 + (block6843n457 <<< 6473376)
theorem block6387n913eq : catRows 14196 (row 21 26 26 P) 913 6387 = block6387n913 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 457 6387 block6387n456 block6843n457 block6387n456eq block6843n457eq
def block5475n1825 := block5475n912 + (block6387n913 <<< 12946752)
theorem block5475n1825eq : catRows 14196 (row 21 26 26 P) 1825 5475 = block5475n1825 :=
  PivotSteps.join 14196 (row 21 26 26 P) 912 913 5475 block5475n912 block6387n913 block5475n912eq block6387n913eq
def block3650n3650 := block3650n1825 + (block5475n1825 <<< 25907700)
theorem block3650n3650eq : catRows 14196 (row 21 26 26 P) 3650 3650 = block3650n3650 :=
  PivotSteps.join 14196 (row 21 26 26 P) 1825 1825 3650 block3650n1825 block5475n1825 block3650n1825eq block5475n1825eq
def block0n7300 := block0n3650 + (block3650n3650 <<< 51815400)
theorem block0n7300eq : catRows 14196 (row 21 26 26 P) 7300 0 = block0n7300 :=
  PivotSteps.join 14196 (row 21 26 26 P) 3650 3650 0 block0n3650 block3650n3650 block0n3650eq block3650n3650eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7300n114 := eval% (catRows 14196 (row 21 26 26 P) 114 7300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7300n114eq : catRows 14196 (row 21 26 26 P) 114 7300 = block7300n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7414n114 := eval% (catRows 14196 (row 21 26 26 P) 114 7414)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7414n114eq : catRows 14196 (row 21 26 26 P) 114 7414 = block7414n114 := by decide +kernel
def block7300n228 := block7300n114 + (block7414n114 <<< 1618344)
theorem block7300n228eq : catRows 14196 (row 21 26 26 P) 228 7300 = block7300n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 7300 block7300n114 block7414n114 block7300n114eq block7414n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7528n114 := eval% (catRows 14196 (row 21 26 26 P) 114 7528)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7528n114eq : catRows 14196 (row 21 26 26 P) 114 7528 = block7528n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7642n114 := eval% (catRows 14196 (row 21 26 26 P) 114 7642)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7642n114eq : catRows 14196 (row 21 26 26 P) 114 7642 = block7642n114 := by decide +kernel
def block7528n228 := block7528n114 + (block7642n114 <<< 1618344)
theorem block7528n228eq : catRows 14196 (row 21 26 26 P) 228 7528 = block7528n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 7528 block7528n114 block7642n114 block7528n114eq block7642n114eq
def block7300n456 := block7300n228 + (block7528n228 <<< 3236688)
theorem block7300n456eq : catRows 14196 (row 21 26 26 P) 456 7300 = block7300n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 7300 block7300n228 block7528n228 block7300n228eq block7528n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7756n114 := eval% (catRows 14196 (row 21 26 26 P) 114 7756)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7756n114eq : catRows 14196 (row 21 26 26 P) 114 7756 = block7756n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7870n114 := eval% (catRows 14196 (row 21 26 26 P) 114 7870)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7870n114eq : catRows 14196 (row 21 26 26 P) 114 7870 = block7870n114 := by decide +kernel
def block7756n228 := block7756n114 + (block7870n114 <<< 1618344)
theorem block7756n228eq : catRows 14196 (row 21 26 26 P) 228 7756 = block7756n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 7756 block7756n114 block7870n114 block7756n114eq block7870n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7984n114 := eval% (catRows 14196 (row 21 26 26 P) 114 7984)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7984n114eq : catRows 14196 (row 21 26 26 P) 114 7984 = block7984n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8098n114 := eval% (catRows 14196 (row 21 26 26 P) 114 8098)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8098n114eq : catRows 14196 (row 21 26 26 P) 114 8098 = block8098n114 := by decide +kernel
def block7984n228 := block7984n114 + (block8098n114 <<< 1618344)
theorem block7984n228eq : catRows 14196 (row 21 26 26 P) 228 7984 = block7984n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 7984 block7984n114 block8098n114 block7984n114eq block8098n114eq
def block7756n456 := block7756n228 + (block7984n228 <<< 3236688)
theorem block7756n456eq : catRows 14196 (row 21 26 26 P) 456 7756 = block7756n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 7756 block7756n228 block7984n228 block7756n228eq block7984n228eq
def block7300n912 := block7300n456 + (block7756n456 <<< 6473376)
theorem block7300n912eq : catRows 14196 (row 21 26 26 P) 912 7300 = block7300n912 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 456 7300 block7300n456 block7756n456 block7300n456eq block7756n456eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8212n114 := eval% (catRows 14196 (row 21 26 26 P) 114 8212)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8212n114eq : catRows 14196 (row 21 26 26 P) 114 8212 = block8212n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8326n114 := eval% (catRows 14196 (row 21 26 26 P) 114 8326)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8326n114eq : catRows 14196 (row 21 26 26 P) 114 8326 = block8326n114 := by decide +kernel
def block8212n228 := block8212n114 + (block8326n114 <<< 1618344)
theorem block8212n228eq : catRows 14196 (row 21 26 26 P) 228 8212 = block8212n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 8212 block8212n114 block8326n114 block8212n114eq block8326n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8440n114 := eval% (catRows 14196 (row 21 26 26 P) 114 8440)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8440n114eq : catRows 14196 (row 21 26 26 P) 114 8440 = block8440n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8554n114 := eval% (catRows 14196 (row 21 26 26 P) 114 8554)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8554n114eq : catRows 14196 (row 21 26 26 P) 114 8554 = block8554n114 := by decide +kernel
def block8440n228 := block8440n114 + (block8554n114 <<< 1618344)
theorem block8440n228eq : catRows 14196 (row 21 26 26 P) 228 8440 = block8440n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 8440 block8440n114 block8554n114 block8440n114eq block8554n114eq
def block8212n456 := block8212n228 + (block8440n228 <<< 3236688)
theorem block8212n456eq : catRows 14196 (row 21 26 26 P) 456 8212 = block8212n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 8212 block8212n228 block8440n228 block8212n228eq block8440n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8668n114 := eval% (catRows 14196 (row 21 26 26 P) 114 8668)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8668n114eq : catRows 14196 (row 21 26 26 P) 114 8668 = block8668n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8782n114 := eval% (catRows 14196 (row 21 26 26 P) 114 8782)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8782n114eq : catRows 14196 (row 21 26 26 P) 114 8782 = block8782n114 := by decide +kernel
def block8668n228 := block8668n114 + (block8782n114 <<< 1618344)
theorem block8668n228eq : catRows 14196 (row 21 26 26 P) 228 8668 = block8668n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 8668 block8668n114 block8782n114 block8668n114eq block8782n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8896n114 := eval% (catRows 14196 (row 21 26 26 P) 114 8896)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8896n114eq : catRows 14196 (row 21 26 26 P) 114 8896 = block8896n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9010n115 := eval% (catRows 14196 (row 21 26 26 P) 115 9010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9010n115eq : catRows 14196 (row 21 26 26 P) 115 9010 = block9010n115 := by decide +kernel
def block8896n229 := block8896n114 + (block9010n115 <<< 1618344)
theorem block8896n229eq : catRows 14196 (row 21 26 26 P) 229 8896 = block8896n229 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 115 8896 block8896n114 block9010n115 block8896n114eq block9010n115eq
def block8668n457 := block8668n228 + (block8896n229 <<< 3236688)
theorem block8668n457eq : catRows 14196 (row 21 26 26 P) 457 8668 = block8668n457 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 229 8668 block8668n228 block8896n229 block8668n228eq block8896n229eq
def block8212n913 := block8212n456 + (block8668n457 <<< 6473376)
theorem block8212n913eq : catRows 14196 (row 21 26 26 P) 913 8212 = block8212n913 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 457 8212 block8212n456 block8668n457 block8212n456eq block8668n457eq
def block7300n1825 := block7300n912 + (block8212n913 <<< 12946752)
theorem block7300n1825eq : catRows 14196 (row 21 26 26 P) 1825 7300 = block7300n1825 :=
  PivotSteps.join 14196 (row 21 26 26 P) 912 913 7300 block7300n912 block8212n913 block7300n912eq block8212n913eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9125n114 := eval% (catRows 14196 (row 21 26 26 P) 114 9125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9125n114eq : catRows 14196 (row 21 26 26 P) 114 9125 = block9125n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9239n114 := eval% (catRows 14196 (row 21 26 26 P) 114 9239)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9239n114eq : catRows 14196 (row 21 26 26 P) 114 9239 = block9239n114 := by decide +kernel
def block9125n228 := block9125n114 + (block9239n114 <<< 1618344)
theorem block9125n228eq : catRows 14196 (row 21 26 26 P) 228 9125 = block9125n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 9125 block9125n114 block9239n114 block9125n114eq block9239n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9353n114 := eval% (catRows 14196 (row 21 26 26 P) 114 9353)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9353n114eq : catRows 14196 (row 21 26 26 P) 114 9353 = block9353n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9467n114 := eval% (catRows 14196 (row 21 26 26 P) 114 9467)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9467n114eq : catRows 14196 (row 21 26 26 P) 114 9467 = block9467n114 := by decide +kernel
def block9353n228 := block9353n114 + (block9467n114 <<< 1618344)
theorem block9353n228eq : catRows 14196 (row 21 26 26 P) 228 9353 = block9353n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 9353 block9353n114 block9467n114 block9353n114eq block9467n114eq
def block9125n456 := block9125n228 + (block9353n228 <<< 3236688)
theorem block9125n456eq : catRows 14196 (row 21 26 26 P) 456 9125 = block9125n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 9125 block9125n228 block9353n228 block9125n228eq block9353n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9581n114 := eval% (catRows 14196 (row 21 26 26 P) 114 9581)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9581n114eq : catRows 14196 (row 21 26 26 P) 114 9581 = block9581n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9695n114 := eval% (catRows 14196 (row 21 26 26 P) 114 9695)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9695n114eq : catRows 14196 (row 21 26 26 P) 114 9695 = block9695n114 := by decide +kernel
def block9581n228 := block9581n114 + (block9695n114 <<< 1618344)
theorem block9581n228eq : catRows 14196 (row 21 26 26 P) 228 9581 = block9581n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 9581 block9581n114 block9695n114 block9581n114eq block9695n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9809n114 := eval% (catRows 14196 (row 21 26 26 P) 114 9809)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9809n114eq : catRows 14196 (row 21 26 26 P) 114 9809 = block9809n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9923n114 := eval% (catRows 14196 (row 21 26 26 P) 114 9923)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9923n114eq : catRows 14196 (row 21 26 26 P) 114 9923 = block9923n114 := by decide +kernel
def block9809n228 := block9809n114 + (block9923n114 <<< 1618344)
theorem block9809n228eq : catRows 14196 (row 21 26 26 P) 228 9809 = block9809n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 9809 block9809n114 block9923n114 block9809n114eq block9923n114eq
def block9581n456 := block9581n228 + (block9809n228 <<< 3236688)
theorem block9581n456eq : catRows 14196 (row 21 26 26 P) 456 9581 = block9581n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 9581 block9581n228 block9809n228 block9581n228eq block9809n228eq
def block9125n912 := block9125n456 + (block9581n456 <<< 6473376)
theorem block9125n912eq : catRows 14196 (row 21 26 26 P) 912 9125 = block9125n912 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 456 9125 block9125n456 block9581n456 block9125n456eq block9581n456eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10037n114 := eval% (catRows 14196 (row 21 26 26 P) 114 10037)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10037n114eq : catRows 14196 (row 21 26 26 P) 114 10037 = block10037n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10151n114 := eval% (catRows 14196 (row 21 26 26 P) 114 10151)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10151n114eq : catRows 14196 (row 21 26 26 P) 114 10151 = block10151n114 := by decide +kernel
def block10037n228 := block10037n114 + (block10151n114 <<< 1618344)
theorem block10037n228eq : catRows 14196 (row 21 26 26 P) 228 10037 = block10037n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 10037 block10037n114 block10151n114 block10037n114eq block10151n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10265n114 := eval% (catRows 14196 (row 21 26 26 P) 114 10265)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10265n114eq : catRows 14196 (row 21 26 26 P) 114 10265 = block10265n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10379n114 := eval% (catRows 14196 (row 21 26 26 P) 114 10379)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10379n114eq : catRows 14196 (row 21 26 26 P) 114 10379 = block10379n114 := by decide +kernel
def block10265n228 := block10265n114 + (block10379n114 <<< 1618344)
theorem block10265n228eq : catRows 14196 (row 21 26 26 P) 228 10265 = block10265n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 10265 block10265n114 block10379n114 block10265n114eq block10379n114eq
def block10037n456 := block10037n228 + (block10265n228 <<< 3236688)
theorem block10037n456eq : catRows 14196 (row 21 26 26 P) 456 10037 = block10037n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 10037 block10037n228 block10265n228 block10037n228eq block10265n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10493n114 := eval% (catRows 14196 (row 21 26 26 P) 114 10493)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10493n114eq : catRows 14196 (row 21 26 26 P) 114 10493 = block10493n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10607n114 := eval% (catRows 14196 (row 21 26 26 P) 114 10607)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10607n114eq : catRows 14196 (row 21 26 26 P) 114 10607 = block10607n114 := by decide +kernel
def block10493n228 := block10493n114 + (block10607n114 <<< 1618344)
theorem block10493n228eq : catRows 14196 (row 21 26 26 P) 228 10493 = block10493n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 10493 block10493n114 block10607n114 block10493n114eq block10607n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10721n114 := eval% (catRows 14196 (row 21 26 26 P) 114 10721)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10721n114eq : catRows 14196 (row 21 26 26 P) 114 10721 = block10721n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10835n115 := eval% (catRows 14196 (row 21 26 26 P) 115 10835)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10835n115eq : catRows 14196 (row 21 26 26 P) 115 10835 = block10835n115 := by decide +kernel
def block10721n229 := block10721n114 + (block10835n115 <<< 1618344)
theorem block10721n229eq : catRows 14196 (row 21 26 26 P) 229 10721 = block10721n229 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 115 10721 block10721n114 block10835n115 block10721n114eq block10835n115eq
def block10493n457 := block10493n228 + (block10721n229 <<< 3236688)
theorem block10493n457eq : catRows 14196 (row 21 26 26 P) 457 10493 = block10493n457 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 229 10493 block10493n228 block10721n229 block10493n228eq block10721n229eq
def block10037n913 := block10037n456 + (block10493n457 <<< 6473376)
theorem block10037n913eq : catRows 14196 (row 21 26 26 P) 913 10037 = block10037n913 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 457 10037 block10037n456 block10493n457 block10037n456eq block10493n457eq
def block9125n1825 := block9125n912 + (block10037n913 <<< 12946752)
theorem block9125n1825eq : catRows 14196 (row 21 26 26 P) 1825 9125 = block9125n1825 :=
  PivotSteps.join 14196 (row 21 26 26 P) 912 913 9125 block9125n912 block10037n913 block9125n912eq block10037n913eq
def block7300n3650 := block7300n1825 + (block9125n1825 <<< 25907700)
theorem block7300n3650eq : catRows 14196 (row 21 26 26 P) 3650 7300 = block7300n3650 :=
  PivotSteps.join 14196 (row 21 26 26 P) 1825 1825 7300 block7300n1825 block9125n1825 block7300n1825eq block9125n1825eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10950n114 := eval% (catRows 14196 (row 21 26 26 P) 114 10950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10950n114eq : catRows 14196 (row 21 26 26 P) 114 10950 = block10950n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11064n114 := eval% (catRows 14196 (row 21 26 26 P) 114 11064)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11064n114eq : catRows 14196 (row 21 26 26 P) 114 11064 = block11064n114 := by decide +kernel
def block10950n228 := block10950n114 + (block11064n114 <<< 1618344)
theorem block10950n228eq : catRows 14196 (row 21 26 26 P) 228 10950 = block10950n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 10950 block10950n114 block11064n114 block10950n114eq block11064n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11178n114 := eval% (catRows 14196 (row 21 26 26 P) 114 11178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11178n114eq : catRows 14196 (row 21 26 26 P) 114 11178 = block11178n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11292n114 := eval% (catRows 14196 (row 21 26 26 P) 114 11292)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11292n114eq : catRows 14196 (row 21 26 26 P) 114 11292 = block11292n114 := by decide +kernel
def block11178n228 := block11178n114 + (block11292n114 <<< 1618344)
theorem block11178n228eq : catRows 14196 (row 21 26 26 P) 228 11178 = block11178n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 11178 block11178n114 block11292n114 block11178n114eq block11292n114eq
def block10950n456 := block10950n228 + (block11178n228 <<< 3236688)
theorem block10950n456eq : catRows 14196 (row 21 26 26 P) 456 10950 = block10950n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 10950 block10950n228 block11178n228 block10950n228eq block11178n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11406n114 := eval% (catRows 14196 (row 21 26 26 P) 114 11406)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11406n114eq : catRows 14196 (row 21 26 26 P) 114 11406 = block11406n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11520n114 := eval% (catRows 14196 (row 21 26 26 P) 114 11520)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11520n114eq : catRows 14196 (row 21 26 26 P) 114 11520 = block11520n114 := by decide +kernel
def block11406n228 := block11406n114 + (block11520n114 <<< 1618344)
theorem block11406n228eq : catRows 14196 (row 21 26 26 P) 228 11406 = block11406n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 11406 block11406n114 block11520n114 block11406n114eq block11520n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11634n114 := eval% (catRows 14196 (row 21 26 26 P) 114 11634)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11634n114eq : catRows 14196 (row 21 26 26 P) 114 11634 = block11634n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11748n114 := eval% (catRows 14196 (row 21 26 26 P) 114 11748)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11748n114eq : catRows 14196 (row 21 26 26 P) 114 11748 = block11748n114 := by decide +kernel
def block11634n228 := block11634n114 + (block11748n114 <<< 1618344)
theorem block11634n228eq : catRows 14196 (row 21 26 26 P) 228 11634 = block11634n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 11634 block11634n114 block11748n114 block11634n114eq block11748n114eq
def block11406n456 := block11406n228 + (block11634n228 <<< 3236688)
theorem block11406n456eq : catRows 14196 (row 21 26 26 P) 456 11406 = block11406n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 11406 block11406n228 block11634n228 block11406n228eq block11634n228eq
def block10950n912 := block10950n456 + (block11406n456 <<< 6473376)
theorem block10950n912eq : catRows 14196 (row 21 26 26 P) 912 10950 = block10950n912 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 456 10950 block10950n456 block11406n456 block10950n456eq block11406n456eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11862n114 := eval% (catRows 14196 (row 21 26 26 P) 114 11862)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11862n114eq : catRows 14196 (row 21 26 26 P) 114 11862 = block11862n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11976n114 := eval% (catRows 14196 (row 21 26 26 P) 114 11976)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11976n114eq : catRows 14196 (row 21 26 26 P) 114 11976 = block11976n114 := by decide +kernel
def block11862n228 := block11862n114 + (block11976n114 <<< 1618344)
theorem block11862n228eq : catRows 14196 (row 21 26 26 P) 228 11862 = block11862n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 11862 block11862n114 block11976n114 block11862n114eq block11976n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12090n114 := eval% (catRows 14196 (row 21 26 26 P) 114 12090)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12090n114eq : catRows 14196 (row 21 26 26 P) 114 12090 = block12090n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12204n114 := eval% (catRows 14196 (row 21 26 26 P) 114 12204)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12204n114eq : catRows 14196 (row 21 26 26 P) 114 12204 = block12204n114 := by decide +kernel
def block12090n228 := block12090n114 + (block12204n114 <<< 1618344)
theorem block12090n228eq : catRows 14196 (row 21 26 26 P) 228 12090 = block12090n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 12090 block12090n114 block12204n114 block12090n114eq block12204n114eq
def block11862n456 := block11862n228 + (block12090n228 <<< 3236688)
theorem block11862n456eq : catRows 14196 (row 21 26 26 P) 456 11862 = block11862n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 11862 block11862n228 block12090n228 block11862n228eq block12090n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12318n114 := eval% (catRows 14196 (row 21 26 26 P) 114 12318)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12318n114eq : catRows 14196 (row 21 26 26 P) 114 12318 = block12318n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12432n114 := eval% (catRows 14196 (row 21 26 26 P) 114 12432)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12432n114eq : catRows 14196 (row 21 26 26 P) 114 12432 = block12432n114 := by decide +kernel
def block12318n228 := block12318n114 + (block12432n114 <<< 1618344)
theorem block12318n228eq : catRows 14196 (row 21 26 26 P) 228 12318 = block12318n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 12318 block12318n114 block12432n114 block12318n114eq block12432n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12546n114 := eval% (catRows 14196 (row 21 26 26 P) 114 12546)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12546n114eq : catRows 14196 (row 21 26 26 P) 114 12546 = block12546n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12660n115 := eval% (catRows 14196 (row 21 26 26 P) 115 12660)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12660n115eq : catRows 14196 (row 21 26 26 P) 115 12660 = block12660n115 := by decide +kernel
def block12546n229 := block12546n114 + (block12660n115 <<< 1618344)
theorem block12546n229eq : catRows 14196 (row 21 26 26 P) 229 12546 = block12546n229 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 115 12546 block12546n114 block12660n115 block12546n114eq block12660n115eq
def block12318n457 := block12318n228 + (block12546n229 <<< 3236688)
theorem block12318n457eq : catRows 14196 (row 21 26 26 P) 457 12318 = block12318n457 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 229 12318 block12318n228 block12546n229 block12318n228eq block12546n229eq
def block11862n913 := block11862n456 + (block12318n457 <<< 6473376)
theorem block11862n913eq : catRows 14196 (row 21 26 26 P) 913 11862 = block11862n913 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 457 11862 block11862n456 block12318n457 block11862n456eq block12318n457eq
def block10950n1825 := block10950n912 + (block11862n913 <<< 12946752)
theorem block10950n1825eq : catRows 14196 (row 21 26 26 P) 1825 10950 = block10950n1825 :=
  PivotSteps.join 14196 (row 21 26 26 P) 912 913 10950 block10950n912 block11862n913 block10950n912eq block11862n913eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12775n114 := eval% (catRows 14196 (row 21 26 26 P) 114 12775)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12775n114eq : catRows 14196 (row 21 26 26 P) 114 12775 = block12775n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12889n114 := eval% (catRows 14196 (row 21 26 26 P) 114 12889)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12889n114eq : catRows 14196 (row 21 26 26 P) 114 12889 = block12889n114 := by decide +kernel
def block12775n228 := block12775n114 + (block12889n114 <<< 1618344)
theorem block12775n228eq : catRows 14196 (row 21 26 26 P) 228 12775 = block12775n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 12775 block12775n114 block12889n114 block12775n114eq block12889n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13003n114 := eval% (catRows 14196 (row 21 26 26 P) 114 13003)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13003n114eq : catRows 14196 (row 21 26 26 P) 114 13003 = block13003n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13117n114 := eval% (catRows 14196 (row 21 26 26 P) 114 13117)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13117n114eq : catRows 14196 (row 21 26 26 P) 114 13117 = block13117n114 := by decide +kernel
def block13003n228 := block13003n114 + (block13117n114 <<< 1618344)
theorem block13003n228eq : catRows 14196 (row 21 26 26 P) 228 13003 = block13003n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 13003 block13003n114 block13117n114 block13003n114eq block13117n114eq
def block12775n456 := block12775n228 + (block13003n228 <<< 3236688)
theorem block12775n456eq : catRows 14196 (row 21 26 26 P) 456 12775 = block12775n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 12775 block12775n228 block13003n228 block12775n228eq block13003n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13231n114 := eval% (catRows 14196 (row 21 26 26 P) 114 13231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13231n114eq : catRows 14196 (row 21 26 26 P) 114 13231 = block13231n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13345n114 := eval% (catRows 14196 (row 21 26 26 P) 114 13345)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13345n114eq : catRows 14196 (row 21 26 26 P) 114 13345 = block13345n114 := by decide +kernel
def block13231n228 := block13231n114 + (block13345n114 <<< 1618344)
theorem block13231n228eq : catRows 14196 (row 21 26 26 P) 228 13231 = block13231n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 13231 block13231n114 block13345n114 block13231n114eq block13345n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13459n114 := eval% (catRows 14196 (row 21 26 26 P) 114 13459)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13459n114eq : catRows 14196 (row 21 26 26 P) 114 13459 = block13459n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13573n114 := eval% (catRows 14196 (row 21 26 26 P) 114 13573)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13573n114eq : catRows 14196 (row 21 26 26 P) 114 13573 = block13573n114 := by decide +kernel
def block13459n228 := block13459n114 + (block13573n114 <<< 1618344)
theorem block13459n228eq : catRows 14196 (row 21 26 26 P) 228 13459 = block13459n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 13459 block13459n114 block13573n114 block13459n114eq block13573n114eq
def block13231n456 := block13231n228 + (block13459n228 <<< 3236688)
theorem block13231n456eq : catRows 14196 (row 21 26 26 P) 456 13231 = block13231n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 13231 block13231n228 block13459n228 block13231n228eq block13459n228eq
def block12775n912 := block12775n456 + (block13231n456 <<< 6473376)
theorem block12775n912eq : catRows 14196 (row 21 26 26 P) 912 12775 = block12775n912 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 456 12775 block12775n456 block13231n456 block12775n456eq block13231n456eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13687n114 := eval% (catRows 14196 (row 21 26 26 P) 114 13687)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13687n114eq : catRows 14196 (row 21 26 26 P) 114 13687 = block13687n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13801n114 := eval% (catRows 14196 (row 21 26 26 P) 114 13801)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13801n114eq : catRows 14196 (row 21 26 26 P) 114 13801 = block13801n114 := by decide +kernel
def block13687n228 := block13687n114 + (block13801n114 <<< 1618344)
theorem block13687n228eq : catRows 14196 (row 21 26 26 P) 228 13687 = block13687n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 13687 block13687n114 block13801n114 block13687n114eq block13801n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13915n114 := eval% (catRows 14196 (row 21 26 26 P) 114 13915)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13915n114eq : catRows 14196 (row 21 26 26 P) 114 13915 = block13915n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14029n114 := eval% (catRows 14196 (row 21 26 26 P) 114 14029)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14029n114eq : catRows 14196 (row 21 26 26 P) 114 14029 = block14029n114 := by decide +kernel
def block13915n228 := block13915n114 + (block14029n114 <<< 1618344)
theorem block13915n228eq : catRows 14196 (row 21 26 26 P) 228 13915 = block13915n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 13915 block13915n114 block14029n114 block13915n114eq block14029n114eq
def block13687n456 := block13687n228 + (block13915n228 <<< 3236688)
theorem block13687n456eq : catRows 14196 (row 21 26 26 P) 456 13687 = block13687n456 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 228 13687 block13687n228 block13915n228 block13687n228eq block13915n228eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14143n114 := eval% (catRows 14196 (row 21 26 26 P) 114 14143)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14143n114eq : catRows 14196 (row 21 26 26 P) 114 14143 = block14143n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14257n114 := eval% (catRows 14196 (row 21 26 26 P) 114 14257)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14257n114eq : catRows 14196 (row 21 26 26 P) 114 14257 = block14257n114 := by decide +kernel
def block14143n228 := block14143n114 + (block14257n114 <<< 1618344)
theorem block14143n228eq : catRows 14196 (row 21 26 26 P) 228 14143 = block14143n228 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 114 14143 block14143n114 block14257n114 block14143n114eq block14257n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14371n114 := eval% (catRows 14196 (row 21 26 26 P) 114 14371)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14371n114eq : catRows 14196 (row 21 26 26 P) 114 14371 = block14371n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14485n115 := eval% (catRows 14196 (row 21 26 26 P) 115 14485)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14485n115eq : catRows 14196 (row 21 26 26 P) 115 14485 = block14485n115 := by decide +kernel
def block14371n229 := block14371n114 + (block14485n115 <<< 1618344)
theorem block14371n229eq : catRows 14196 (row 21 26 26 P) 229 14371 = block14371n229 :=
  PivotSteps.join 14196 (row 21 26 26 P) 114 115 14371 block14371n114 block14485n115 block14371n114eq block14485n115eq
def block14143n457 := block14143n228 + (block14371n229 <<< 3236688)
theorem block14143n457eq : catRows 14196 (row 21 26 26 P) 457 14143 = block14143n457 :=
  PivotSteps.join 14196 (row 21 26 26 P) 228 229 14143 block14143n228 block14371n229 block14143n228eq block14371n229eq
def block13687n913 := block13687n456 + (block14143n457 <<< 6473376)
theorem block13687n913eq : catRows 14196 (row 21 26 26 P) 913 13687 = block13687n913 :=
  PivotSteps.join 14196 (row 21 26 26 P) 456 457 13687 block13687n456 block14143n457 block13687n456eq block14143n457eq
def block12775n1825 := block12775n912 + (block13687n913 <<< 12946752)
theorem block12775n1825eq : catRows 14196 (row 21 26 26 P) 1825 12775 = block12775n1825 :=
  PivotSteps.join 14196 (row 21 26 26 P) 912 913 12775 block12775n912 block13687n913 block12775n912eq block13687n913eq
def block10950n3650 := block10950n1825 + (block12775n1825 <<< 25907700)
theorem block10950n3650eq : catRows 14196 (row 21 26 26 P) 3650 10950 = block10950n3650 :=
  PivotSteps.join 14196 (row 21 26 26 P) 1825 1825 10950 block10950n1825 block12775n1825 block10950n1825eq block12775n1825eq
def block7300n7300 := block7300n3650 + (block10950n3650 <<< 51815400)
theorem block7300n7300eq : catRows 14196 (row 21 26 26 P) 7300 7300 = block7300n7300 :=
  PivotSteps.join 14196 (row 21 26 26 P) 3650 3650 7300 block7300n3650 block10950n3650 block7300n3650eq block10950n3650eq
def block0n14600 := block0n7300 + (block7300n7300 <<< 103630800)
theorem block0n14600eq : catRows 14196 (row 21 26 26 P) 14600 0 = block0n14600 :=
  PivotSteps.join 14196 (row 21 26 26 P) 7300 7300 0 block0n7300 block7300n7300 block0n7300eq block7300n7300eq
def initialWord := block0n14600
theorem initialEq : catRows 14196 (row 21 26 26 P) 14600 0 = initialWord := block0n14600eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 14196 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 14196 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 14196 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 14196 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 14196 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 14196 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 14196 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 14196 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 14196 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 14196 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 14196 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 14196 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 14196 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 14196 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 14196 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 14196 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 14196 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 14196 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 14196 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 14196 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 14196 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 14196 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 14196 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 14196 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 14196 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 14196 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 14196 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 14196 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 14196 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 14196 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 14196 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 14196 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 14196 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 14196 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 14196 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 14196 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 14196 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 14196 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 14196 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 14196 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 14196 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 14196 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 14196 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 14196 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 14196 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 14196 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 14196 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 14196 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 14196 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 14196 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 14196 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 14196 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 14196 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 14196 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 14196 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 14196 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 14196 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 14196 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 14196 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 14196 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 14196 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 14196 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 14196 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 14196 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 14196 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 14196 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 14196 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 14196 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 14196 mask 10 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 14196 mask 10 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 14196 mask 10 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 14196 mask 10 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 14196 mask 10 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 14196 mask 10 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 14196 mask 10 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 14196 mask 10 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 14196 mask 10 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 14196 mask 10 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 14196 mask 10 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 14196 mask 10 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 14196 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 14196 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 14196 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 14196 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 14196 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 14196 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 14196 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 14196 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 14196 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 14196 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 14196 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 14196 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 14196 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 14196 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 14196 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 14196 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 14196 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 14196 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 14196 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 14196 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 14196 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 14196 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 14196 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 14196 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 14196 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 14196 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 14196 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 14196 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 14196 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 14196 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 14196 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 14196 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 14196 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 14196 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 14196 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 14196 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 14196 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 14196 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 14196 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 14196 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 14196 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 14196 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 14196 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 14196 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 14196 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 14196 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 14196 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 14196 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 14196 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 14196 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 14196 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 14196 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 14196 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 14196 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 14196 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 14196 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 14196 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 14196 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 14196 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 14196 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 14196 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 14196 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 14196 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 14196 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 14196 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 14196 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 14196 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 14196 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 14196 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 14196 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 14196 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 14196 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 14196 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 14196 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 14196 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 14196 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 14196 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 14196 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 14196 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 14196 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 14196 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 14196 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 14196 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 14196 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 14196 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 14196 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 14196 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 14196 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 14196 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 14196 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 14196 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 14196 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 14196 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 14196 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 14196 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 14196 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 14196 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 14196 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 14196 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 14196 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 14196 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 14196 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 14196 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 14196 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 14196 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 14196 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 14196 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 14196 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 14196 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 14196 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 14196 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 14196 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 14196 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 14196 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 14196 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 14196 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 14196 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 14196 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 14196 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 14196 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 14196 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 14196 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 14196 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 14196 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 14196 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 14196 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 14196 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 14196 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 14196 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 14196 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 14196 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 14196 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 14196 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 14196 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 14196 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 14196 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 14196 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 14196 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 14196 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 14196 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 14196 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 14196 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 14196 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 14196 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 14196 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 14196 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 14196 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 14196 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 14196 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 14196 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 14196 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 14196 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 14196 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 14196 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 14196 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 14196 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 14196 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 14196 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 14196 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 14196 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 14196 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 14196 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 14196 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 14196 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 14196 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 14196 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 14196 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 14196 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 14196 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 14196 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 14196 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 14196 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 14196 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 14196 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 14196 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 14196 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 14196 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 14196 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 14196 mask 11 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 14196 mask 11 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 14196 mask 11 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 14196 mask 11 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 14196 mask 11 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 14196 mask 11 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 14196 mask 11 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 14196 mask 11 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 14196 mask 11 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 14196 mask 11 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 14196 mask 11 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 14196 mask 11 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 14196 mask 11 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 14196 mask 11 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 14196 mask 11 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 14196 mask 11 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 14196 mask 11 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 14196 mask 11 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 14196 mask 11 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 14196 mask 11 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 14196 mask 11 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 14196 mask 11 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 14196 mask 11 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 14196 mask 11 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 14196 mask 11 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 14196 mask 11 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 14196 mask 11 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 14196 mask 11 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 14196 mask 11 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 14196 mask 11 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 14196 mask 11 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 14196 mask 11 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 14196 mask 11 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 14196 mask 11 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 14196 mask 11 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 14196 mask 11 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 14196 mask 11 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 14196 mask 11 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 14196 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 14196 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 14196 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 14196 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 14196 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 14196 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 14196 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 14196 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 14196 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 14196 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 14196 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 14196 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 14196 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 14196 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 14196 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 14196 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 14196 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 14196 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 14196 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 14196 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 14196 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 14196 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 14196 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 14196 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 14196 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 14196 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 14196 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 14196 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 14196 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 14196 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 14196 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 14196 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 14196 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 14196 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 14196 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 14196 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 14196 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 14196 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 14196 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 14196 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 14196 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 14196 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 14196 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 14196 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 14196 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 14196 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 14196 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 14196 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 14196 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 14196 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 14196 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 14196 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 14196 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 14196 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 14196 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 14196 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 14196 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 14196 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 14196 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 14196 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 14196 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 14196 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 14196 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 14196 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 14196 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 14196 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 14196 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 14196 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 14196 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 14196 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 14196 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 14196 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 14196 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 14196 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 14196 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 14196 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 14196 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 14196 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 14196 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 14196 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 14196 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 14196 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 14196 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 14196 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 14196 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 14196 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 14196 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 14196 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 14196 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 14196 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 14196 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 14196 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 14196 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 14196 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 14196 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 14196 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 14196 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 14196 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 14196 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 14196 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 14196 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 14196 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 14196 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 14196 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 14196 mask 12 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 14196 mask 12 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 14196 mask 12 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 14196 mask 12 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 14196 mask 12 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 14196 mask 12 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 14196 mask 12 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 14196 mask 12 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 14196 mask 12 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 14196 mask 12 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 14196 mask 12 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 14196 mask 12 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 14196 mask 12 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 14196 mask 12 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 14196 mask 12 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 14196 mask 12 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 14196 mask 12 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 14196 mask 12 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 14196 mask 12 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 14196 mask 12 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 14196 mask 12 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 14196 mask 12 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 14196 mask 12 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 14196 mask 12 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 14196 mask 12 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 14196 mask 12 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 14196 mask 12 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 14196 mask 12 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 14196 mask 12 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 14196 mask 12 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 14196 mask 12 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 14196 mask 12 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 14196 mask 12 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 14196 mask 12 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 14196 mask 12 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 14196 mask 12 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 14196 mask 12 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 14196 mask 12 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 14196 mask 12 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 14196 mask 12 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 14196 mask 12 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 14196 mask 12 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 14196 mask 12 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 14196 mask 12 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 14196 mask 12 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 14196 mask 12 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 14196 mask 12 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 14196 mask 12 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 14196 mask 12 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 14196 mask 12 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 14196 mask 12 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 14196 mask 12 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 14196 mask 12 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 14196 mask 12 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 14196 mask 12 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 14196 mask 12 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 14196 mask 12 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 14196 mask 12 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 14196 mask 12 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 14196 mask 12 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 14196 mask 12 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 14196 mask 12 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 14196 mask 13 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 14196 mask 13 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 14196 mask 13 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 14196 mask 13 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 14196 mask 13 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 14196 mask 13 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 14196 mask 13 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 14196 mask 13 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 14196 mask 13 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 14196 mask 13 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 14196 mask 13 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 14196 mask 13 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 14196 mask 13 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 14196 mask 13 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 14196 mask 13 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 14196 mask 13 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 14196 mask 13 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 14196 mask 13 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 14196 mask 13 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 14196 mask 13 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 14196 mask 13 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 14196 mask 13 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 14196 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 14196 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 14196 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 14196 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 14196 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 14196 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 14196 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 14196 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 14196 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 14196 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 14196 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 14196 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 14196 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 14196 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 14196 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 14196 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 14196 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 14196 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 14196 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 14196 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 14196 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 14196 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 14196 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 14196 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 14196 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 14196 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 14196 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 14196 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 14196 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 14196 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 14196 mask 13 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 14196 mask 13 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 14196 mask 13 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 14196 mask 13 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 14196 mask 13 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 14196 mask 13 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 14196 mask 13 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 14196 mask 13 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 14196 mask 13 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 14196 mask 13 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 14196 mask 13 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 14196 mask 13 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 14196 mask 13 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 14196 mask 13 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 14196 mask 13 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 14196 mask 13 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 14196 mask 13 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 14196 mask 13 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 14196 mask 13 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 14196 mask 13 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 14196 mask 13 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 14196 mask 13 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 14196 mask 13 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 14196 mask 13 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 14196 mask 13 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 14196 mask 13 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 14196 mask 13 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 14196 mask 13 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 14196 mask 13 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 14196 mask 13 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 14196 mask 13 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 14196 mask 13 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 14196 mask 13 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 14196 mask 13 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 14196 mask 13 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 14196 mask 13 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 14196 mask 13 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 14196 mask 13 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 14196 mask 13 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 14196 mask 13 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 14196 mask 13 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 14196 mask 13 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 14196 mask 13 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 14196 mask 13 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 14196 mask 13 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 14196 mask 13 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 14196 mask 13 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 14196 mask 13 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 14196 mask 13 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 14196 mask 13 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 14196 mask 13 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 14196 mask 13 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 14196 mask 13 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 14196 mask 13 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 14196 mask 13 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 14196 mask 13 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 14196 mask 13 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 14196 mask 13 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 14196 mask 13 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 14196 mask 13 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 14196 mask 13 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 14196 mask 13 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 14196 mask 13 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 14196 mask 13 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 14196 mask 13 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 14196 mask 13 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 14196 mask 13 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 14196 mask 13 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 14196 mask 13 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 14196 mask 13 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 14196 mask 13 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 14196 mask 13 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 14196 mask 13 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 14196 mask 13 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 14196 mask 13 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 14196 mask 13 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 14196 mask 13 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 14196 mask 13 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 14196 mask 13 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 14196 mask 13 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 14196 mask 14 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 14196 mask 14 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 14196 mask 14 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 14196 mask 14 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 14196 mask 14 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 14196 mask 14 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 14196 mask 14 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 14196 mask 14 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 14196 mask 14 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 14196 mask 14 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 14196 mask 14 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 14196 mask 14 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 14196 mask 14 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 14196 mask 14 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 14196 mask 14 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 14196 mask 14 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 14196 mask 14 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 14196 mask 14 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 14196 mask 14 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 14196 mask 14 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 14196 mask 14 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 14196 mask 14 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 14196 mask 14 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 14196 mask 14 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 14196 mask 14 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 14196 mask 14 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 14196 mask 14 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 14196 mask 14 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 14196 mask 14 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 14196 mask 14 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 14196 mask 14 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 14196 mask 14 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 14196 mask 14 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 14196 mask 14 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 14196 mask 14 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 14196 mask 14 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 14196 mask 14 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 14196 mask 14 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 14196 mask 14 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 14196 mask 14 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 14196 mask 14 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 14196 mask 14 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 14196 mask 14 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 14196 mask 14 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 14196 mask 14 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 14196 mask 14 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 14196 mask 14 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 14196 mask 14 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 14196 mask 14 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 14196 mask 14 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 14196 mask 14 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 14196 mask 14 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 14196 mask 14 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 14196 mask 14 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 14196 mask 14 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 14196 mask 14 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 14196 mask 14 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 14196 mask 14 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 14196 mask 14 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 14196 mask 14 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 14196 mask 14 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 14196 mask 14 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 14196 mask 14 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 14196 mask 14 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 14196 mask 14 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 14196 mask 14 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 14196 mask 14 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 14196 mask 14 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 14196 mask 14 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 14196 mask 14 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 14196 mask 14 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 14196 mask 14 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 14196 mask 14 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 14196 mask 14 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 14196 mask 14 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 14196 mask 14 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 14196 mask 14 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 14196 mask 14 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 14196 mask 14 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 14196 mask 14 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 14196 mask 14 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 14196 mask 14 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 14196 mask 14 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 14196 mask 14 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 14196 mask 14 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 14196 mask 14 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 14196 mask 14 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 14196 mask 14 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 14196 mask 14 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 14196 mask 14 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 14196 mask 14 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 14196 mask 14 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 14196 mask 14 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 14196 mask 14 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 14196 mask 14 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 14196 mask 14 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 14196 mask 14 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 14196 mask 14 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 14196 mask 14 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 14196 mask 14 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 14196 mask 14 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 14196 mask 14 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 14196 mask 14 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 14196 mask 14 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 14196 mask 14 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 14196 mask 14 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 14196 mask 14 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 14196 mask 14 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 14196 mask 15 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 14196 mask 15 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 14196 mask 15 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 14196 mask 15 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 14196 mask 15 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 14196 mask 15 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 14196 mask 15 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 14196 mask 15 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 14196 mask 15 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 14196 mask 15 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 14196 mask 15 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 14196 mask 15 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 14196 mask 15 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 14196 mask 15 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 14196 mask 15 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 14196 mask 15 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 14196 mask 15 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 14196 mask 15 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 14196 mask 15 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 14196 mask 15 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 14196 mask 15 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 14196 mask 15 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 14196 mask 15 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 14196 mask 15 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 14196 mask 15 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 14196 mask 15 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 14196 mask 15 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 14196 mask 15 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 14196 mask 15 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 14196 mask 15 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 14196 mask 15 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 14196 mask 15 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 14196 mask 15 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 14196 mask 15 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 14196 mask 15 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 14196 mask 15 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 14196 mask 15 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 14196 mask 15 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 14196 mask 15 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 14196 mask 15 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 14196 mask 15 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 14196 mask 15 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 14196 mask 15 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 14196 mask 15 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 14196 mask 15 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 14196 mask 15 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 14196 mask 15 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 14196 mask 15 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 14196 mask 15 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 14196 mask 15 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 14196 mask 15 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 14196 mask 15 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 14196 mask 15 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 14196 mask 15 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 14196 mask 15 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 14196 mask 15 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 14196 mask 15 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 14196 mask 15 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 14196 mask 15 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 14196 mask 15 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 14196 mask 15 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 14196 mask 15 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 14196 mask 15 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 14196 mask 15 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 14196 mask 15 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 14196 mask 15 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 14196 mask 15 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 14196 mask 15 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 14196 mask 15 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 14196 mask 15 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 14196 mask 15 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 14196 mask 15 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 14196 mask 15 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 14196 mask 15 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 14196 mask 15 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 14196 mask 15 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 14196 mask 15 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 14196 mask 15 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 14196 mask 15 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 14196 mask 15 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 14196 mask 15 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 14196 mask 15 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 14196 mask 15 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 14196 mask 15 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 14196 mask 15 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 14196 mask 15 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 14196 mask 16 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 14196 mask 16 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 14196 mask 16 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 14196 mask 16 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 14196 mask 16 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 14196 mask 16 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 14196 mask 16 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 14196 mask 16 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 14196 mask 16 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 14196 mask 16 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 14196 mask 16 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 14196 mask 16 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 14196 mask 16 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 14196 mask 16 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 14196 mask 16 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 14196 mask 16 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 14196 mask 16 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 14196 mask 16 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 14196 mask 16 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 14196 mask 16 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 14196 mask 16 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 14196 mask 16 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 14196 mask 16 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 14196 mask 16 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 14196 mask 16 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 14196 mask 16 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 14196 mask 16 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 14196 mask 16 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 14196 mask 16 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 14196 mask 16 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 14196 mask 16 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 14196 mask 16 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 14196 mask 16 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 14196 mask 16 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 14196 mask 16 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 14196 mask 16 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 14196 mask 16 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 14196 mask 16 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 14196 mask 16 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 14196 mask 16 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 14196 mask 16 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 14196 mask 16 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 14196 mask 16 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 14196 mask 16 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 14196 mask 16 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 14196 mask 16 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 14196 mask 16 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 14196 mask 16 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 14196 mask 16 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 14196 mask 16 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 14196 mask 16 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 14196 mask 16 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 14196 mask 16 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 14196 mask 16 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 14196 mask 16 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 14196 mask 16 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 14196 mask 16 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 14196 mask 16 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 14196 mask 16 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 14196 mask 16 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 14196 mask 16 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 14196 mask 16 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 14196 mask 16 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 14196 mask 16 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 14196 mask 16 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 14196 mask 16 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 14196 mask 16 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 14196 mask 16 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 14196 mask 16 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 14196 mask 16 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 14196 mask 16 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 14196 mask 16 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 14196 mask 17 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 14196 mask 17 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 14196 mask 17 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 14196 mask 17 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 14196 mask 17 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 14196 mask 17 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 14196 mask 17 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 14196 mask 17 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 14196 mask 17 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 14196 mask 17 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 14196 mask 17 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 14196 mask 17 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 14196 mask 17 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 14196 mask 17 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 14196 mask 17 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 14196 mask 17 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 14196 mask 17 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 14196 mask 17 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 14196 mask 17 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 14196 mask 17 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 14196 mask 17 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 14196 mask 17 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 14196 mask 17 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 14196 mask 17 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 14196 mask 17 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 14196 mask 17 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 14196 mask 17 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 14196 mask 17 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 14196 mask 17 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 14196 mask 17 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 14196 mask 17 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 14196 mask 17 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 14196 mask 17 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 14196 mask 17 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 14196 mask 17 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 14196 mask 17 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 14196 mask 17 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 14196 mask 17 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 14196 mask 17 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 14196 mask 17 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 14196 mask 17 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 14196 mask 17 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 14196 mask 17 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 14196 mask 17 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 14196 mask 17 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 14196 mask 17 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 14196 mask 17 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 14196 mask 17 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 14196 mask 17 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 14196 mask 17 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 14196 mask 17 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 14196 mask 17 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 14196 mask 17 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 14196 mask 17 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 14196 mask 17 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 14196 mask 17 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 14196 mask 17 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 14196 mask 17 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 14196 mask 17 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 14196 mask 17 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 14196 mask 18 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 14196 mask 18 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 14196 mask 18 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 14196 mask 18 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 14196 mask 18 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 14196 mask 18 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 14196 mask 18 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 14196 mask 18 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 14196 mask 18 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 14196 mask 18 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 14196 mask 18 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 14196 mask 18 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 14196 mask 18 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 14196 mask 18 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 14196 mask 18 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 14196 mask 18 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 14196 mask 18 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 14196 mask 18 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 14196 mask 18 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 14196 mask 18 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 14196 mask 18 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 14196 mask 18 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 14196 mask 18 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 14196 mask 18 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 14196 mask 18 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 14196 mask 18 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 14196 mask 18 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 14196 mask 18 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 14196 mask 18 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 14196 mask 18 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 14196 mask 18 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 14196 mask 18 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 14196 mask 18 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 14196 mask 18 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 14196 mask 18 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 14196 mask 18 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 14196 mask 18 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 14196 mask 18 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 14196 mask 18 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 14196 mask 18 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 14196 mask 18 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 14196 mask 18 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 14196 mask 18 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 14196 mask 18 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 14196 mask 18 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 14196 mask 18 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 14196 mask 18 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 14196 mask 18 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 14196 mask 18 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 14196 mask 18 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 14196 mask 19 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 14196 mask 19 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 14196 mask 19 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 14196 mask 19 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 14196 mask 19 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 14196 mask 19 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 14196 mask 19 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 14196 mask 19 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 14196 mask 19 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 14196 mask 19 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 14196 mask 19 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 14196 mask 19 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 14196 mask 19 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 14196 mask 19 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 14196 mask 19 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 14196 mask 19 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 14196 mask 19 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 14196 mask 19 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 14196 mask 19 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 14196 mask 19 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 14196 mask 19 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 14196 mask 19 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 14196 mask 19 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 14196 mask 19 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 14196 mask 19 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 14196 mask 19 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 14196 mask 19 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 14196 mask 19 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 14196 mask 19 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 14196 mask 19 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 14196 mask 19 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 14196 mask 19 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 14196 mask 19 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 14196 mask 19 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 14196 mask 19 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 14196 mask 19 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 14196 mask 19 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 14196 mask 19 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 14196 mask 19 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 14196 mask 19 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 14196 mask 19 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 14196 mask 19 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 14196 mask 19 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 14196 mask 19 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 14196 mask 20 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 14196 mask 20 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 14196 mask 20 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 14196 mask 20 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 14196 mask 20 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 14196 mask 20 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 14196 mask 20 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 14196 mask 20 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 14196 mask 20 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 14196 mask 20 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 14196 mask 20 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 14196 mask 20 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 14196 mask 20 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 14196 mask 20 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 14196 mask 20 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 14196 mask 20 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 14196 mask 20 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 14196 mask 20 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 14196 mask 20 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 14196 mask 20 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 14196 mask 20 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 14196 mask 20 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 14196 mask 20 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 14196 mask 20 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 14196 mask 20 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 14196 mask 20 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 14196 mask 20 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 14196 mask 20 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 14196 mask 20 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 14196 mask 20 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 14196 mask 20 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 14196 mask 20 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 14196 mask 20 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 14196 mask 20 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 14196 mask 20 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 14196 mask 20 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 14196 mask 20 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 14196 mask 20 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 14196 mask 21 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 14196 mask 21 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 14196 mask 21 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 14196 mask 21 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 14196 mask 21 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 14196 mask 21 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 14196 mask 21 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 14196 mask 21 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 14196 mask 21 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 14196 mask 21 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 14196 mask 21 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 14196 mask 21 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 14196 mask 21 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 14196 mask 21 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 14196 mask 21 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 14196 mask 21 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 14196 mask 21 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 14196 mask 21 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 14196 mask 21 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 14196 mask 21 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 14196 mask 21 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 14196 mask 21 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 14196 mask 21 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 14196 mask 21 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 14196 mask 21 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 14196 mask 21 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 14196 mask 21 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 14196 mask 21 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 14196 mask 21 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 14196 mask 21 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 14196 mask 21 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 14196 mask 21 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 14196 mask 22 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 14196 mask 22 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 14196 mask 22 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 14196 mask 22 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 14196 mask 22 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 14196 mask 22 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 14196 mask 22 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 14196 mask 22 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 14196 mask 22 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 14196 mask 22 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 14196 mask 22 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 14196 mask 22 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 14196 mask 22 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 14196 mask 22 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 14196 mask 22 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 14196 mask 22 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 14196 mask 22 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 14196 mask 22 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 14196 mask 22 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 14196 mask 22 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 14196 mask 22 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 14196 mask 22 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 14196 mask 22 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 14196 mask 22 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 14196 mask 22 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 14196 mask 22 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 14196 mask 22 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 14196 mask 22 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 14196 mask 23 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 14196 mask 23 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 14196 mask 23 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 14196 mask 23 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 14196 mask 23 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 14196 mask 23 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 14196 mask 23 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 14196 mask 23 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 14196 mask 23 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 14196 mask 23 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 14196 mask 23 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 14196 mask 23 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 14196 mask 23 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 14196 mask 23 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 14196 mask 23 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 14196 mask 23 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 14196 mask 23 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 14196 mask 23 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 14196 mask 23 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 14196 mask 23 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 14196 mask 23 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 14196 mask 23 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 14196 mask 23 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 14196 mask 23 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 14196 mask 24 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 14196 mask 24 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 14196 mask 24 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 14196 mask 24 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 14196 mask 24 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 14196 mask 24 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 14196 mask 24 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 14196 mask 24 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 14196 mask 24 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 14196 mask 24 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 14196 mask 24 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 14196 mask 24 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 14196 mask 24 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 14196 mask 24 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 14196 mask 24 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 14196 mask 24 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 14196 mask 24 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 14196 mask 24 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 14196 mask 24 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 14196 mask 24 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 14196 mask 24 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 14196 mask 24 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 14196 mask 25 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 14196 mask 25 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 14196 mask 25 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 14196 mask 25 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 14196 mask 25 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 14196 mask 25 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 14196 mask 25 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 14196 mask 25 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 14196 mask 25 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 14196 mask 25 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 14196 mask 25 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 14196 mask 25 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 14196 mask 25 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 14196 mask 25 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 14196 mask 25 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 14196 mask 25 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 14196 mask 25 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 14196 mask 25 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 14196 mask 25 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 14196 mask 25 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 14196 mask 26 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 14196 mask 26 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 14196 mask 26 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 14196 mask 26 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 14196 mask 26 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 14196 mask 26 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 14196 mask 26 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 14196 mask 26 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 14196 mask 26 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 14196 mask 26 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 14196 mask 26 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 14196 mask 26 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 14196 mask 26 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 14196 mask 26 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 14196 mask 26 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 14196 mask 26 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 14196 mask 27 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 14196 mask 27 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 14196 mask 27 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 14196 mask 27 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 14196 mask 27 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 14196 mask 27 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 14196 mask 27 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 14196 mask 27 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 14196 mask 27 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 14196 mask 27 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 14196 mask 27 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 14196 mask 27 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 14196 mask 27 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 14196 mask 27 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 14196 mask 27 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 14196 mask 27 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 14196 mask 28 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 14196 mask 28 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 14196 mask 28 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 14196 mask 28 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 14196 mask 28 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 14196 mask 28 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z609 : State := eval% ((advance 14196 mask 28 z608).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step608 : advance 14196 mask 28 z608 = some z609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z610 : State := eval% ((advance 14196 mask 28 z609).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step609 : advance 14196 mask 28 z609 = some z610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z611 : State := eval% ((advance 14196 mask 28 z610).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step610 : advance 14196 mask 28 z610 = some z611 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z612 : State := eval% ((advance 14196 mask 28 z611).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step611 : advance 14196 mask 28 z611 = some z612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z613 : State := eval% ((advance 14196 mask 29 z612).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step612 : advance 14196 mask 29 z612 = some z613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z614 : State := eval% ((advance 14196 mask 29 z613).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step613 : advance 14196 mask 29 z613 = some z614 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z615 : State := eval% ((advance 14196 mask 29 z614).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step614 : advance 14196 mask 29 z614 = some z615 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z616 : State := eval% ((advance 14196 mask 29 z615).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step615 : advance 14196 mask 29 z615 = some z616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z617 : State := eval% ((advance 14196 mask 29 z616).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step616 : advance 14196 mask 29 z616 = some z617 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z618 : State := eval% ((advance 14196 mask 29 z617).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step617 : advance 14196 mask 29 z617 = some z618 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z619 : State := eval% ((advance 14196 mask 30 z618).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step618 : advance 14196 mask 30 z618 = some z619 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z620 : State := eval% ((advance 14196 mask 30 z619).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step619 : advance 14196 mask 30 z619 = some z620 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z621 : State := eval% ((advance 14196 mask 30 z620).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step620 : advance 14196 mask 30 z620 = some z621 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z622 : State := eval% ((advance 14196 mask 30 z621).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step621 : advance 14196 mask 30 z621 = some z622 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z623 : State := eval% ((advance 14196 mask 30 z622).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step622 : advance 14196 mask 30 z622 = some z623 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z624 : State := eval% ((advance 14196 mask 30 z623).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step623 : advance 14196 mask 30 z623 = some z624 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z625 : State := eval% ((advance 14196 mask 31 z624).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step624 : advance 14196 mask 31 z624 = some z625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z626 : State := eval% ((advance 14196 mask 31 z625).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step625 : advance 14196 mask 31 z625 = some z626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z627 : State := eval% ((advance 14196 mask 31 z626).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step626 : advance 14196 mask 31 z626 = some z627 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z628 : State := eval% ((advance 14196 mask 31 z627).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step627 : advance 14196 mask 31 z627 = some z628 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z629 : State := eval% ((advance 14196 mask 31 z628).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step628 : advance 14196 mask 31 z628 = some z629 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z630 : State := eval% ((advance 14196 mask 32 z629).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step629 : advance 14196 mask 32 z629 = some z630 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z631 : State := eval% ((advance 14196 mask 32 z630).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step630 : advance 14196 mask 32 z630 = some z631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z632 : State := eval% ((advance 14196 mask 32 z631).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step631 : advance 14196 mask 32 z631 = some z632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z633 : State := eval% ((advance 14196 mask 32 z632).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step632 : advance 14196 mask 32 z632 = some z633 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z634 : State := eval% ((advance 14196 mask 33 z633).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step633 : advance 14196 mask 33 z633 = some z634 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z635 : State := eval% ((advance 14196 mask 33 z634).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step634 : advance 14196 mask 33 z634 = some z635 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z636 : State := eval% ((advance 14196 mask 33 z635).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step635 : advance 14196 mask 33 z635 = some z636 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z637 : State := eval% ((advance 14196 mask 33 z636).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step636 : advance 14196 mask 33 z636 = some z637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z638 : State := eval% ((advance 14196 mask 33 z637).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step637 : advance 14196 mask 33 z637 = some z638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z639 : State := eval% ((advance 14196 mask 34 z638).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step638 : advance 14196 mask 34 z638 = some z639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z640 : State := eval% ((advance 14196 mask 34 z639).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step639 : advance 14196 mask 34 z639 = some z640 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z641 : State := eval% ((advance 14196 mask 34 z640).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step640 : advance 14196 mask 34 z640 = some z641 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z642 : State := eval% ((advance 14196 mask 35 z641).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step641 : advance 14196 mask 35 z641 = some z642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z643 : State := eval% ((advance 14196 mask 35 z642).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step642 : advance 14196 mask 35 z642 = some z643 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z644 : State := eval% ((advance 14196 mask 35 z643).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step643 : advance 14196 mask 35 z643 = some z644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z645 : State := eval% ((advance 14196 mask 35 z644).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step644 : advance 14196 mask 35 z644 = some z645 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z646 : State := eval% ((advance 14196 mask 36 z645).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step645 : advance 14196 mask 36 z645 = some z646 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z647 : State := eval% ((advance 14196 mask 36 z646).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step646 : advance 14196 mask 36 z646 = some z647 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z648 : State := eval% ((advance 14196 mask 36 z647).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step647 : advance 14196 mask 36 z647 = some z648 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z649 : State := eval% ((advance 14196 mask 37 z648).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step648 : advance 14196 mask 37 z648 = some z649 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z650 : State := eval% ((advance 14196 mask 37 z649).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step649 : advance 14196 mask 37 z649 = some z650 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z651 : State := eval% ((advance 14196 mask 37 z650).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step650 : advance 14196 mask 37 z650 = some z651 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z652 : State := eval% ((advance 14196 mask 38 z651).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step651 : advance 14196 mask 38 z651 = some z652 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z653 : State := eval% ((advance 14196 mask 38 z652).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step652 : advance 14196 mask 38 z652 = some z653 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z654 : State := eval% ((advance 14196 mask 38 z653).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step653 : advance 14196 mask 38 z653 = some z654 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z655 : State := eval% ((advance 14196 mask 39 z654).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step654 : advance 14196 mask 39 z654 = some z655 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z656 : State := eval% ((advance 14196 mask 39 z655).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step655 : advance 14196 mask 39 z655 = some z656 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z657 : State := eval% ((advance 14196 mask 39 z656).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step656 : advance 14196 mask 39 z656 = some z657 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z658 : State := eval% ((advance 14196 mask 40 z657).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step657 : advance 14196 mask 40 z657 = some z658 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z659 : State := eval% ((advance 14196 mask 40 z658).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step658 : advance 14196 mask 40 z658 = some z659 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z660 : State := eval% ((advance 14196 mask 41 z659).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step659 : advance 14196 mask 41 z659 = some z660 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z661 : State := eval% ((advance 14196 mask 41 z660).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step660 : advance 14196 mask 41 z660 = some z661 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z662 : State := eval% ((advance 14196 mask 42 z661).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step661 : advance 14196 mask 42 z661 = some z662 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z663 : State := eval% ((advance 14196 mask 42 z662).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step662 : advance 14196 mask 42 z662 = some z663 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z664 : State := eval% ((advance 14196 mask 43 z663).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step663 : advance 14196 mask 43 z663 = some z664 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z665 : State := eval% ((advance 14196 mask 43 z664).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step664 : advance 14196 mask 43 z664 = some z665 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z666 : State := eval% ((advance 14196 mask 44 z665).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step665 : advance 14196 mask 44 z665 = some z666 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z667 : State := eval% ((advance 14196 mask 44 z666).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step666 : advance 14196 mask 44 z666 = some z667 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z668 : State := eval% ((advance 14196 mask 45 z667).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step667 : advance 14196 mask 45 z667 = some z668 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z669 : State := eval% ((advance 14196 mask 45 z668).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step668 : advance 14196 mask 45 z668 = some z669 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z670 : State := eval% ((advance 14196 mask 46 z669).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step669 : advance 14196 mask 46 z669 = some z670 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z671 : State := eval% ((advance 14196 mask 47 z670).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step670 : advance 14196 mask 47 z670 = some z671 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z672 : State := eval% ((advance 14196 mask 47 z671).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step671 : advance 14196 mask 47 z671 = some z672 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z673 : State := eval% ((advance 14196 mask 48 z672).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step672 : advance 14196 mask 48 z672 = some z673 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z674 : State := eval% ((advance 14196 mask 49 z673).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step673 : advance 14196 mask 49 z673 = some z674 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z675 : State := eval% ((advance 14196 mask 50 z674).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step674 : advance 14196 mask 50 z674 = some z675 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z676 : State := eval% ((advance 14196 mask 50 z675).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step675 : advance 14196 mask 50 z675 = some z676 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z677 : State := eval% ((advance 14196 mask 51 z676).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step676 : advance 14196 mask 51 z676 = some z677 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z678 : State := eval% ((advance 14196 mask 52 z677).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step677 : advance 14196 mask 52 z677 = some z678 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z679 : State := eval% ((advance 14196 mask 53 z678).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step678 : advance 14196 mask 53 z678 = some z679 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z680 : State := eval% ((advance 14196 mask 54 z679).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step679 : advance 14196 mask 54 z679 = some z680 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z681 : State := eval% ((advance 14196 mask 55 z680).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step680 : advance 14196 mask 55 z680 = some z681 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z682 : State := eval% ((advance 14196 mask 56 z681).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step681 : advance 14196 mask 56 z681 = some z682 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z683 : State := eval% ((advance 14196 mask 57 z682).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step682 : advance 14196 mask 57 z682 = some z683 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z684 : State := eval% ((advance 14196 mask 59 z683).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step683 : advance 14196 mask 59 z683 = some z684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z685 : State := eval% ((advance 14196 mask 60 z684).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step684 : advance 14196 mask 60 z684 = some z685 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z686 : State := eval% ((advance 14196 mask 61 z685).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step685 : advance 14196 mask 61 z685 = some z686 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z687 : State := eval% ((advance 14196 mask 63 z686).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step686 : advance 14196 mask 63 z686 = some z687 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z688 : State := eval% ((advance 14196 mask 65 z687).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step687 : advance 14196 mask 65 z687 = some z688 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z689 : State := eval% ((advance 14196 mask 66 z688).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step688 : advance 14196 mask 66 z688 = some z689 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z690 : State := eval% ((advance 14196 mask 68 z689).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step689 : advance 14196 mask 68 z689 = some z690 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z691 : State := eval% ((advance 14196 mask 70 z690).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step690 : advance 14196 mask 70 z690 = some z691 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z692 : State := eval% ((advance 14196 mask 73 z691).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step691 : advance 14196 mask 73 z691 = some z692 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z693 : State := eval% ((advance 14196 mask 75 z692).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step692 : advance 14196 mask 75 z692 = some z693 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z694 : State := eval% ((advance 14196 mask 78 z693).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step693 : advance 14196 mask 78 z693 = some z694 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z695 : State := eval% ((advance 14196 mask 81 z694).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step694 : advance 14196 mask 81 z694 = some z695 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z696 : State := eval% ((advance 14196 mask 85 z695).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step695 : advance 14196 mask 85 z695 = some z696 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z697 : State := eval% ((advance 14196 mask 89 z696).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step696 : advance 14196 mask 89 z696 = some z697 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z698 : State := eval% ((advance 14196 mask 94 z697).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step697 : advance 14196 mask 94 z697 = some z698 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z699 : State := eval% ((advance 14196 mask 100 z698).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step698 : advance 14196 mask 100 z698 = some z699 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z700 : State := eval% ((advance 14196 mask 107 z699).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step699 : advance 14196 mask 107 z699 = some z700 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z701 : State := eval% ((advance 14196 mask 115 z700).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step700 : advance 14196 mask 115 z700 = some z701 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z702 : State := eval% ((advance 14196 mask 126 z701).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step701 : advance 14196 mask 126 z701 = some z702 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z703 : State := eval% ((advance 14196 mask 140 z702).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step702 : advance 14196 mask 140 z702 = some z703 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z704 : State := eval% ((advance 14196 mask 160 z703).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step703 : advance 14196 mask 160 z703 = some z704 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z705 : State := eval% ((advance 14196 mask 192 z704).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step704 : advance 14196 mask 192 z704 = some z705 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z706 : State := eval% ((advance 14196 mask 252 z705).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step705 : advance 14196 mask 252 z705 = some z706 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z707 : State := eval% ((advance 14196 mask 365 z706).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step706 : advance 14196 mask 365 z706 = some z707 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 14196 mask 1 z707 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 21 26 26 200 P 14595 ops=true :=
  PivotSteps.verify_of_pass 21 26 26 200 P 14595 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 14196 mask 10 14585 z0 z1 step0 (PivotSteps.append 14196 mask 10 14575 z1 z2 step1 (PivotSteps.append 14196 mask 10 14565 z2 z3 step2 (PivotSteps.append 14196 mask 10 14555 z3 z4 step3 (PivotSteps.append 14196 mask 10 14545 z4 z5 step4 (PivotSteps.append 14196 mask 10 14535 z5 z6 step5 (PivotSteps.append 14196 mask 10 14525 z6 z7 step6 (PivotSteps.append 14196 mask 10 14515 z7 z8 step7 (PivotSteps.append 14196 mask 10 14505 z8 z9 step8 (PivotSteps.append 14196 mask 10 14495 z9 z10 step9 (PivotSteps.append 14196 mask 10 14485 z10 z11 step10 (PivotSteps.append 14196 mask 10 14475 z11 z12 step11 (PivotSteps.append 14196 mask 10 14465 z12 z13 step12 (PivotSteps.append 14196 mask 10 14455 z13 z14 step13 (PivotSteps.append 14196 mask 10 14445 z14 z15 step14 (PivotSteps.append 14196 mask 10 14435 z15 z16 step15 (PivotSteps.append 14196 mask 10 14425 z16 z17 step16 (PivotSteps.append 14196 mask 10 14415 z17 z18 step17 (PivotSteps.append 14196 mask 10 14405 z18 z19 step18 (PivotSteps.append 14196 mask 10 14395 z19 z20 step19 (PivotSteps.append 14196 mask 10 14385 z20 z21 step20 (PivotSteps.append 14196 mask 10 14375 z21 z22 step21 (PivotSteps.append 14196 mask 10 14365 z22 z23 step22 (PivotSteps.append 14196 mask 10 14355 z23 z24 step23 (PivotSteps.append 14196 mask 10 14345 z24 z25 step24 (PivotSteps.append 14196 mask 10 14335 z25 z26 step25 (PivotSteps.append 14196 mask 10 14325 z26 z27 step26 (PivotSteps.append 14196 mask 10 14315 z27 z28 step27 (PivotSteps.append 14196 mask 10 14305 z28 z29 step28 (PivotSteps.append 14196 mask 10 14295 z29 z30 step29 (PivotSteps.append 14196 mask 10 14285 z30 z31 step30 (PivotSteps.append 14196 mask 10 14275 z31 z32 step31 (PivotSteps.append 14196 mask 10 14265 z32 z33 step32 (PivotSteps.append 14196 mask 10 14255 z33 z34 step33 (PivotSteps.append 14196 mask 10 14245 z34 z35 step34 (PivotSteps.append 14196 mask 10 14235 z35 z36 step35 (PivotSteps.append 14196 mask 10 14225 z36 z37 step36 (PivotSteps.append 14196 mask 10 14215 z37 z38 step37 (PivotSteps.append 14196 mask 10 14205 z38 z39 step38 (PivotSteps.append 14196 mask 10 14195 z39 z40 step39 (PivotSteps.append 14196 mask 11 14184 z40 z41 step40 (PivotSteps.append 14196 mask 11 14173 z41 z42 step41 (PivotSteps.append 14196 mask 11 14162 z42 z43 step42 (PivotSteps.append 14196 mask 11 14151 z43 z44 step43 (PivotSteps.append 14196 mask 11 14140 z44 z45 step44 (PivotSteps.append 14196 mask 11 14129 z45 z46 step45 (PivotSteps.append 14196 mask 11 14118 z46 z47 step46 (PivotSteps.append 14196 mask 11 14107 z47 z48 step47 (PivotSteps.append 14196 mask 11 14096 z48 z49 step48 (PivotSteps.append 14196 mask 11 14085 z49 z50 step49 (PivotSteps.append 14196 mask 11 14074 z50 z51 step50 (PivotSteps.append 14196 mask 11 14063 z51 z52 step51 (PivotSteps.append 14196 mask 11 14052 z52 z53 step52 (PivotSteps.append 14196 mask 11 14041 z53 z54 step53 (PivotSteps.append 14196 mask 11 14030 z54 z55 step54 (PivotSteps.append 14196 mask 11 14019 z55 z56 step55 (PivotSteps.append 14196 mask 11 14008 z56 z57 step56 (PivotSteps.append 14196 mask 11 13997 z57 z58 step57 (PivotSteps.append 14196 mask 11 13986 z58 z59 step58 (PivotSteps.append 14196 mask 11 13975 z59 z60 step59 (PivotSteps.append 14196 mask 11 13964 z60 z61 step60 (PivotSteps.append 14196 mask 11 13953 z61 z62 step61 (PivotSteps.append 14196 mask 11 13942 z62 z63 step62 (PivotSteps.append 14196 mask 11 13931 z63 z64 step63 (PivotSteps.append 14196 mask 11 13920 z64 z65 step64 (PivotSteps.append 14196 mask 11 13909 z65 z66 step65 (PivotSteps.append 14196 mask 11 13898 z66 z67 step66 (PivotSteps.append 14196 mask 11 13887 z67 z68 step67 (PivotSteps.append 14196 mask 11 13876 z68 z69 step68 (PivotSteps.append 14196 mask 11 13865 z69 z70 step69 (PivotSteps.append 14196 mask 11 13854 z70 z71 step70 (PivotSteps.append 14196 mask 11 13843 z71 z72 step71 (PivotSteps.append 14196 mask 11 13832 z72 z73 step72 (PivotSteps.append 14196 mask 11 13821 z73 z74 step73 (PivotSteps.append 14196 mask 11 13810 z74 z75 step74 (PivotSteps.append 14196 mask 11 13799 z75 z76 step75 (PivotSteps.append 14196 mask 11 13788 z76 z77 step76 (PivotSteps.append 14196 mask 11 13777 z77 z78 step77 (PivotSteps.append 14196 mask 11 13766 z78 z79 step78 (PivotSteps.append 14196 mask 11 13755 z79 z80 step79 (PivotSteps.append 14196 mask 11 13744 z80 z81 step80 (PivotSteps.append 14196 mask 11 13733 z81 z82 step81 (PivotSteps.append 14196 mask 11 13722 z82 z83 step82 (PivotSteps.append 14196 mask 11 13711 z83 z84 step83 (PivotSteps.append 14196 mask 11 13700 z84 z85 step84 (PivotSteps.append 14196 mask 11 13689 z85 z86 step85 (PivotSteps.append 14196 mask 11 13678 z86 z87 step86 (PivotSteps.append 14196 mask 11 13667 z87 z88 step87 (PivotSteps.append 14196 mask 11 13656 z88 z89 step88 (PivotSteps.append 14196 mask 11 13645 z89 z90 step89 (PivotSteps.append 14196 mask 11 13634 z90 z91 step90 (PivotSteps.append 14196 mask 11 13623 z91 z92 step91 (PivotSteps.append 14196 mask 11 13612 z92 z93 step92 (PivotSteps.append 14196 mask 11 13601 z93 z94 step93 (PivotSteps.append 14196 mask 11 13590 z94 z95 step94 (PivotSteps.append 14196 mask 11 13579 z95 z96 step95 (PivotSteps.append 14196 mask 11 13568 z96 z97 step96 (PivotSteps.append 14196 mask 11 13557 z97 z98 step97 (PivotSteps.append 14196 mask 11 13546 z98 z99 step98 (PivotSteps.append 14196 mask 11 13535 z99 z100 step99 (PivotSteps.append 14196 mask 11 13524 z100 z101 step100 (PivotSteps.append 14196 mask 11 13513 z101 z102 step101 (PivotSteps.append 14196 mask 11 13502 z102 z103 step102 (PivotSteps.append 14196 mask 11 13491 z103 z104 step103 (PivotSteps.append 14196 mask 11 13480 z104 z105 step104 (PivotSteps.append 14196 mask 11 13469 z105 z106 step105 (PivotSteps.append 14196 mask 11 13458 z106 z107 step106 (PivotSteps.append 14196 mask 11 13447 z107 z108 step107 (PivotSteps.append 14196 mask 11 13436 z108 z109 step108 (PivotSteps.append 14196 mask 11 13425 z109 z110 step109 (PivotSteps.append 14196 mask 11 13414 z110 z111 step110 (PivotSteps.append 14196 mask 11 13403 z111 z112 step111 (PivotSteps.append 14196 mask 11 13392 z112 z113 step112 (PivotSteps.append 14196 mask 11 13381 z113 z114 step113 (PivotSteps.append 14196 mask 11 13370 z114 z115 step114 (PivotSteps.append 14196 mask 11 13359 z115 z116 step115 (PivotSteps.append 14196 mask 11 13348 z116 z117 step116 (PivotSteps.append 14196 mask 11 13337 z117 z118 step117 (PivotSteps.append 14196 mask 11 13326 z118 z119 step118 (PivotSteps.append 14196 mask 11 13315 z119 z120 step119 (PivotSteps.append 14196 mask 11 13304 z120 z121 step120 (PivotSteps.append 14196 mask 11 13293 z121 z122 step121 (PivotSteps.append 14196 mask 11 13282 z122 z123 step122 (PivotSteps.append 14196 mask 11 13271 z123 z124 step123 (PivotSteps.append 14196 mask 11 13260 z124 z125 step124 (PivotSteps.append 14196 mask 11 13249 z125 z126 step125 (PivotSteps.append 14196 mask 11 13238 z126 z127 step126 (PivotSteps.append 14196 mask 11 13227 z127 z128 step127 (PivotSteps.append 14196 mask 11 13216 z128 z129 step128 (PivotSteps.append 14196 mask 11 13205 z129 z130 step129 (PivotSteps.append 14196 mask 11 13194 z130 z131 step130 (PivotSteps.append 14196 mask 11 13183 z131 z132 step131 (PivotSteps.append 14196 mask 11 13172 z132 z133 step132 (PivotSteps.append 14196 mask 11 13161 z133 z134 step133 (PivotSteps.append 14196 mask 11 13150 z134 z135 step134 (PivotSteps.append 14196 mask 11 13139 z135 z136 step135 (PivotSteps.append 14196 mask 11 13128 z136 z137 step136 (PivotSteps.append 14196 mask 11 13117 z137 z138 step137 (PivotSteps.append 14196 mask 11 13106 z138 z139 step138 (PivotSteps.append 14196 mask 11 13095 z139 z140 step139 (PivotSteps.append 14196 mask 11 13084 z140 z141 step140 (PivotSteps.append 14196 mask 11 13073 z141 z142 step141 (PivotSteps.append 14196 mask 11 13062 z142 z143 step142 (PivotSteps.append 14196 mask 11 13051 z143 z144 step143 (PivotSteps.append 14196 mask 11 13040 z144 z145 step144 (PivotSteps.append 14196 mask 11 13029 z145 z146 step145 (PivotSteps.append 14196 mask 11 13018 z146 z147 step146 (PivotSteps.append 14196 mask 11 13007 z147 z148 step147 (PivotSteps.append 14196 mask 12 12995 z148 z149 step148 (PivotSteps.append 14196 mask 12 12983 z149 z150 step149 (PivotSteps.append 14196 mask 12 12971 z150 z151 step150 (PivotSteps.append 14196 mask 12 12959 z151 z152 step151 (PivotSteps.append 14196 mask 12 12947 z152 z153 step152 (PivotSteps.append 14196 mask 12 12935 z153 z154 step153 (PivotSteps.append 14196 mask 12 12923 z154 z155 step154 (PivotSteps.append 14196 mask 12 12911 z155 z156 step155 (PivotSteps.append 14196 mask 12 12899 z156 z157 step156 (PivotSteps.append 14196 mask 12 12887 z157 z158 step157 (PivotSteps.append 14196 mask 12 12875 z158 z159 step158 (PivotSteps.append 14196 mask 12 12863 z159 z160 step159 (PivotSteps.append 14196 mask 12 12851 z160 z161 step160 (PivotSteps.append 14196 mask 12 12839 z161 z162 step161 (PivotSteps.append 14196 mask 12 12827 z162 z163 step162 (PivotSteps.append 14196 mask 12 12815 z163 z164 step163 (PivotSteps.append 14196 mask 12 12803 z164 z165 step164 (PivotSteps.append 14196 mask 12 12791 z165 z166 step165 (PivotSteps.append 14196 mask 12 12779 z166 z167 step166 (PivotSteps.append 14196 mask 12 12767 z167 z168 step167 (PivotSteps.append 14196 mask 12 12755 z168 z169 step168 (PivotSteps.append 14196 mask 12 12743 z169 z170 step169 (PivotSteps.append 14196 mask 12 12731 z170 z171 step170 (PivotSteps.append 14196 mask 12 12719 z171 z172 step171 (PivotSteps.append 14196 mask 12 12707 z172 z173 step172 (PivotSteps.append 14196 mask 12 12695 z173 z174 step173 (PivotSteps.append 14196 mask 12 12683 z174 z175 step174 (PivotSteps.append 14196 mask 12 12671 z175 z176 step175 (PivotSteps.append 14196 mask 12 12659 z176 z177 step176 (PivotSteps.append 14196 mask 12 12647 z177 z178 step177 (PivotSteps.append 14196 mask 12 12635 z178 z179 step178 (PivotSteps.append 14196 mask 12 12623 z179 z180 step179 (PivotSteps.append 14196 mask 12 12611 z180 z181 step180 (PivotSteps.append 14196 mask 12 12599 z181 z182 step181 (PivotSteps.append 14196 mask 12 12587 z182 z183 step182 (PivotSteps.append 14196 mask 12 12575 z183 z184 step183 (PivotSteps.append 14196 mask 12 12563 z184 z185 step184 (PivotSteps.append 14196 mask 12 12551 z185 z186 step185 (PivotSteps.append 14196 mask 12 12539 z186 z187 step186 (PivotSteps.append 14196 mask 12 12527 z187 z188 step187 (PivotSteps.append 14196 mask 12 12515 z188 z189 step188 (PivotSteps.append 14196 mask 12 12503 z189 z190 step189 (PivotSteps.append 14196 mask 12 12491 z190 z191 step190 (PivotSteps.append 14196 mask 12 12479 z191 z192 step191 (PivotSteps.append 14196 mask 12 12467 z192 z193 step192 (PivotSteps.append 14196 mask 12 12455 z193 z194 step193 (PivotSteps.append 14196 mask 12 12443 z194 z195 step194 (PivotSteps.append 14196 mask 12 12431 z195 z196 step195 (PivotSteps.append 14196 mask 12 12419 z196 z197 step196 (PivotSteps.append 14196 mask 12 12407 z197 z198 step197 (PivotSteps.append 14196 mask 12 12395 z198 z199 step198 (PivotSteps.append 14196 mask 12 12383 z199 z200 step199 (PivotSteps.append 14196 mask 12 12371 z200 z201 step200 (PivotSteps.append 14196 mask 12 12359 z201 z202 step201 (PivotSteps.append 14196 mask 12 12347 z202 z203 step202 (PivotSteps.append 14196 mask 12 12335 z203 z204 step203 (PivotSteps.append 14196 mask 12 12323 z204 z205 step204 (PivotSteps.append 14196 mask 12 12311 z205 z206 step205 (PivotSteps.append 14196 mask 12 12299 z206 z207 step206 (PivotSteps.append 14196 mask 12 12287 z207 z208 step207 (PivotSteps.append 14196 mask 12 12275 z208 z209 step208 (PivotSteps.append 14196 mask 12 12263 z209 z210 step209 (PivotSteps.append 14196 mask 12 12251 z210 z211 step210 (PivotSteps.append 14196 mask 12 12239 z211 z212 step211 (PivotSteps.append 14196 mask 12 12227 z212 z213 step212 (PivotSteps.append 14196 mask 12 12215 z213 z214 step213 (PivotSteps.append 14196 mask 12 12203 z214 z215 step214 (PivotSteps.append 14196 mask 12 12191 z215 z216 step215 (PivotSteps.append 14196 mask 12 12179 z216 z217 step216 (PivotSteps.append 14196 mask 12 12167 z217 z218 step217 (PivotSteps.append 14196 mask 12 12155 z218 z219 step218 (PivotSteps.append 14196 mask 12 12143 z219 z220 step219 (PivotSteps.append 14196 mask 12 12131 z220 z221 step220 (PivotSteps.append 14196 mask 12 12119 z221 z222 step221 (PivotSteps.append 14196 mask 12 12107 z222 z223 step222 (PivotSteps.append 14196 mask 12 12095 z223 z224 step223 (PivotSteps.append 14196 mask 12 12083 z224 z225 step224 (PivotSteps.append 14196 mask 12 12071 z225 z226 step225 (PivotSteps.append 14196 mask 12 12059 z226 z227 step226 (PivotSteps.append 14196 mask 12 12047 z227 z228 step227 (PivotSteps.append 14196 mask 12 12035 z228 z229 step228 (PivotSteps.append 14196 mask 12 12023 z229 z230 step229 (PivotSteps.append 14196 mask 12 12011 z230 z231 step230 (PivotSteps.append 14196 mask 13 11998 z231 z232 step231 (PivotSteps.append 14196 mask 13 11985 z232 z233 step232 (PivotSteps.append 14196 mask 13 11972 z233 z234 step233 (PivotSteps.append 14196 mask 13 11959 z234 z235 step234 (PivotSteps.append 14196 mask 13 11946 z235 z236 step235 (PivotSteps.append 14196 mask 13 11933 z236 z237 step236 (PivotSteps.append 14196 mask 13 11920 z237 z238 step237 (PivotSteps.append 14196 mask 13 11907 z238 z239 step238 (PivotSteps.append 14196 mask 13 11894 z239 z240 step239 (PivotSteps.append 14196 mask 13 11881 z240 z241 step240 (PivotSteps.append 14196 mask 13 11868 z241 z242 step241 (PivotSteps.append 14196 mask 13 11855 z242 z243 step242 (PivotSteps.append 14196 mask 13 11842 z243 z244 step243 (PivotSteps.append 14196 mask 13 11829 z244 z245 step244 (PivotSteps.append 14196 mask 13 11816 z245 z246 step245 (PivotSteps.append 14196 mask 13 11803 z246 z247 step246 (PivotSteps.append 14196 mask 13 11790 z247 z248 step247 (PivotSteps.append 14196 mask 13 11777 z248 z249 step248 (PivotSteps.append 14196 mask 13 11764 z249 z250 step249 (PivotSteps.append 14196 mask 13 11751 z250 z251 step250 (PivotSteps.append 14196 mask 13 11738 z251 z252 step251 (PivotSteps.append 14196 mask 13 11725 z252 z253 step252 (PivotSteps.append 14196 mask 13 11712 z253 z254 step253 (PivotSteps.append 14196 mask 13 11699 z254 z255 step254 (PivotSteps.append 14196 mask 13 11686 z255 z256 step255 (PivotSteps.append 14196 mask 13 11673 z256 z257 step256 (PivotSteps.append 14196 mask 13 11660 z257 z258 step257 (PivotSteps.append 14196 mask 13 11647 z258 z259 step258 (PivotSteps.append 14196 mask 13 11634 z259 z260 step259 (PivotSteps.append 14196 mask 13 11621 z260 z261 step260 (PivotSteps.append 14196 mask 13 11608 z261 z262 step261 (PivotSteps.append 14196 mask 13 11595 z262 z263 step262 (PivotSteps.append 14196 mask 13 11582 z263 z264 step263 (PivotSteps.append 14196 mask 13 11569 z264 z265 step264 (PivotSteps.append 14196 mask 13 11556 z265 z266 step265 (PivotSteps.append 14196 mask 13 11543 z266 z267 step266 (PivotSteps.append 14196 mask 13 11530 z267 z268 step267 (PivotSteps.append 14196 mask 13 11517 z268 z269 step268 (PivotSteps.append 14196 mask 13 11504 z269 z270 step269 (PivotSteps.append 14196 mask 13 11491 z270 z271 step270 (PivotSteps.append 14196 mask 13 11478 z271 z272 step271 (PivotSteps.append 14196 mask 13 11465 z272 z273 step272 (PivotSteps.append 14196 mask 13 11452 z273 z274 step273 (PivotSteps.append 14196 mask 13 11439 z274 z275 step274 (PivotSteps.append 14196 mask 13 11426 z275 z276 step275 (PivotSteps.append 14196 mask 13 11413 z276 z277 step276 (PivotSteps.append 14196 mask 13 11400 z277 z278 step277 (PivotSteps.append 14196 mask 13 11387 z278 z279 step278 (PivotSteps.append 14196 mask 13 11374 z279 z280 step279 (PivotSteps.append 14196 mask 13 11361 z280 z281 step280 (PivotSteps.append 14196 mask 13 11348 z281 z282 step281 (PivotSteps.append 14196 mask 13 11335 z282 z283 step282 (PivotSteps.append 14196 mask 13 11322 z283 z284 step283 (PivotSteps.append 14196 mask 13 11309 z284 z285 step284 (PivotSteps.append 14196 mask 13 11296 z285 z286 step285 (PivotSteps.append 14196 mask 13 11283 z286 z287 step286 (PivotSteps.append 14196 mask 13 11270 z287 z288 step287 (PivotSteps.append 14196 mask 13 11257 z288 z289 step288 (PivotSteps.append 14196 mask 13 11244 z289 z290 step289 (PivotSteps.append 14196 mask 13 11231 z290 z291 step290 (PivotSteps.append 14196 mask 13 11218 z291 z292 step291 (PivotSteps.append 14196 mask 13 11205 z292 z293 step292 (PivotSteps.append 14196 mask 13 11192 z293 z294 step293 (PivotSteps.append 14196 mask 13 11179 z294 z295 step294 (PivotSteps.append 14196 mask 13 11166 z295 z296 step295 (PivotSteps.append 14196 mask 13 11153 z296 z297 step296 (PivotSteps.append 14196 mask 14 11139 z297 z298 step297 (PivotSteps.append 14196 mask 14 11125 z298 z299 step298 (PivotSteps.append 14196 mask 14 11111 z299 z300 step299 (PivotSteps.append 14196 mask 14 11097 z300 z301 step300 (PivotSteps.append 14196 mask 14 11083 z301 z302 step301 (PivotSteps.append 14196 mask 14 11069 z302 z303 step302 (PivotSteps.append 14196 mask 14 11055 z303 z304 step303 (PivotSteps.append 14196 mask 14 11041 z304 z305 step304 (PivotSteps.append 14196 mask 14 11027 z305 z306 step305 (PivotSteps.append 14196 mask 14 11013 z306 z307 step306 (PivotSteps.append 14196 mask 14 10999 z307 z308 step307 (PivotSteps.append 14196 mask 14 10985 z308 z309 step308 (PivotSteps.append 14196 mask 14 10971 z309 z310 step309 (PivotSteps.append 14196 mask 14 10957 z310 z311 step310 (PivotSteps.append 14196 mask 14 10943 z311 z312 step311 (PivotSteps.append 14196 mask 14 10929 z312 z313 step312 (PivotSteps.append 14196 mask 14 10915 z313 z314 step313 (PivotSteps.append 14196 mask 14 10901 z314 z315 step314 (PivotSteps.append 14196 mask 14 10887 z315 z316 step315 (PivotSteps.append 14196 mask 14 10873 z316 z317 step316 (PivotSteps.append 14196 mask 14 10859 z317 z318 step317 (PivotSteps.append 14196 mask 14 10845 z318 z319 step318 (PivotSteps.append 14196 mask 14 10831 z319 z320 step319 (PivotSteps.append 14196 mask 14 10817 z320 z321 step320 (PivotSteps.append 14196 mask 14 10803 z321 z322 step321 (PivotSteps.append 14196 mask 14 10789 z322 z323 step322 (PivotSteps.append 14196 mask 14 10775 z323 z324 step323 (PivotSteps.append 14196 mask 14 10761 z324 z325 step324 (PivotSteps.append 14196 mask 14 10747 z325 z326 step325 (PivotSteps.append 14196 mask 14 10733 z326 z327 step326 (PivotSteps.append 14196 mask 14 10719 z327 z328 step327 (PivotSteps.append 14196 mask 14 10705 z328 z329 step328 (PivotSteps.append 14196 mask 14 10691 z329 z330 step329 (PivotSteps.append 14196 mask 14 10677 z330 z331 step330 (PivotSteps.append 14196 mask 14 10663 z331 z332 step331 (PivotSteps.append 14196 mask 14 10649 z332 z333 step332 (PivotSteps.append 14196 mask 14 10635 z333 z334 step333 (PivotSteps.append 14196 mask 14 10621 z334 z335 step334 (PivotSteps.append 14196 mask 14 10607 z335 z336 step335 (PivotSteps.append 14196 mask 14 10593 z336 z337 step336 (PivotSteps.append 14196 mask 14 10579 z337 z338 step337 (PivotSteps.append 14196 mask 14 10565 z338 z339 step338 (PivotSteps.append 14196 mask 14 10551 z339 z340 step339 (PivotSteps.append 14196 mask 14 10537 z340 z341 step340 (PivotSteps.append 14196 mask 14 10523 z341 z342 step341 (PivotSteps.append 14196 mask 14 10509 z342 z343 step342 (PivotSteps.append 14196 mask 14 10495 z343 z344 step343 (PivotSteps.append 14196 mask 14 10481 z344 z345 step344 (PivotSteps.append 14196 mask 14 10467 z345 z346 step345 (PivotSteps.append 14196 mask 14 10453 z346 z347 step346 (PivotSteps.append 14196 mask 14 10439 z347 z348 step347 (PivotSteps.append 14196 mask 14 10425 z348 z349 step348 (PivotSteps.append 14196 mask 14 10411 z349 z350 step349 (PivotSteps.append 14196 mask 14 10397 z350 z351 step350 (PivotSteps.append 14196 mask 15 10382 z351 z352 step351 (PivotSteps.append 14196 mask 15 10367 z352 z353 step352 (PivotSteps.append 14196 mask 15 10352 z353 z354 step353 (PivotSteps.append 14196 mask 15 10337 z354 z355 step354 (PivotSteps.append 14196 mask 15 10322 z355 z356 step355 (PivotSteps.append 14196 mask 15 10307 z356 z357 step356 (PivotSteps.append 14196 mask 15 10292 z357 z358 step357 (PivotSteps.append 14196 mask 15 10277 z358 z359 step358 (PivotSteps.append 14196 mask 15 10262 z359 z360 step359 (PivotSteps.append 14196 mask 15 10247 z360 z361 step360 (PivotSteps.append 14196 mask 15 10232 z361 z362 step361 (PivotSteps.append 14196 mask 15 10217 z362 z363 step362 (PivotSteps.append 14196 mask 15 10202 z363 z364 step363 (PivotSteps.append 14196 mask 15 10187 z364 z365 step364 (PivotSteps.append 14196 mask 15 10172 z365 z366 step365 (PivotSteps.append 14196 mask 15 10157 z366 z367 step366 (PivotSteps.append 14196 mask 15 10142 z367 z368 step367 (PivotSteps.append 14196 mask 15 10127 z368 z369 step368 (PivotSteps.append 14196 mask 15 10112 z369 z370 step369 (PivotSteps.append 14196 mask 15 10097 z370 z371 step370 (PivotSteps.append 14196 mask 15 10082 z371 z372 step371 (PivotSteps.append 14196 mask 15 10067 z372 z373 step372 (PivotSteps.append 14196 mask 15 10052 z373 z374 step373 (PivotSteps.append 14196 mask 15 10037 z374 z375 step374 (PivotSteps.append 14196 mask 15 10022 z375 z376 step375 (PivotSteps.append 14196 mask 15 10007 z376 z377 step376 (PivotSteps.append 14196 mask 15 9992 z377 z378 step377 (PivotSteps.append 14196 mask 15 9977 z378 z379 step378 (PivotSteps.append 14196 mask 15 9962 z379 z380 step379 (PivotSteps.append 14196 mask 15 9947 z380 z381 step380 (PivotSteps.append 14196 mask 15 9932 z381 z382 step381 (PivotSteps.append 14196 mask 15 9917 z382 z383 step382 (PivotSteps.append 14196 mask 15 9902 z383 z384 step383 (PivotSteps.append 14196 mask 15 9887 z384 z385 step384 (PivotSteps.append 14196 mask 15 9872 z385 z386 step385 (PivotSteps.append 14196 mask 15 9857 z386 z387 step386 (PivotSteps.append 14196 mask 15 9842 z387 z388 step387 (PivotSteps.append 14196 mask 15 9827 z388 z389 step388 (PivotSteps.append 14196 mask 15 9812 z389 z390 step389 (PivotSteps.append 14196 mask 15 9797 z390 z391 step390 (PivotSteps.append 14196 mask 15 9782 z391 z392 step391 (PivotSteps.append 14196 mask 15 9767 z392 z393 step392 (PivotSteps.append 14196 mask 15 9752 z393 z394 step393 (PivotSteps.append 14196 mask 16 9736 z394 z395 step394 (PivotSteps.append 14196 mask 16 9720 z395 z396 step395 (PivotSteps.append 14196 mask 16 9704 z396 z397 step396 (PivotSteps.append 14196 mask 16 9688 z397 z398 step397 (PivotSteps.append 14196 mask 16 9672 z398 z399 step398 (PivotSteps.append 14196 mask 16 9656 z399 z400 step399 (PivotSteps.append 14196 mask 16 9640 z400 z401 step400 (PivotSteps.append 14196 mask 16 9624 z401 z402 step401 (PivotSteps.append 14196 mask 16 9608 z402 z403 step402 (PivotSteps.append 14196 mask 16 9592 z403 z404 step403 (PivotSteps.append 14196 mask 16 9576 z404 z405 step404 (PivotSteps.append 14196 mask 16 9560 z405 z406 step405 (PivotSteps.append 14196 mask 16 9544 z406 z407 step406 (PivotSteps.append 14196 mask 16 9528 z407 z408 step407 (PivotSteps.append 14196 mask 16 9512 z408 z409 step408 (PivotSteps.append 14196 mask 16 9496 z409 z410 step409 (PivotSteps.append 14196 mask 16 9480 z410 z411 step410 (PivotSteps.append 14196 mask 16 9464 z411 z412 step411 (PivotSteps.append 14196 mask 16 9448 z412 z413 step412 (PivotSteps.append 14196 mask 16 9432 z413 z414 step413 (PivotSteps.append 14196 mask 16 9416 z414 z415 step414 (PivotSteps.append 14196 mask 16 9400 z415 z416 step415 (PivotSteps.append 14196 mask 16 9384 z416 z417 step416 (PivotSteps.append 14196 mask 16 9368 z417 z418 step417 (PivotSteps.append 14196 mask 16 9352 z418 z419 step418 (PivotSteps.append 14196 mask 16 9336 z419 z420 step419 (PivotSteps.append 14196 mask 16 9320 z420 z421 step420 (PivotSteps.append 14196 mask 16 9304 z421 z422 step421 (PivotSteps.append 14196 mask 16 9288 z422 z423 step422 (PivotSteps.append 14196 mask 16 9272 z423 z424 step423 (PivotSteps.append 14196 mask 16 9256 z424 z425 step424 (PivotSteps.append 14196 mask 16 9240 z425 z426 step425 (PivotSteps.append 14196 mask 16 9224 z426 z427 step426 (PivotSteps.append 14196 mask 16 9208 z427 z428 step427 (PivotSteps.append 14196 mask 16 9192 z428 z429 step428 (PivotSteps.append 14196 mask 16 9176 z429 z430 step429 (PivotSteps.append 14196 mask 17 9159 z430 z431 step430 (PivotSteps.append 14196 mask 17 9142 z431 z432 step431 (PivotSteps.append 14196 mask 17 9125 z432 z433 step432 (PivotSteps.append 14196 mask 17 9108 z433 z434 step433 (PivotSteps.append 14196 mask 17 9091 z434 z435 step434 (PivotSteps.append 14196 mask 17 9074 z435 z436 step435 (PivotSteps.append 14196 mask 17 9057 z436 z437 step436 (PivotSteps.append 14196 mask 17 9040 z437 z438 step437 (PivotSteps.append 14196 mask 17 9023 z438 z439 step438 (PivotSteps.append 14196 mask 17 9006 z439 z440 step439 (PivotSteps.append 14196 mask 17 8989 z440 z441 step440 (PivotSteps.append 14196 mask 17 8972 z441 z442 step441 (PivotSteps.append 14196 mask 17 8955 z442 z443 step442 (PivotSteps.append 14196 mask 17 8938 z443 z444 step443 (PivotSteps.append 14196 mask 17 8921 z444 z445 step444 (PivotSteps.append 14196 mask 17 8904 z445 z446 step445 (PivotSteps.append 14196 mask 17 8887 z446 z447 step446 (PivotSteps.append 14196 mask 17 8870 z447 z448 step447 (PivotSteps.append 14196 mask 17 8853 z448 z449 step448 (PivotSteps.append 14196 mask 17 8836 z449 z450 step449 (PivotSteps.append 14196 mask 17 8819 z450 z451 step450 (PivotSteps.append 14196 mask 17 8802 z451 z452 step451 (PivotSteps.append 14196 mask 17 8785 z452 z453 step452 (PivotSteps.append 14196 mask 17 8768 z453 z454 step453 (PivotSteps.append 14196 mask 17 8751 z454 z455 step454 (PivotSteps.append 14196 mask 17 8734 z455 z456 step455 (PivotSteps.append 14196 mask 17 8717 z456 z457 step456 (PivotSteps.append 14196 mask 17 8700 z457 z458 step457 (PivotSteps.append 14196 mask 17 8683 z458 z459 step458 (PivotSteps.append 14196 mask 17 8666 z459 z460 step459 (PivotSteps.append 14196 mask 18 8648 z460 z461 step460 (PivotSteps.append 14196 mask 18 8630 z461 z462 step461 (PivotSteps.append 14196 mask 18 8612 z462 z463 step462 (PivotSteps.append 14196 mask 18 8594 z463 z464 step463 (PivotSteps.append 14196 mask 18 8576 z464 z465 step464 (PivotSteps.append 14196 mask 18 8558 z465 z466 step465 (PivotSteps.append 14196 mask 18 8540 z466 z467 step466 (PivotSteps.append 14196 mask 18 8522 z467 z468 step467 (PivotSteps.append 14196 mask 18 8504 z468 z469 step468 (PivotSteps.append 14196 mask 18 8486 z469 z470 step469 (PivotSteps.append 14196 mask 18 8468 z470 z471 step470 (PivotSteps.append 14196 mask 18 8450 z471 z472 step471 (PivotSteps.append 14196 mask 18 8432 z472 z473 step472 (PivotSteps.append 14196 mask 18 8414 z473 z474 step473 (PivotSteps.append 14196 mask 18 8396 z474 z475 step474 (PivotSteps.append 14196 mask 18 8378 z475 z476 step475 (PivotSteps.append 14196 mask 18 8360 z476 z477 step476 (PivotSteps.append 14196 mask 18 8342 z477 z478 step477 (PivotSteps.append 14196 mask 18 8324 z478 z479 step478 (PivotSteps.append 14196 mask 18 8306 z479 z480 step479 (PivotSteps.append 14196 mask 18 8288 z480 z481 step480 (PivotSteps.append 14196 mask 18 8270 z481 z482 step481 (PivotSteps.append 14196 mask 18 8252 z482 z483 step482 (PivotSteps.append 14196 mask 18 8234 z483 z484 step483 (PivotSteps.append 14196 mask 18 8216 z484 z485 step484 (PivotSteps.append 14196 mask 19 8197 z485 z486 step485 (PivotSteps.append 14196 mask 19 8178 z486 z487 step486 (PivotSteps.append 14196 mask 19 8159 z487 z488 step487 (PivotSteps.append 14196 mask 19 8140 z488 z489 step488 (PivotSteps.append 14196 mask 19 8121 z489 z490 step489 (PivotSteps.append 14196 mask 19 8102 z490 z491 step490 (PivotSteps.append 14196 mask 19 8083 z491 z492 step491 (PivotSteps.append 14196 mask 19 8064 z492 z493 step492 (PivotSteps.append 14196 mask 19 8045 z493 z494 step493 (PivotSteps.append 14196 mask 19 8026 z494 z495 step494 (PivotSteps.append 14196 mask 19 8007 z495 z496 step495 (PivotSteps.append 14196 mask 19 7988 z496 z497 step496 (PivotSteps.append 14196 mask 19 7969 z497 z498 step497 (PivotSteps.append 14196 mask 19 7950 z498 z499 step498 (PivotSteps.append 14196 mask 19 7931 z499 z500 step499 (PivotSteps.append 14196 mask 19 7912 z500 z501 step500 (PivotSteps.append 14196 mask 19 7893 z501 z502 step501 (PivotSteps.append 14196 mask 19 7874 z502 z503 step502 (PivotSteps.append 14196 mask 19 7855 z503 z504 step503 (PivotSteps.append 14196 mask 19 7836 z504 z505 step504 (PivotSteps.append 14196 mask 19 7817 z505 z506 step505 (PivotSteps.append 14196 mask 19 7798 z506 z507 step506 (PivotSteps.append 14196 mask 20 7778 z507 z508 step507 (PivotSteps.append 14196 mask 20 7758 z508 z509 step508 (PivotSteps.append 14196 mask 20 7738 z509 z510 step509 (PivotSteps.append 14196 mask 20 7718 z510 z511 step510 (PivotSteps.append 14196 mask 20 7698 z511 z512 step511 (PivotSteps.append 14196 mask 20 7678 z512 z513 step512 (PivotSteps.append 14196 mask 20 7658 z513 z514 step513 (PivotSteps.append 14196 mask 20 7638 z514 z515 step514 (PivotSteps.append 14196 mask 20 7618 z515 z516 step515 (PivotSteps.append 14196 mask 20 7598 z516 z517 step516 (PivotSteps.append 14196 mask 20 7578 z517 z518 step517 (PivotSteps.append 14196 mask 20 7558 z518 z519 step518 (PivotSteps.append 14196 mask 20 7538 z519 z520 step519 (PivotSteps.append 14196 mask 20 7518 z520 z521 step520 (PivotSteps.append 14196 mask 20 7498 z521 z522 step521 (PivotSteps.append 14196 mask 20 7478 z522 z523 step522 (PivotSteps.append 14196 mask 20 7458 z523 z524 step523 (PivotSteps.append 14196 mask 20 7438 z524 z525 step524 (PivotSteps.append 14196 mask 20 7418 z525 z526 step525 (PivotSteps.append 14196 mask 21 7397 z526 z527 step526 (PivotSteps.append 14196 mask 21 7376 z527 z528 step527 (PivotSteps.append 14196 mask 21 7355 z528 z529 step528 (PivotSteps.append 14196 mask 21 7334 z529 z530 step529 (PivotSteps.append 14196 mask 21 7313 z530 z531 step530 (PivotSteps.append 14196 mask 21 7292 z531 z532 step531 (PivotSteps.append 14196 mask 21 7271 z532 z533 step532 (PivotSteps.append 14196 mask 21 7250 z533 z534 step533 (PivotSteps.append 14196 mask 21 7229 z534 z535 step534 (PivotSteps.append 14196 mask 21 7208 z535 z536 step535 (PivotSteps.append 14196 mask 21 7187 z536 z537 step536 (PivotSteps.append 14196 mask 21 7166 z537 z538 step537 (PivotSteps.append 14196 mask 21 7145 z538 z539 step538 (PivotSteps.append 14196 mask 21 7124 z539 z540 step539 (PivotSteps.append 14196 mask 21 7103 z540 z541 step540 (PivotSteps.append 14196 mask 21 7082 z541 z542 step541 (PivotSteps.append 14196 mask 22 7060 z542 z543 step542 (PivotSteps.append 14196 mask 22 7038 z543 z544 step543 (PivotSteps.append 14196 mask 22 7016 z544 z545 step544 (PivotSteps.append 14196 mask 22 6994 z545 z546 step545 (PivotSteps.append 14196 mask 22 6972 z546 z547 step546 (PivotSteps.append 14196 mask 22 6950 z547 z548 step547 (PivotSteps.append 14196 mask 22 6928 z548 z549 step548 (PivotSteps.append 14196 mask 22 6906 z549 z550 step549 (PivotSteps.append 14196 mask 22 6884 z550 z551 step550 (PivotSteps.append 14196 mask 22 6862 z551 z552 step551 (PivotSteps.append 14196 mask 22 6840 z552 z553 step552 (PivotSteps.append 14196 mask 22 6818 z553 z554 step553 (PivotSteps.append 14196 mask 22 6796 z554 z555 step554 (PivotSteps.append 14196 mask 22 6774 z555 z556 step555 (PivotSteps.append 14196 mask 23 6751 z556 z557 step556 (PivotSteps.append 14196 mask 23 6728 z557 z558 step557 (PivotSteps.append 14196 mask 23 6705 z558 z559 step558 (PivotSteps.append 14196 mask 23 6682 z559 z560 step559 (PivotSteps.append 14196 mask 23 6659 z560 z561 step560 (PivotSteps.append 14196 mask 23 6636 z561 z562 step561 (PivotSteps.append 14196 mask 23 6613 z562 z563 step562 (PivotSteps.append 14196 mask 23 6590 z563 z564 step563 (PivotSteps.append 14196 mask 23 6567 z564 z565 step564 (PivotSteps.append 14196 mask 23 6544 z565 z566 step565 (PivotSteps.append 14196 mask 23 6521 z566 z567 step566 (PivotSteps.append 14196 mask 23 6498 z567 z568 step567 (PivotSteps.append 14196 mask 24 6474 z568 z569 step568 (PivotSteps.append 14196 mask 24 6450 z569 z570 step569 (PivotSteps.append 14196 mask 24 6426 z570 z571 step570 (PivotSteps.append 14196 mask 24 6402 z571 z572 step571 (PivotSteps.append 14196 mask 24 6378 z572 z573 step572 (PivotSteps.append 14196 mask 24 6354 z573 z574 step573 (PivotSteps.append 14196 mask 24 6330 z574 z575 step574 (PivotSteps.append 14196 mask 24 6306 z575 z576 step575 (PivotSteps.append 14196 mask 24 6282 z576 z577 step576 (PivotSteps.append 14196 mask 24 6258 z577 z578 step577 (PivotSteps.append 14196 mask 24 6234 z578 z579 step578 (PivotSteps.append 14196 mask 25 6209 z579 z580 step579 (PivotSteps.append 14196 mask 25 6184 z580 z581 step580 (PivotSteps.append 14196 mask 25 6159 z581 z582 step581 (PivotSteps.append 14196 mask 25 6134 z582 z583 step582 (PivotSteps.append 14196 mask 25 6109 z583 z584 step583 (PivotSteps.append 14196 mask 25 6084 z584 z585 step584 (PivotSteps.append 14196 mask 25 6059 z585 z586 step585 (PivotSteps.append 14196 mask 25 6034 z586 z587 step586 (PivotSteps.append 14196 mask 25 6009 z587 z588 step587 (PivotSteps.append 14196 mask 25 5984 z588 z589 step588 (PivotSteps.append 14196 mask 26 5958 z589 z590 step589 (PivotSteps.append 14196 mask 26 5932 z590 z591 step590 (PivotSteps.append 14196 mask 26 5906 z591 z592 step591 (PivotSteps.append 14196 mask 26 5880 z592 z593 step592 (PivotSteps.append 14196 mask 26 5854 z593 z594 step593 (PivotSteps.append 14196 mask 26 5828 z594 z595 step594 (PivotSteps.append 14196 mask 26 5802 z595 z596 step595 (PivotSteps.append 14196 mask 26 5776 z596 z597 step596 (PivotSteps.append 14196 mask 27 5749 z597 z598 step597 (PivotSteps.append 14196 mask 27 5722 z598 z599 step598 (PivotSteps.append 14196 mask 27 5695 z599 z600 step599 (PivotSteps.append 14196 mask 27 5668 z600 z601 step600 (PivotSteps.append 14196 mask 27 5641 z601 z602 step601 (PivotSteps.append 14196 mask 27 5614 z602 z603 step602 (PivotSteps.append 14196 mask 27 5587 z603 z604 step603 (PivotSteps.append 14196 mask 27 5560 z604 z605 step604 (PivotSteps.append 14196 mask 28 5532 z605 z606 step605 (PivotSteps.append 14196 mask 28 5504 z606 z607 step606 (PivotSteps.append 14196 mask 28 5476 z607 z608 step607 (PivotSteps.append 14196 mask 28 5448 z608 z609 step608 (PivotSteps.append 14196 mask 28 5420 z609 z610 step609 (PivotSteps.append 14196 mask 28 5392 z610 z611 step610 (PivotSteps.append 14196 mask 28 5364 z611 z612 step611 (PivotSteps.append 14196 mask 29 5335 z612 z613 step612 (PivotSteps.append 14196 mask 29 5306 z613 z614 step613 (PivotSteps.append 14196 mask 29 5277 z614 z615 step614 (PivotSteps.append 14196 mask 29 5248 z615 z616 step615 (PivotSteps.append 14196 mask 29 5219 z616 z617 step616 (PivotSteps.append 14196 mask 29 5190 z617 z618 step617 (PivotSteps.append 14196 mask 30 5160 z618 z619 step618 (PivotSteps.append 14196 mask 30 5130 z619 z620 step619 (PivotSteps.append 14196 mask 30 5100 z620 z621 step620 (PivotSteps.append 14196 mask 30 5070 z621 z622 step621 (PivotSteps.append 14196 mask 30 5040 z622 z623 step622 (PivotSteps.append 14196 mask 30 5010 z623 z624 step623 (PivotSteps.append 14196 mask 31 4979 z624 z625 step624 (PivotSteps.append 14196 mask 31 4948 z625 z626 step625 (PivotSteps.append 14196 mask 31 4917 z626 z627 step626 (PivotSteps.append 14196 mask 31 4886 z627 z628 step627 (PivotSteps.append 14196 mask 31 4855 z628 z629 step628 (PivotSteps.append 14196 mask 32 4823 z629 z630 step629 (PivotSteps.append 14196 mask 32 4791 z630 z631 step630 (PivotSteps.append 14196 mask 32 4759 z631 z632 step631 (PivotSteps.append 14196 mask 32 4727 z632 z633 step632 (PivotSteps.append 14196 mask 33 4694 z633 z634 step633 (PivotSteps.append 14196 mask 33 4661 z634 z635 step634 (PivotSteps.append 14196 mask 33 4628 z635 z636 step635 (PivotSteps.append 14196 mask 33 4595 z636 z637 step636 (PivotSteps.append 14196 mask 33 4562 z637 z638 step637 (PivotSteps.append 14196 mask 34 4528 z638 z639 step638 (PivotSteps.append 14196 mask 34 4494 z639 z640 step639 (PivotSteps.append 14196 mask 34 4460 z640 z641 step640 (PivotSteps.append 14196 mask 35 4425 z641 z642 step641 (PivotSteps.append 14196 mask 35 4390 z642 z643 step642 (PivotSteps.append 14196 mask 35 4355 z643 z644 step643 (PivotSteps.append 14196 mask 35 4320 z644 z645 step644 (PivotSteps.append 14196 mask 36 4284 z645 z646 step645 (PivotSteps.append 14196 mask 36 4248 z646 z647 step646 (PivotSteps.append 14196 mask 36 4212 z647 z648 step647 (PivotSteps.append 14196 mask 37 4175 z648 z649 step648 (PivotSteps.append 14196 mask 37 4138 z649 z650 step649 (PivotSteps.append 14196 mask 37 4101 z650 z651 step650 (PivotSteps.append 14196 mask 38 4063 z651 z652 step651 (PivotSteps.append 14196 mask 38 4025 z652 z653 step652 (PivotSteps.append 14196 mask 38 3987 z653 z654 step653 (PivotSteps.append 14196 mask 39 3948 z654 z655 step654 (PivotSteps.append 14196 mask 39 3909 z655 z656 step655 (PivotSteps.append 14196 mask 39 3870 z656 z657 step656 (PivotSteps.append 14196 mask 40 3830 z657 z658 step657 (PivotSteps.append 14196 mask 40 3790 z658 z659 step658 (PivotSteps.append 14196 mask 41 3749 z659 z660 step659 (PivotSteps.append 14196 mask 41 3708 z660 z661 step660 (PivotSteps.append 14196 mask 42 3666 z661 z662 step661 (PivotSteps.append 14196 mask 42 3624 z662 z663 step662 (PivotSteps.append 14196 mask 43 3581 z663 z664 step663 (PivotSteps.append 14196 mask 43 3538 z664 z665 step664 (PivotSteps.append 14196 mask 44 3494 z665 z666 step665 (PivotSteps.append 14196 mask 44 3450 z666 z667 step666 (PivotSteps.append 14196 mask 45 3405 z667 z668 step667 (PivotSteps.append 14196 mask 45 3360 z668 z669 step668 (PivotSteps.append 14196 mask 46 3314 z669 z670 step669 (PivotSteps.append 14196 mask 47 3267 z670 z671 step670 (PivotSteps.append 14196 mask 47 3220 z671 z672 step671 (PivotSteps.append 14196 mask 48 3172 z672 z673 step672 (PivotSteps.append 14196 mask 49 3123 z673 z674 step673 (PivotSteps.append 14196 mask 50 3073 z674 z675 step674 (PivotSteps.append 14196 mask 50 3023 z675 z676 step675 (PivotSteps.append 14196 mask 51 2972 z676 z677 step676 (PivotSteps.append 14196 mask 52 2920 z677 z678 step677 (PivotSteps.append 14196 mask 53 2867 z678 z679 step678 (PivotSteps.append 14196 mask 54 2813 z679 z680 step679 (PivotSteps.append 14196 mask 55 2758 z680 z681 step680 (PivotSteps.append 14196 mask 56 2702 z681 z682 step681 (PivotSteps.append 14196 mask 57 2645 z682 z683 step682 (PivotSteps.append 14196 mask 59 2586 z683 z684 step683 (PivotSteps.append 14196 mask 60 2526 z684 z685 step684 (PivotSteps.append 14196 mask 61 2465 z685 z686 step685 (PivotSteps.append 14196 mask 63 2402 z686 z687 step686 (PivotSteps.append 14196 mask 65 2337 z687 z688 step687 (PivotSteps.append 14196 mask 66 2271 z688 z689 step688 (PivotSteps.append 14196 mask 68 2203 z689 z690 step689 (PivotSteps.append 14196 mask 70 2133 z690 z691 step690 (PivotSteps.append 14196 mask 73 2060 z691 z692 step691 (PivotSteps.append 14196 mask 75 1985 z692 z693 step692 (PivotSteps.append 14196 mask 78 1907 z693 z694 step693 (PivotSteps.append 14196 mask 81 1826 z694 z695 step694 (PivotSteps.append 14196 mask 85 1741 z695 z696 step695 (PivotSteps.append 14196 mask 89 1652 z696 z697 step696 (PivotSteps.append 14196 mask 94 1558 z697 z698 step697 (PivotSteps.append 14196 mask 100 1458 z698 z699 step698 (PivotSteps.append 14196 mask 107 1351 z699 z700 step699 (PivotSteps.append 14196 mask 115 1236 z700 z701 step700 (PivotSteps.append 14196 mask 126 1110 z701 z702 step701 (PivotSteps.append 14196 mask 140 970 z702 z703 step702 (PivotSteps.append 14196 mask 160 810 z703 z704 step703 (PivotSteps.append 14196 mask 192 618 z704 z705 step704 (PivotSteps.append 14196 mask 252 366 z705 z706 step705 (PivotSteps.append 14196 mask 365 1 z706 z707 step706 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex14196

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness14196 : BoundedSquare 21 26 :=
  LiftTwo.bounded 21 26 Ex14196.P 14595 Ex14196.ops (by decide) (by decide) Ex14196.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness14196
